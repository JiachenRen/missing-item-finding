"""PUB33, Theorem 13. Checkpoint every sparse-region update to a word array.

Run python -B -X utf8 outputs/missing-items/storage.py. Only the arena survives
between calls, apart from immutable parameters, the shared table and independent
diagnostics. Python object sizes and execution times do not model RAM costs.
"""
from collections import Counter
from itertools import combinations
from random import Random

import packed
import wide


def table_page(e, head, code):
    """Decode one table input by isolating the field through its first stop.
    Return no data for malformed or unordered pages. One scan takes O(e)
    digit steps, even for an invalid code. Only used by the table compiler.
    """
    keys = [head]
    while code:
        d = 0
        lo = 0
        while True:
            if d == e or not code:
                return []
            code, digit = divmod(code, 16)
            lo += (digit % 8) * 8**d
            d += 1
            if digit >= 8:
                break
        x = keys[-1] // 8**d * 8**d + lo
        if x <= keys[-1]:
            return []
        keys.append(x)
    return keys


def compile_one(stats):
    """All 2^23 addresses at e=1. A byte holds the two 4-bit replies to
    (body, head, argument). Zero means miss. Other replies are one-based.
    The paper also permits skipping this table at e=1 and scanning directly.
    """
    table = bytearray(1 << 22)
    valid = set()
    for code in range(1 << 16):
        for x in range(8):
            keys = table_page(1, x, code)
            if not keys:
                continue
            valid.add(tuple(keys))
            start = (code*8+x)*8
            for j, y in enumerate(keys):
                table[start+j] |= (y+1) << 4
                table[start+y] |= j+1
            for z in range(8):
                for select in (False, True):
                    a = reply(table, x, code, z, select)
                    b = wide.micro.__wrapped__(1, x, code, z, select)
                    assert a == b
                    stats["valid table probes"] += 1
    assert valid == {a for j in range(1, 6) for a in combinations(range(8), j)}
    stats["one-digit pages"] = len(valid)
    stats["table bits"] = 8*len(table)
    return table


def reply(table, head, code, x, select):
    assert head < 8 and code < 65536 and x < 8
    r = (table[(code*8+head)*8+x] >> (4*select)) & 15
    return r-1 if r else None


def dims(t, e):
    s = 8*t
    p = s.bit_length()-1
    assert 1 <= e <= p
    c, f = p+6, 4*p+8
    q = min(s, 1+5*s//e)
    assert c <= 9*t and 20*s < 1 << c
    if e == max(1, p//128):
        assert q*(2*f+16*e) <= 12480*s
    index = 1 + 4*c + 60*t + q*(2*f+16*e)
    stride = 1 + 8*c + 646*t + 3*index
    assert stride <= 300530*t
    return stride, c, q, f


def checkpoint(a, value=None):
    """One fixed schedule for packing and unpacking. Missing indexes have a
    presence bit and reserved zero space. No list of past hits is serialized.
    """
    t, e = a.t, a.e
    stride, c, q, f = dims(t, e)
    write = value is None
    offset = word = 0

    def field(bits, x):
        nonlocal offset, word
        if write:
            assert 0 <= x < 1 << bits, (offset, bits, x)
            word |= x << offset
        else:
            x = wide.extract(value >> offset, 0, bits)
        offset += bits
        return x

    # The all-zero record is interpreted as an untouched root region.
    if not field(1, 1):
        assert value == 0
        return 0
    a.i = field(c, a.i)
    a.step = field(c, a.step)
    a.count = field(c, a.count)
    a.parents = field(c, getattr(a, "parents", 0))
    a.prices = [field(c, x) for x in a.prices]
    a.prev = field(6*t, a.prev)
    a.picks = [field(64*t, x) for x in a.picks]
    for k in ("selected", "entry", "live", "hits", "read", "next_set"):
        setattr(a, k, field(64*t, getattr(a, k, 0)))
    for k in ("old", "now", "new"):
        obj = getattr(a, k)
        present = field(1, int(obj is not None))
        b = obj if obj is not None else wide.Index(a.s, e)
        b.n = field(c, b.n)
        b.size = field(c, b.size)
        b.used = field(c, b.used)
        length = field(c, len(b.high))
        assert length <= 9 and b.n <= q
        b.prev = field(6*t, b.prev)
        b.high = [field(6*t, v) for v in b.high+[0]*(9-len(b.high))][:length]
        b.heads = field(q*f, b.heads)
        b.starts = field(q*f, b.starts)
        b.bodies = field(q*16*e, b.bodies)
        setattr(a, k, b if present else None)
    assert offset == stride and word.bit_length() <= stride
    return word


class Arena(packed.WordSlices):
    """Bank, linked nonempty blocks and flags occupy a single word array.
    WordSlices.field counts both reads and writes of unaligned fields.
    """
    def __init__(self, n, t, h, w, e, stats):
        self.t, self.h, self.e, self.w, self.stats = t, h, e, w, stats
        self.stride = dims(t, e)[0]
        self.count = 0
        self.blocks = d = (2*n+h-1)//h
        self.link = b = d.bit_length()  # null = d
        self.unit = h+2*b
        assert self.stride <= w and self.unit <= w
        off = b+d*self.unit
        end = off+2*n*self.stride
        self.at = {"head": (0, b), "links": (b, off-b), "local": (off, end-off)}
        self.space = [0]*((end+w-1)//w)
        stats["zeroed words"] += len(self.space)
        for j in range(d):
            self.block(j, (j-1 if j else d, j+1, wide.mask(min(h, 2*n-j*h))))
        assert self.count <= 4*d
        stats["initial blocks"] += d

    def block(self, i, update=None):
        b, h = self.link, self.h
        assert 0 <= i < self.blocks
        if update is None:
            z = self.field("links", i*self.unit, self.unit)
            return z >> (b+h), (z >> h) & wide.mask(b), z & wide.mask(h)
        prev, nxt, flags = update
        self.field("links", i*self.unit, self.unit, (((prev << b)+nxt) << h)+flags)

    def erase(self, j, prev, nxt, flags):
        self.block(j, (prev, nxt, flags))
        self.stats["retirements"] += 1
        if flags:
            return
        self.stats["unlinked blocks"] += 1
        if prev == self.blocks:
            self.field("head", 0, self.link, nxt)
            self.stats["removed head"] += 1
        else:
            p, i, f = self.block(prev)
            assert i == j
            self.block(prev, (p, nxt, f))
        if nxt != self.blocks:
            i, n, f = self.block(nxt)
            assert i == j
            self.block(nxt, (prev, n, f))
        if prev != self.blocks and nxt != self.blocks:
            self.stats["removed middle"] += 1
        if nxt == self.blocks:
            self.stats["removed tail"] += 1

    def load(self, i):
        a = wide.Region(self.t, self.stats, self.e)
        # Precisely the paper's f. Region also permits narrower bitmap fields.
        a.f = 4*a.D+8
        a.n = (8*a.s+a.f-1)//a.f
        z = self.field("local", i*self.stride, self.stride)
        checkpoint(a, z)
        if z:
            assert checkpoint(a) == z
        return a

    def feed(self, i, x):
        before = self.count
        j, bit = divmod(i, self.h)
        p, n, flags = self.block(j)
        if flags >> bit & 1:
            a = self.load(i)
            if a.i == self.t:
                self.erase(j, p, n, flags ^ (1 << bit))
            else:
                a.visit(x)
                if a.step and a.step*128 < 64*self.t:
                    self.stats["suspended scoring"] += 1
                elif a.step:
                    self.stats["suspended copy"] += 1
                self.field("local", i*self.stride, self.stride, checkpoint(a))
        else:
            self.stats["retired hits"] += 1
        assert self.count-before <= 20
        self.stats["max update accesses"] = max(self.stats["max update accesses"], self.count-before)

    def query(self, quota):
        before = self.count
        j = self.field("head", 0, self.link)
        answers = []
        visits = blocks = 0
        while j != self.blocks:
            blocks += 1
            _, jnext, flags = self.block(j)
            assert flags
            while flags:
                bit = (flags & -flags).bit_length()-1  # directory lookup oracle
                i = j*self.h+bit
                visits += 1
                a = self.load(i)
                answers.extend((i, x) for x in a.query(min(self.t, quota-len(answers))))
                if len(answers) == quota:
                    assert blocks <= visits == (quota+self.t-1)//self.t
                    assert self.count-before <= 2+4*visits
                    self.stats["queries"] += 1
                    self.stats["returned groups"] += quota
                    return answers
                flags &= flags-1
            j = jnext
        raise AssertionError("ran out of clean groups")


def controls(stats):
    # Distinguish all four choices, including a tie resolved in favor of the
    # first minimum. Discard the entire region between every two arrivals.
    for want in range(4):
        arena = Arena(3, 8, 2, dims(8, 1)[0]+5, 1, stats)
        ref = wide.Direct(8)
        hits = ([0]*8 if want == 0 else list(range(1, 8))+[8*want+1])
        for v in hits+[0]*8:
            x = v*8**7
            arena.feed(0, x)
            costs = ref.visit(x)
            a = arena.load(0)
            assert list(a.query(8)) == [y << (3*(8-ref.level)) for y in ref.clear()[:8]]
        assert costs.index(min(costs)) == want
        assert [a.now.at(j) for j in range(a.s)] == ref.keys
        stats["forced winners"] += 1
        stats["control accesses incl directory setup"] += arena.count

    # These artificial keys need not arise on a stream. Exercise high slots
    # unused by the stream tests, including the last legal local key.
    for t in (8, 9, 13, 32, 43, 128, 151):
        s = 8*t
        top = s*8**t
        keys = list(range(s//2))+list(range(top-s//2, top))
        cost = wide.weight(keys, s.bit_length()-1)
        if t in (8, 32, 128):
            assert cost > 5*s
            stats["failed weight premise"] += 1
            continue
        assert cost <= 5*s
        for e in (1, 3):
            a = wide.Region(t, stats, e)
            for x in keys:
                a.new.append(x)
            assert len(a.new.high) == 2
            b = wide.Region(t, stats, e)
            checkpoint(b, checkpoint(a))
            assert [b.new.at(j) for j in range(s)] == keys
            assert [b.new.rank(x) for x in keys] == list(range(s))
            assert b.new.rank(s//2) is None and b.new.rank(top) is None
            stats["two high round trips"] += 1


def check(record=print):
    rng = Random(33020)
    stats = Counter()
    table = compile_one(stats)

    # Audit the stated parameter inequality without allocating the arrays.
    for p in range(3, 1537):
        for t in {1 << (p-3), (1 << (p-2))-1}:
            dims(t, max(1, p//128))
            stats["width endpoints"] += 1

    def micro(e, x, body, arg, select):
        assert 0 <= arg < 8**e
        if e == 1:
            stats["materialized lookups"] += 1
            return reply(table, x, body, arg, select)
        # The exponent is prohibitive for a full table at e>=2.
        stats["simulated lookups"] += 1
        keys = table_page(e, x, body)
        assert keys
        if select:
            return keys[arg] if arg < len(keys) else None
        return keys.index(arg) if arg in keys else None

    old = wide.micro, wide.encode
    wide.micro, wide.encode = micro, wide.encode.__wrapped__
    try:
        controls(stats)
        for t, n, h in [(1, 9, 1), (2, 10, 3), (3, 11, 2), (5, 9, 5),
                        (8, 7, 3), (13, 4, 2), (19, 5, 3), (27, 3, 1)]:
            r, size = n*t*t, 8*t*8**t
            for e in (1, min(4, (8*t).bit_length()-1)):
                for mode, extra in enumerate((0, 1, 37, 2*dims(t, e)[0]+9)):
                    w = dims(t, e)[0]+extra
                    arena = Arena(n, t, h, w, e, stats)
                    refs = [wide.Direct(t) for _ in range(2*n)]
                    active = list(range(2*n))
                    order = list(range(2*n))
                    if mode == 1:
                        order.reverse()
                    if mode == 2:
                        order = order[h:]+order[:h]
                    stats["banks"] += 1
                    for step in range(r+1):
                        quota = (1, n*t, t, rng.randint(1, n*t))[step % 4]
                        answers = arena.query(quota)
                        used = set()
                        for j, x in answers:
                            assert j in active and x not in refs[j].word
                            assert (j, x) not in used
                            used.add((j, x))
                        expected = []
                        for j in active:
                            ref = refs[j]
                            expected.extend((j, x << (3*(t-ref.level))) for x in ref.clear()[:t])
                            if len(expected) >= quota:
                                break
                        assert answers == expected[:quota]
                        if step == r:
                            break
                        if mode == 3:
                            j = rng.randrange(2*n)
                        else:
                            j = order[step//(t*t+2)]
                        ref = refs[j]
                        if j in active and ref.level < t:
                            x = rng.randrange(size)
                            if step % 3:
                                x = rng.choice(ref.clear()) << (3*(t-ref.level))
                            ref.visit(x)
                        else:
                            x = 0
                            if j in active:
                                active.remove(j)
                        arena.feed(j, x)
                        assert len(active) >= n
                        stats["arrivals"] += 1
                    stats["main accesses incl directory setup"] += arena.count
    finally:
        wide.micro, wide.encode = old
    for k in ("unlinked blocks", "removed head", "removed middle", "removed tail",
              "suspended scoring", "suspended copy", "materialized lookups",
              "simulated lookups", "retired hits", "cross-word fields"):
        assert stats[k] > 0, k
    record("Seed 33020. Sparse local arrivals and directory including retirement, simulated at group granularity.")
    record("The arena counts backing word accesses only. External test oracles, operations inside a register")
    record("and shared table accesses are separate. Zeroing is separate. All one-digit page replies are stored.")
    record("Larger tables, fine selection and directory first bits use direct functions. The four forced"
           " choices add 64 control arrivals to counters for construction, storage and table work.")
    record(str(dict(sorted(stats.items()))))
    record("PASS. Every call resumed from fixed-stride records. Direct history and output checks agree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check()
