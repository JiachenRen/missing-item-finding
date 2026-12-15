"""PUB33, Sec. 7.6. Differential checks for one-word updates.

Python integers model packed fields. All index data survive in bounded
integers. Table functions evaluate the addressed entry, not the whole
preprocessing. The separate oracle uses ordinary lists and full histories.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random


def mask(w):
    return (1 << w) - 1


def repeated(f, n):
    return mask(f*n) // mask(f)


def extract(x, i, f):
    return (x >> (i*f)) & mask(f)


def sum_guards(z, f, n):
    """Each doubled guard has weight one modulo 2**f - 1."""
    assert 0 <= z < 1 << (f*n) and 0 < n < 1 << (f-1)
    doubled = (z & (repeated(f,n) << (f-1))) << 1
    assert doubled < 1 << (f*n+1)
    return doubled % mask(f)


def count_le(x, fields, f, n):
    """Number of unsigned lanes <= x. No borrow crosses a guard."""
    assert 0 <= x < 1 << (f-1)
    one = repeated(f,n)
    assert not (fields & (one << (f-1))) and fields.bit_length() <= f*n
    copies = ((1 << (f-1))+x)*one
    assert fields <= copies < 1 << (f*n)
    return sum_guards(copies-fields, f, n)


def first(bits, f, n, e):
    """Count full lanes below the least set bit, then inspect its lane."""
    assert 0 < bits < 1 << (n*f)
    prev = bits-1
    i = sum_guards(prev-(prev & bits), f, n)
    field = extract(bits, i, f)
    for j in range(0, f, 3*e):
        small = (field >> j) & mask(3*e)
        if small:
            # Table on 3e bits.
            return i*f + j + (small & -small).bit_length()-1
    raise AssertionError("empty selected lane")


@lru_cache(maxsize=16384)
def encode(e, gap, value):
    assert 1 <= gap <= e and 0 <= value < 8**gap
    return sum(extract(value, i, 3) << (4*i) for i in range(gap)) | (8 << (4*(gap-1)))


@lru_cache(maxsize=65536)
def micro(e, head, code, arg, by_rank):
    """A table addressed by 22e+1 bits for fixed e."""
    assert 0 <= head < 8**e and 0 <= code < 1 << (16*e) and 0 <= arg < 8**e
    val = head
    number = 0
    if (number if by_rank else val) == arg:
        return val if by_rank else number
    d = 0
    for i in range(4*e):
        step = extract(code, i, 4)
        # Ignore trailing incomplete instructions in the zero padding.
        val = (val & ~(7 << (3*d))) | ((step & 7) << (3*d))
        d += 1
        if step & 8:
            number += 1
            d = 0
            if (number if by_rank else val) == arg:
                return val if by_rank else number
    return None


def gap(x, y, D, e):
    """Least octal digits to discard, saturated at D+1."""
    z = x ^ y
    if z >> (3*D):
        return D+1
    for j in range((D-1)//e, -1, -1):
        a = extract(z, j, 3*e)
        if a:
            return j*e + (a.bit_length()+2)//3
    raise AssertionError("unordered or repeated key")


class Index:
    """Incremental front coding. The high quotient list has at most nine items."""
    def __init__(self, s, e):
        self.s, self.e = s, e
        self.D = s.bit_length()-1
        self.f = 4*self.D + 8
        assert 1 <= e <= self.D
        self.high = []
        self.heads = self.starts = self.bodies = 0
        self.n = self.size = self.used = 0
        self.prev = 0

    def append(self, x):
        D, e, f = self.D, self.e, self.f
        assert self.size == 0 or x > self.prev
        d = gap(x, self.prev, D, e) if self.size else D+1
        if d > e or self.used + d > 4*e:
            hi = x >> (3*D)
            if not self.high or self.high[-1] < hi:
                self.high.append(hi)
            assert len(self.high) < 10
            h = ((len(self.high)-1) << (3*D)) | (x & mask(3*D))
            self.heads |= h << (f*self.n)
            self.starts |= self.size << (f*self.n)
            self.used = 0
            self.n += 1
        else:
            mark = encode(e, d, x & mask(3*d))
            self.bodies |= mark << ((self.n-1)*16*e + 4*self.used)
            self.used += d
        self.prev, self.size = x, self.size+1
        assert self.n <= 1+5*self.s//e and self.size <= self.s
        assert self.bodies.bit_length() <= self.n*16*e

    def at(self, j):
        assert 0 <= j < self.size
        f, e, D = self.f, self.e, self.D
        b = count_le(j, self.starts, f, self.n)-1
        a = extract(self.heads, b, f)
        code = extract(self.bodies, b, 16*e)
        value = micro(e, a & mask(3*e), code, j-extract(self.starts, b, f), True)
        assert value is not None
        return ((self.high[a >> (3*D)] << (3*D)) |
                (a & mask(3*D) & ~mask(3*e)) | value)

    def rank(self, x):
        f, e, D = self.f, self.e, self.D
        hi = x >> (3*D)
        if hi not in self.high:
            return None
        key = (self.high.index(hi) << (3*D)) | (x & mask(3*D))
        b = count_le(key, self.heads, f, self.n)-1
        if b < 0:
            return None
        v = extract(self.heads, b, f)
        if (v ^ key) >> (3*e):
            return None
        code = extract(self.bodies, b, 16*e)
        r = micro(e, v & mask(3*e), code, key & mask(3*e), False)
        return None if r is None else extract(self.starts, b, f)+r


def weight(values, D):
    """Independent definition using sets, no gap coding."""
    return sum(len({v >> (3*d) for v in values}) << d for d in range(D+1))


def single_bit(x):
    return (x & -x).bit_length()-1

class Region:
    """A frozen entry set, a shrinking set, two indexes and a builder."""
    def __init__(self, t, stats, e=None):
        self.s = s = 8*t
        self.t, self.D, self.i, self.step = t, s.bit_length()-1, 0, 0
        self.e = e if e else max(1, self.D//128)
        self.f = self.D+6
        self.n = (8*s+self.f-1)//self.f
        self.old = self.now = None
        self.selected = self.entry = self.live = mask(s)
        self.hits = 0
        self.stats = stats
        self.begin()

    def begin(self):
        self.read = self.selected
        self.prices = [0]*4
        self.picks = [0]*4
        self.prev = self.count = 0
        self.new = Index(self.s, self.e)

    def choose(self, n):
        return first(n, self.f, self.n, self.e)

    def phase_work(self, j):
        """Exactly 16s/t=128 elementary slot steps per update.

        8s slots to scan, 8s slots to copy (16s total). Each phase tick
        handles 128 such visits. Count both the places doing no work and
        the calls that change the index.
        """
        s, t, D = self.s, self.t, self.D
        if j < 8*s:
            # Scan the selected slots in order while counting their ranks.
            if not (self.read >> j) & 1:
                return
            r = self.count
            self.count += 1
            if not ((self.entry >> j) & 1):
                return
            a = self.parents
            self.parents += 1
            if a >= 4*t:
                return
            b = a//t
            self.picks[b] |= 255 << (8*r)
            v = self.now.at(r) if self.i else r
            for digit in range(8):
                x = 8*v + digit
                d = gap(x, self.prev, D, self.e) if a%t or digit else D+1
                self.prices[b] += mask(d)
                self.prev = x
            return
        j -= 8*s
        if j == 0:
            assert self.parents >= 7*t and self.count == s
            b = min(range(4), key=self.prices.__getitem__)
            assert min(self.prices) <= 5*s and sum(self.prices) <= 20*s
            self.next_set = self.picks[b]
            self.stats["winner "+str(b)] += 1
        if (self.next_set >> j) & 1:
            parent = self.now.at(j//8) if self.i else j//8
            self.new.append(8*parent+j%8)

    def at(self, j):
        if self.i == 0:
            return j
        parent = self.old.at(j//8) if self.i >= 2 else j//8
        return 8*parent + j%8

    def query(self, quota=1):
        bits = self.live
        for _ in range(quota):
            j = self.choose(bits)
            assert j == single_bit(bits)
            yield self.at(j) << (3*(self.t-self.i))
            bits &= bits-1

    def visit(self, x):
        t, s, i = self.t, self.s, self.i
        assert i < t and 0 <= x < s*8**t
        prefix = x >> (3*(t-i))
        # Today: clear an exact prefix via yesterday's index.
        if not i:
            j = prefix
        else:
            pos = self.old.rank(prefix//8) if i >= 2 else prefix//8
            j = 8*pos+prefix%8 if pos is not None else None
        if j is not None:
            self.live &= ~(1 << j)
        # Tomorrow: record every child hit, even before selection.
        r = self.now.rank(prefix) if i else prefix
        if r is not None:
            digit = (x >> (3*(t-i-1))) & 7
            self.hits |= 1 << (8*r+digit)
        if not self.step:
            self.parents = 0
        for j in range(self.step*128, (self.step+1)*128):
            self.phase_work(j)
        self.stats["ticks"] += 1
        self.step += 1
        assert bin(self.live).count("1") >= 6*t
        if self.step == t:
            assert self.new.size == s
            self.last_prices = self.prices  # diagnostic only
            self.old, self.now = self.now, self.new
            self.live = self.entry = self.next_set & ~self.hits
            self.selected = self.next_set
            assert bin(self.entry).count("1") >= 7*t
            self.hits = self.step = 0
            self.i += 1
            self.stats["switches"] += 1
            self.stats["packed pages"] += self.now.n
            self.stats["max high parts"] = max(len(self.now.high), self.stats["max high parts"])
            self.begin()


class Direct:
    """Full-key oracle. Recompute all clean prefixes from the whole word."""
    def __init__(self, t):
        self.t = t
        self.level = 0
        self.keys = list(range(t*8))
        self.word = []

    def clear(self):
        seen = {x >> (3*(self.t-self.level)) for x in self.word}
        return [x for x in self.keys if x not in seen]

    def visit(self, x):
        self.word.append(x)
        t = self.t
        if len(self.word)%t:
            return
        seen = {a >> (3*(t-self.level)) for a in self.word[:-t]}
        good = [v for v in self.keys if v not in seen]
        groups = [[8*v+d for v in good[b*t:(b+1)*t] for d in range(8)] for b in range(4)]
        costs = [weight(g, (8*t).bit_length()-1) for g in groups]
        self.keys = groups[costs.index(min(costs))]
        self.level += 1
        return costs


def compare(a, b, stats):
    t, i = a.t, a.i
    assert b.level == i
    available = b.clear()
    assert bin(a.live).count("1") == len(available)
    expect = [v << (3*(t-i)) for v in available[:t]]
    assert list(a.query(t)) == expect and set(expect).isdisjoint(b.word)
    stats["prefixes"] += 1
    stats["list labels"] += t
    if i and a.step == 0:
        index = a.now
        assert [index.at(j) for j in range(a.s)] == b.keys
        assert weight(b.keys, a.D) == min(a.last_prices)
        for j, x in enumerate(b.keys):
            assert index.rank(x) == j
        stats["indexed keys"] += a.s
        for u, v in zip(b.keys, b.keys[1:]):
            if u+1 != v:
                for miss in (u+1, v-1):
                    assert index.rank(miss) is None
                    stats["near misses"] += 1


def test_lanes(stats):
    for f in range(2, 7):
        for n in range(1, min(1 << (f-1), 4)):
            for vals in combinations(range(1 << (f-1)), n):
                v = sum(a << (i*f) for i, a in enumerate(vals))
                for x in range(1 << (f-1)):
                    # Check against explicit comparisons and the earlier
                    # packed multiplication independently of the residue sum.
                    one = repeated(f,n)
                    guard = one << (f-1)
                    high = ((guard + one*x - v) & guard) >> (f-1)
                    old = extract(high*one,n-1,f)
                    assert count_le(x,v,f,n) == old == sum(y <= x for y in vals)
                    stats["guard comparisons"] += 1
    for n, f in [(1, 8), (2, 4), (3, 5), (4, 4)]:
        for bits in range(1, 1 << (n*f)):
            one = repeated(f,n)
            top = one << (f-1)
            nz = (bits | ((bits | top)-one)) & top
            # The previous multiplication rule only determines the lane.
            lane = n - extract(((nz & -nz) >> (f-1))*one*one,n-1,f)
            hit = first(bits,f,n,1)
            assert hit == single_bit(bits) and hit//f == lane
            stats["lane selections"] += 1


    # Repeats, arbitrary order, maximal number of lanes, and long words.
    rng = Random(33019)
    for f in (2,3,4,5,6,7,8,12,16,32,64,128,260,520):
        g = 1 << (f-1)
        for n in sorted({1,min(3,g-1),min(17,g-1),min(143,g-1)}):
            for trial in range(16):
                target = rng.randrange(g) if trial>1 else trial*(g-1)
                vals = [rng.randrange(g) for _ in range(n)]
                if trial<4:
                    vals = [0 if trial==0 else g-1 if trial==1 else target]*n
                val = sum(x << (f*i) for i,x in enumerate(vals))
                assert count_le(target,val,f,n) == sum(x<=target for x in vals)
                stats["unordered rank"] += 1
                stats["maximal lanes"] += n==g-1
                stats["largest temporary"] = max(stats["largest temporary"],f*n+1)
            for j in range(n):
                for offset in sorted({0,1,f-1,f//2}):
                    i = j*f+offset
                    word = (1 << i) | (rng.getrandbits(f*n-i-1) << (i+1))
                    assert first(word,f,n,max(1,(f-8)//512)) == i
                    stats["forced positions"] += 1


def test_pages(stats, rng):
    for s in (8, 48, 96, 192, 1536):
        D = s.bit_length()-1
        for e in sorted({1, 2, 3, D, max(1, D//2)}):
            # Exercise nonconsecutive long prefixes and multiple pages.
            for _ in range(10):
                highs = sorted(rng.sample(range(8**min(10, s)), 2))
                keys = []
                for h in highs:
                    lo = rng.randrange((8**D)//s)*s
                    keys += [(h << (3*D)) + z for z in
                             sorted(rng.sample(range(lo, lo+s), s//2))]
                assert weight(keys, D) <= 5*s
                idx = Index(s, e)
                for x in keys:
                    idx.append(x)
                assert len(idx.high) == 2
                stats["two-high indexes"] += 1
                assert [idx.at(j) for j in range(s)] == keys
                loc = {x:j for j,x in enumerate(keys)}
                for x in keys:
                    for v in [x, x-1, x+1, x ^ (1 << (3*D))]:
                        if v >= 0:
                            assert idx.rank(v) == loc.get(v)
                            stats["page lookups"] += 1


def test_regions(stats, rng):
    for t in [1, 2, 3, 4, 7, 8, 12, 19, 32, 45]:
        for e in (None, min(4, (8*t).bit_length()-1)):
            for pattern in ("echo", "right", "random", "repeat", "late", "scatter"):
                a, b = Region(t, stats, e), Direct(t)
                compare(a, b, stats)
                for _ in range(t*t):
                    if not a.step:
                        frozen = b.clear()
                    shift = 3*(t-b.level)
                    good = b.clear()
                    if pattern == "echo":
                        x = next(a.query())
                    elif pattern == "right":
                        x = ((good[-1]+1) << shift)-1
                    elif pattern == "random":
                        x = rng.randrange(a.s*8**t)
                    elif pattern == "repeat":
                        x = 0
                    elif pattern == "late":
                        # Strike consecutive children of the selected parent,
                        # including on the switching arrival.
                        parent = frozen[a.step//8]
                        x = (parent*8 + a.step%8) << (shift-3)
                    else:
                        x = (rng.choice(good) << shift) + rng.randrange(1 << shift)
                    a.visit(x)
                    costs = b.visit(x)
                    if costs is not None:
                        assert costs == a.last_prices
                    compare(a, b, stats)
                    if costs is not None and ((x >> (shift-3)) in b.keys):
                        stats["last-tick chosen hits"] += 1
                stats["regions"] += 1


    # Three misaligned windows followed by a perfectly aligned last one.
    a, b = Region(8,stats), Direct(8)
    for v in [1,2,3,4,5,6,7,30] + [0]*8:
        x = v * 8**7
        a.visit(x)
        b.visit(x)
        compare(a,b,stats)
    assert a.last_prices == [208,208,208,204]
    assert all(stats["winner "+str(j)] > 0 for j in range(4))


def test_banks(stats, rng):
    for t in (1, 2, 4, 7, 11):
        for n in (2, 3, 5):
            r, b, unit = n*t*t, n*t, 8*t*8**t
            for k in (1, t+1, b, 2*b+1, 4*b-1):
                a = (k+b-1)//b
                m = max(16*(r+k)*8**t, 2*n*a*unit+1)
                bank = [Region(t, stats) for _ in range(2*n)]
                history = set()

                def answers():
                    out = []
                    for i, obj in enumerate(bank):
                        if obj is None:
                            continue
                        for y in obj.query(t):
                            x = (i*unit+y)*a
                            out.extend(range(x, x + min(a,k-len(out))))
                            if len(out)==k:
                                return out
                    raise AssertionError("no live supply")

                for i in range(r+1):
                    out = answers()
                    assert len(set(out)) == len(out) == k and out == sorted(out)
                    assert 0 <= out[0] and out[-1] < m and history.isdisjoint(out)
                    stats["bank queries"] += 1
                    stats["expanded answers"] += k
                    if i == r:
                        break
                    if i <= t*t:
                        x = rng.randrange(unit*a)
                    elif i%4 == 0:
                        x = m-1
                    elif i%4 == 1:
                        x = out[0]
                    elif i%4 == 2:
                        x = rng.randrange(m)
                    else:
                        x = 0
                    history.add(x)
                    j, local = divmod(x//a, unit)
                    if j >= len(bank) or bank[j] is None:
                        stats["ignored"] += 1
                    elif bank[j].i == t:
                        bank[j] = None
                        stats["retirements"] += 1
                    else:
                        bank[j].visit(local)


def check(record):
    rng = Random(33016)
    stats = Counter()
    test_lanes(stats)
    test_pages(stats, rng)
    test_regions(stats, rng)
    test_banks(stats, rng)
    assert stats["last-tick chosen hits"] and stats["retirements"]
    record("One-word updates, seeds 33016 and 33019 (guard tests). 128 scheduled slot visits per local tick. "
           "Modular guard sums checked against multiplication and direct tests. Microtable entries "
           "are evaluated on demand, with ordinary lists for the oracle.")
    record(str(dict(sorted(stats.items()))))


def tagged(record):
    """Check arithmetic routing at the threshold, saturation and short last block."""
    from math import isqrt
    from packed import Directory, live_indices, Buckets

    class Group:
        def __init__(self, total, k, m):
            self.k = k
            R = m//(total+k)
            if R < 128:
                self.dense = Buckets(total,m,k,3)
                return
            self.dense = None
            t = min(isqrt(total), (R.bit_length()-5)//3)
            assert t > 0 and (16*(total+k)) << (3*t) <= m
            n = (total+t*t-1)//(t*t)
            self.t, self.unit, self.a = t, 8*t*8**t, (k+n*t-1)//(n*t)
            self.slots = [Region(t, stats) for _ in range(2*n)]
            self.flags = Directory(2*n,3)
            assert self.a*2*n*self.unit <= m

        def query(self):
            k = self.k
            if self.dense:
                return self.dense.query()
            ans = []
            for j in live_indices(self.flags):
                for v in self.slots[j].query(self.t):
                    x = (j*self.unit+v)*self.a
                    ans.extend(range(x,x+min(k-len(ans),self.a)))
                    if len(ans) == k:
                        return tuple(ans)
            raise AssertionError("insufficient live pool")

        def feed(self, x):
            if self.dense:
                self.dense.feed(x,stats)
                return
            j, y = divmod(x//self.a, self.unit)
            if j >= len(self.slots) or not self.flags.live(j):
                stats['ignored'] += 1
            elif self.slots[j].i == self.t:
                self.flags.erase(j)
                stats['retired'] += 1
            else:
                self.slots[j].visit(y)

    stats, rng = Counter(), Random(33017)
    cases = [(3,5,2,0), (6,8,39,3), (9,9,9,100), (7,9,23,4096),
             (4,2,1,7), (5,7,172,6), (33,4,4,64),
             (1081,4,7,65), (1057,4,1,65), (11,19,2,193)]
    for p,r,k,H in cases:
        m = (r+k) << H
        cap = 64*(isqrt(p*r-1)+1)
        h = min((m//(r+k)).bit_length()-1,cap)
        g = 1 if h <= 32*(isqrt(r-1)+1) else min(p,(h*h+r-1)//r)
        stats["partial block"] += p%g != 0
        stats["saturated"] += h != H
        stats["shared"] += g > 1
        stats["separate"] += g == 1
        groups = [Group(g*r,k,m) for _ in range(0,p,g)]
        touched = [set() for _ in groups]
        seen = [set() for _ in range(p)]
        tags = list(range(p))*r
        rng.shuffle(tags)
        for tick,i in enumerate(tags):
            j = i//g
            bank = groups[j]
            out = bank.query()
            assert len(set(out))==len(out)==k and 0<=min(out)<=max(out)<m
            assert touched[j].isdisjoint(out)
            # Echo a response even for mixed histories. Also target the first
            # region up to and beyond its retirement threshold.
            if not bank.dense and tick < bank.t**2+1:
                x = rng.randrange(bank.a*bank.unit)
            elif tick%7 == 0:
                x = m-1
            elif tick%5 == 0:
                x = rng.randrange(m)
            else:
                x = rng.choice(out)
            bank.feed(x)
            touched[j].add(x)
            seen[i].add(x)
            assert touched[j].isdisjoint(bank.query())
            stats["tag updates"] += 1
        for i in range(p):
            ans = groups[i//g].query()
            assert len(set(ans))==len(ans)==k and seen[i].isdisjoint(ans)
            stats["final labels"] += len(ans)
        stats["groups"] += len(groups)
    assert stats["retired"] and stats["shared"] and stats["partial block"] and stats["saturated"]
    record("One-word tagged groups, seed 33017. Per-tag histories and pooled avoidance. "
           +str({k:stats[k] for k in ("tag updates","final labels","groups","shared",
                                      "separate","partial block","saturated","retired","ignored")}))


if __name__ == "__main__":
    check(print)
    tagged(print)
