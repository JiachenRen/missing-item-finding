"""PUB33, Propositions 10 and 11. Executable semantics for the three tabulated scans.

Five-bit events, low event first. Integer shifts emulate packed slices.
Only the clipped arguments of @lru_cache functions are table keys. We sample
entries on demand and vary the chunk width, including unrealistically large
widths to exercise boundary cases. Python object sizes, dictionary lookups
and the arithmetic on whole packed arrays do not model RAM resources.
"""
from collections import Counter
from functools import lru_cache
from math import isqrt
from random import Random

ROOT, OPEN, END, UP = range(4)
DOWN, MASK = 4, 8   # DOWN+d (four digits), MASK+b (16 hit patterns)
cov = Counter()


def low(n):
    return (1 << n) - 1


def pack(events):
    return sum(x << (5*i) for i, x in enumerate(events))


def events(word, n):
    for i in range(n):
        yield (word >> (5*i)) & 31


def chunks(code, h):
    a, n = code
    assert a >> (5*n) == 0
    for i in range(0, n, h):
        z = min(h, n-i)
        yield i, z, (a >> (5*i)) & low(5*z)


def clip(x, limit):
    return max(-limit-1, min(x, limit+1))


def oracle(t, d, leaves, marks):
    """Independent encoding of an explicit set of equal-depth addresses."""
    roots = {}
    for u in leaves:
        v = roots.setdefault(u >> (2*d), {})
        for j in reversed(range(d)):
            v = v.setdefault((u >> (2*j)) & 3, {})
        v[None] = marks.get(u, 0)
    out = []

    def visit(v):
        if None in v:
            out.append(MASK+v[None])
        else:
            for digit in sorted(v):
                out.append(DOWN+digit)
                visit(v[digit])
                out.append(UP)
    for i in range(t):
        out.append(ROOT)
        if i in roots:
            out.append(OPEN)
            visit(roots[i])
            out.append(END)
    return pack(out), len(out)


@lru_cache(32768)
def hit_table(h, n, a, offset, mismatch, window):
    """offset = target root minus current root. Mismatch counts a suffix."""
    out, roots, depth, base = [], 0, 0, mismatch
    for x in events(a, n):
        if x == ROOT:
            roots += 1
        elif x == UP:
            depth -= 1
            mismatch = max(0, mismatch-1)
        elif DOWN <= x < DOWN+4 or x >= MASK:
            digit = (window >> (2*(h-depth))) & 3
            if x < MASK:
                depth += 1
                if mismatch or x-DOWN != digit:
                    mismatch += 1
            elif offset == roots and not mismatch:
                x = MASK+((x-MASK) | (1 << digit))
        out.append(x)
    return pack(out), roots, depth, mismatch-base


def mark(code, t, x, h):
    """Symbol x is relative to a bucket. Its low t base-four digits are the path."""
    root, depth, mismatch, out = -1, 0, 0, 0
    for i, n, a in chunks(code, h):
        # Digit at the starting depth is in slot h of the padded window.
        target = x >> (2*t)
        digits = x & low(2*t)
        window = ((digits << (2*(h+1))) >> (2*(t-depth))) & low(4*h+2)
        if mismatch > h:
            cov['clipped mismatches'] += 1
        b, nr, dd, dm = hit_table(h, n, a, clip(target-root, h),
                                  min(h+1, mismatch), window)
        out |= b << (5*i)
        root, depth, mismatch = root+nr, depth+dd, mismatch+dm
        assert 0 <= mismatch <= depth <= t
    assert (root, depth, mismatch) == (t-1, 0, 0)
    return out, code[1]


def patch(a, n, k, remove, b, m):
    """Replace the last remove entries by m entries of k bits each."""
    assert remove <= n and not (b >> (k*m))
    if remove:
        cov['cross-chunk deletions'] += 1
    return (a & low(k*(n-remove))) | (b << (k*(n-remove))), n-remove+m


@lru_cache(32768)
def prune_table(n, a, pending, left, right):
    """Select ranks [left,right) relative to the first unhit child of this chunk."""
    remove, out, clean, initial, reset = 0, [], 0, pending, False
    for x in events(a, n):
        if x == ROOT:
            assert not pending
            out.append(x)
        elif x == OPEN or DOWN <= x < DOWN+4:
            pending += 1
            out.append(x)
        elif x >= MASK:
            for digit in range(4):
                if (x-MASK) & (1 << digit):
                    continue
                if left <= clean < right:
                    out.extend([DOWN+digit, MASK, UP])
                    pending, reset = 0, True
                clean += 1
        else:
            assert x in (END, UP)
            if pending:
                pending -= 1
                if out:
                    out.pop()
                else:
                    remove += 1
            else:
                out.append(x)
    assert len(out) <= 12*n
    return remove, pack(out), len(out), clean, reset, pending if reset else pending-initial


def candidate(code, t, start, h):
    val = length = pending = clean = 0
    for _, n, a in chunks(code, h):
        pops, b, m, dc, reset, new = prune_table(
            n, a, min(h+1, pending), clip(start-clean, 4*h), clip(start+t-clean, 4*h))
        if pending > h:
            cov['large pending reset' if reset else 'large pending delta'] += 1
        val, length = patch(val, length, 5, pops, b, m)
        pending = new if reset else pending+new
        clean += dc
        assert 0 <= pending <= length <= code[1]+2*t
    assert pending == 0 and clean >= 2*t
    return val, length


@lru_cache(32768)
def answer_table(n, a, done):
    roots = remove = 0
    out, mask, used = [], None, 0
    for x in events(a, n):
        used += 1
        if x == ROOT:
            roots += 1
        elif x == UP:
            if out:
                out.pop()
            else:
                remove += 1
        elif DOWN <= x < DOWN+4:
            out.append(x-DOWN)
        elif x >= MASK and (done or x-MASK != 15):
            mask = x-MASK
            break
    # The patch is precomputed with the oldest surviving digit most significant.
    b = sum(x << (2*i) for i, x in enumerate(reversed(out)))
    return remove, b, len(out), roots, used, mask


def leaves(code, t, done, h):
    """Resume just after a successful mask. Preserve the path for the next lookup."""
    path = depth = i = lookups = masks = 0
    root = -1
    while i < code[1]:
        n = min(h, code[1]-i)
        a = (code[0] >> (5*i)) & low(5*n)
        remove, b, m, nr, used, mask = answer_table(n, a, done)
        root += nr
        assert remove <= depth and b.bit_length() <= 2*m
        path = ((path >> (2*remove)) << (2*m)) | b
        depth += m-remove
        assert 1 <= used <= n and (mask is not None or used == n)
        i += used
        lookups += 1
        if mask is None:
            continue
        masks += 1
        assert lookups <= masks + code[1]//h
        assert 0 <= root < t and (depth == t if done else depth < t)
        result = (root << (2*depth)) | path
        if done:
            yield result
        else:
            for digit in range(4):
                if not ((mask >> digit) & 1):
                    yield (4*result+digit) << (2*(t-depth-1))


def answer(code, t, done, h):
    return next(leaves(code, t, done, h))


def check_phase(b, d, front, marks, h, expected):
    """Used by verify.py for every mask of the breadth-first reference."""
    code = oracle(b, d, front, marks)
    assert code[1] <= 2*b+2*(2*b+d)
    trial = [candidate(code, b, start, h) for start in (0, b)]
    clean = [4*u+i for u in front for i in range(4) if not ((marks.get(u, 0) >> i) & 1)]
    assert answer(code, b if d < b else d+1, False, h) == clean[0] << (2*max(0, b-d-1))
    for start, new in zip((0, b), trial):
        assert new == oracle(b, d+1, clean[start:start+b], {})
    assert min(trial, key=lambda v: v[1]) == oracle(b, d+1, expected, {})
    cov['two-candidate comparisons'] += 1


class Directory:
    """Head choice and idempotent deletions, one doubly linked cell per block."""
    def __init__(self, n, h):
        self.head, self.h = 0, h
        self.bits = [low(min(h, n-i)) for i in range(0, n, h)]
        self.prev = [None] + list(range(len(self.bits)-1))
        self.next = list(range(1, len(self.bits))) + [None]

    def first(self):
        a = self.bits[self.head]
        assert a
        return self.head*self.h+(a & -a).bit_length()-1

    def live(self, x):
        i, j = divmod(x, self.h)
        return (self.bits[i] >> j) & 1

    def erase(self, x):
        if not self.live(x):
            return
        i, j = divmod(x, self.h)
        self.bits[i] ^= 1 << j
        if not self.bits[i]:
            u, v = self.prev[i], self.next[i]
            if u is None:
                self.head = v
            else:
                self.next[u] = v
            if v is not None:
                self.prev[v] = u
            cov['directory blocks removed'] += 1
        assert self.head is not None


def capped(x, width, word, limit):
    """MSW frame. The iterator, not the reader, knows the number of words."""
    y = 0
    for i in reversed(range((width+word-1)//word)):
        v = (x >> (i*word)) & low(word)
        if y < limit:
            y = min(limit, (y << word)+v)
    return y


class Array:
    """Fixed-stride forest records (code, length, number of arrivals)."""
    def __init__(self, r, m, h):
        self.h, self.word = h, (r+2).bit_length()+5
        self.width = (m-1).bit_length()  # framing supplied to the simulator
        bound = capped(m, m.bit_length(), self.word, r << (2*isqrt(r)))
        self.t = t = ((bound//r).bit_length()-1)//2
        assert t == min(isqrt(r), ((m//r).bit_length()-1)//2)
        if not t:
            self.flags, self.limit = Directory(r+1, h), r+1
            return
        self.init_regions(t, (r+t*t-1)//(t*t), h)
        assert r <= self.g*t*t and self.g*t <= r and self.limit <= m

    def init_regions(self, t, g, h):
        self.t, self.g, self.h = t, g, h
        self.flags, self.limit = Directory(g, h), (g*t) << (2*t)
        self.lenbits, self.ck = (8*t).bit_length(), (t*t).bit_length()
        self.stride = 40*t+self.lenbits+self.ck
        self.arena = 0
        for i in range(g):
            self.put(i, 0, (pack([ROOT, OPEN, MASK, END]*t), 4*t))

    def get(self, i):
        z = (self.arena >> (i*self.stride)) & low(self.stride)
        n = (z >> self.ck) & low(self.lenbits)
        return z & low(self.ck), (z >> (self.ck+self.lenbits), n)

    def put(self, i, j, code):
        a, n = code
        assert j <= self.t**2 and n <= 8*self.t and not (a >> (5*n))
        z = (((a << self.lenbits) | n) << self.ck) | j
        offset = i*self.stride
        self.arena &= ~(low(self.stride) << offset)
        self.arena |= z << offset
        assert self.arena.bit_length() <= self.g*self.stride and self.get(i) == (j, code)

    def read(self):
        i = self.flags.first()
        if not self.t:
            return i
        j, code = self.get(i)
        done = j == self.t**2
        cov['completed readouts'] += done
        return ((i*self.t) << (2*self.t)) + answer(code, self.t, done, self.h)

    def feed(self, x):
        v = capped(x, self.width, self.word, self.limit)
        assert v == min(x, self.limit)
        t = self.t
        if v == self.limit:
            cov['ignored outside'] += 1
        elif not t:
            self.flags.erase(v)
        else:
            i, root = divmod(v >> (2*t), t)
            if not self.flags.live(i):
                cov['ignored retired'] += 1
                return
            j, code = self.get(i)
            if j == t*t:
                self.flags.erase(i)
                cov['retired'] += 1
                return
            relative = (root << (2*t)) | (v & low(2*t))
            code = mark(code, t, relative, self.h)
            if (j+1) % t == 0:
                code = min((candidate(code, t, start, self.h) for start in (0, t)),
                           key=lambda c: c[1])
                cov['packed rebuilds'] += 1
            self.put(i, j+1, code)


def exercise(record):
    rng = Random(33010)
    # Long single chains and re-entry after mismatches, including clipped controls.
    for t in (1, 2, 5, 9, 37, 72):
        for d in sorted({0, t//2, t-1}):
            front = sorted(rng.sample(range(t*4**d), t)) if d < 20 else [
                (i << (2*d))+rng.getrandbits(2*d) for i in range(t)]
            # Shapes here may exceed the optimized record size, to stress the scans.
            for h in (1, 2, 3, 7, 15, 64):
                seed, mask = oracle(t, d, front, {}), {}
                trials = [rng.randrange(t << (2*t)) for _ in range(4)]
                trials += [(u*4+(i%4)) << (2*(t-d-1)) for i, u in enumerate(front[:6])]
                for x in trials:
                    seed = mark(seed, t, x, h)
                    u = x >> (2*(t-d))
                    if u in front:
                        mask[u] = mask.get(u, 0) | (1 << ((x >> (2*(t-d-1))) & 3))
                    assert seed == oracle(t, d, front, mask)
                    cov['mark oracle checks'] += 1
                for offset in (0, t):
                    clean = [4*u+i for u in front for i in range(4)
                             if not ((mask.get(u, 0) >> i) & 1)]
                    if len(clean) >= 2*t:
                        nxt = candidate(seed, t, offset, h)
                        assert nxt == oracle(t, d+1, clean[offset:offset+t], {})
    for h in (1, 3, 8, 17):
        for r in (1, 2, 5, 16, 37, 100, 257, 625):
            for m in sorted({r+1, 4*r-1, 4*r, 16*r, 64*r, r << (2*isqrt(r)), (1 << 521)+1}):
                for mode in range(4):
                    run, seen = Array(r, m, h), set()
                    for j in range(r+1):
                        y = run.read()
                        assert 0 <= y < m and y not in seen
                        cov['prefix queries'] += 1
                        if j == r:
                            break
                        x = (y, 0, rng.randrange(m), rng.randrange(run.limit))[mode]
                        seen.add(x)
                        run.feed(x)
                        cov['arrivals'] += 1
    for key in ['large pending delta', 'large pending reset', 'clipped mismatches',
                'completed readouts', 'retired', 'ignored retired', 'cross-chunk deletions']:
        assert cov[key], key
    record("Proposition 10, seed 33010. Five-bit events. On-demand clipped tables, "
           "entry semantics only. Chunk widths 1/2/3/7/15/64 for long paths, 1/3/8/17 for streams.")
    record(str(dict(sorted(cov.items()))))


def live_indices(flags):
    j = flags.head
    while j is not None:
        x = flags.bits[j]
        while x:
            yield j*flags.h+(x & -x).bit_length()-1
            x &= x-1
        j = flags.next[j]


def floor_shift(x, y):
    assert x >= y > 0
    d = x.bit_length()-y.bit_length()
    return d - int((y << d) > x)


class Grouped(Array):
    """Proposition 11. Two banks, with a consecutive symbols per leaf."""
    def __init__(self, r, m, k, h, short=False):
        scale = 4 if short else 2
        assert m >= 4*scale*(r+k)
        t = min(isqrt(r), floor_shift(m,scale*(r+k))//2)
        self.k = k
        n = (r+t*t-1)//(t*t)
        self.a = (k+n*t-1)//(n*t)
        if short:
            self.a = 1 << (1+floor_shift(k-1, n*t)) if k > n*t else 1
        # Fix t independently of r when constructing the two banks.
        self.init_regions(t, 2*n, h)
        self.word = self.width = m.bit_length()
        assert self.limit*self.a <= m and n*t <= r and self.a*n*t >= k

    def feed(self, x):
        super().feed(x//self.a)

    def query(self, counts):
        t, a = self.t, self.a
        out, visits = [], 0
        for i in live_indices(self.flags):
            visits += 1
            j, code = self.get(i)
            counts["complete-region visits"] += j == t*t
            generator = leaves(code, t, j == t*t, self.h)
            for z in range(t):
                start = a*(((i*t) << (2*t)) + next(generator))
                out.extend(range(start, start+min(a, self.k-len(out))))
                if len(out) == self.k:
                    assert visits == (self.k+t*a-1)//(t*a) <= self.g//2
                    counts["multiple regions"] += visits > 1
                    counts["partial last region"] += z+1 < t
                    counts["partial last group"] += self.k % a != 0
                    return tuple(out)
        raise AssertionError("insufficient live records")


def decode(s, a, record):
    """s unary counts with zero delimiters, then their fixed-width remainders."""
    high = []
    for i in range(s):
        while record & 1:
            high.append(i)
            record >>= 1
        record >>= 1
    assert len(high) <= s
    values = tuple((z << a) | ((record >> (j*a)) & low(a)) for j,z in enumerate(high))
    assert not record >> (a*len(high)) and tuple(sorted(values)) == values
    return values


@lru_cache(32768)
def append_table(s, a, record, x):
    values = sorted((*decode(s, a, record), x))
    assert len(values) <= s and 0 <= x < s << a
    # The jth one follows all preceding ones and one zero per lower quotient.
    out = sum(1 << ((v >> a)+j) for j,v in enumerate(values))
    out |= sum((v & low(a)) << (s+len(values)+j*a) for j,v in enumerate(values))
    assert out.bit_length() <= s*(a+2) and decode(s, a, out) == tuple(values)
    return out, len(values) == s


class Buckets:
    def __init__(self, r, m, k, h, size=None):
        self.k, self.m, self.r = k, m, r
        self.flags = Directory(r+k, h) if k <= r else None
        if self.flags:
            return
        self.size = (m-k)//r if size is None else size
        self.g = g = (m+self.size-1)//self.size
        self.a = a = ((g-1)//r).bit_length()
        assert g <= r << a and g > r and g <= 3*(r+k)
        self.s = s = h//(a+2)
        if s:
            self.width = s << a
            self.heads = [None]*((g+self.width-1)//self.width)
            self.pool = []
        else:
            self.bits, self.raw, self.used = (g-1).bit_length(), 0, 0

    def feed(self, x, counts):
        if self.flags:
            if x < self.r+self.k:
                self.flags.erase(x)
            counts['bitmap updates'] += 1
            return
        y = x//self.size
        if not self.s:
            self.raw |= y << (self.bits*self.used)
            self.used += 1
            counts['packed index updates'] += 1
            return
        u, v = divmod(y, self.width)
        j = self.heads[u]
        if j is None or self.pool[j][2]:
            counts['record links'] += j is not None
            self.heads[u] = len(self.pool)
            self.pool.append((j,0,False))
            j = len(self.pool)-1
        prev, rec, _ = self.pool[j]
        self.pool[j] = (prev, *append_table(self.s, self.a, rec, v))
        assert len(self.pool) <= 2*((self.r+self.s-1)//self.s)
        counts['pocket updates'] += 1

    def vacant(self):
        if not self.s:
            for start in range(0, self.g, self.r):
                hits = 0
                for j in range(self.used):
                    y = ((self.raw >> (self.bits*j)) & low(self.bits))-start
                    if 0 <= y < self.r:
                        hits |= 1 << y
                for q in range(min(self.r, self.g-start)):
                    if not hits & (1 << q):
                        yield start+q
            return
        for i,j in enumerate(self.heads):
            hits = 0
            while j is not None:
                j, rec, _ = self.pool[j]
                for q in decode(self.s, self.a, rec):
                    hits |= 1 << q
            for q in range(min(self.width, self.g-i*self.width)):
                if not hits & (1 << q):
                    yield i*self.width+q

    def query(self):
        from itertools import islice
        if self.flags:
            return tuple(islice(live_indices(self.flags), self.k))
        out = []
        for i in self.vacant():
            x = i*self.size
            out.extend(range(x, min(x+self.size, self.m, x+self.k-len(out))))
            if len(out) == self.k:
                return tuple(out)
        raise AssertionError("insufficient unhit buckets")


def lists(record):
    from itertools import islice, combinations_with_replacement
    rng, checks = Random(33011), Counter()
    for a in range(4):
        for s in range(1, 5):
            for n in range(s):
                for v in combinations_with_replacement(range(s << a), n):
                    rec = 0
                    for x in v:
                        rec, _ = append_table(s, a, rec, x)
                    for x in range(s << a):
                        new, full = append_table(s, a, rec, x)
                        assert decode(s, a, new) == tuple(sorted((*v,x))) and full == (n+1 == s)
                        checks['exhaustive pocket insertions'] += 1
    for h in (1, 3, 8, 14):
        for r in (1, 2, 7, 16, 40, 121):
            for k in sorted({1, 3, 7, r, r+1, 2*r, 4*r+7}):
                for m in sorted({r+k, r+k+1, 3*(r+k), 8*(r+k)-1, 8*(r+k),
                                 32*(r+k), (2*(r+k)) << (2*isqrt(r)), 2**311+17}):
                    for mode in range(3):
                        c, seen = Buckets(r, m, k, h), set()
                        forest = Grouped(r, m, k, h) if m >= 8*(r+k) else None
                        for j in range(r+1):
                            out = c.query()
                            if c.flags:
                                want = tuple(islice((x for x in range(r+k) if x not in seen), k))
                            else:
                                occupied = {x//c.size for x in seen}
                                want = tuple(islice((v for i in range(c.g) if i not in occupied
                                                     for v in range(i*c.size, min(m,(i+1)*c.size))), k))
                            assert out == want and len(out) == k and seen.isdisjoint(out)
                            checks['support prefixes'] += 1
                            if forest:
                                out = forest.query(checks)
                                assert len(set(out)) == len(out) == k and seen.isdisjoint(out)
                                assert 0 <= min(out) and max(out) < m
                                checks['forest prefixes'] += 1
                            if j == r:
                                break
                            # Repeats at one address force retirement and linked records.
                            # Taking the first answer also stresses exact phase boundaries.
                            x = (0, out[0], rng.randrange(m))[mode]
                            if forest:
                                counts = forest.flags.live(0)
                                forest.feed(x)
                                checks['first region retired'] += counts and not forest.flags.live(0)
                            c.feed(x, checks)
                            seen.add(x)
    for key in ('record links', 'multiple regions', 'partial last region',
                'partial last group', 'first region retired', 'complete-region visits',
                'pocket updates', 'packed index updates', 'bitmap updates'):
        assert checks[key], key
    record("Proposition 11, seed 33011. Constant repeat, prior output and uniform inputs. "
           "Exhaustive pocket insertions for capacity 1..4 and low width 0..3.")
    record(str(dict(sorted(checks.items()))))


def short_words(record):
    """Corollary 12. Check shifts on both sides of powers, then bounded complete outputs."""
    rng, checks = Random(33012), Counter()
    for r in (1, 2, 8, 25, 64, 127):
        for k in (1, r, r+1, 3*r+2, 2**64-1, 2**256+1, 2**2048-3):
            word = (r+2).bit_length()+k.bit_length().bit_length()+4
            for m in sorted({r+k, r+k+1, 2*r+k, 16*(r+k)-1, 16*(r+k), 16*(r+k)+1,
                             64*(r+k)-1, 64*(r+k), 256*(r+k), 2**4097+27}):
                # All sizes, including universes so large no answer tape is built.
                cap = (4*(r+k)) << (2*isqrt(r))
                cm = capped(m, m.bit_length(), word, cap)
                assert cm == min(m,cap)
                if cm >= 16*(r+k):
                    t = floor_shift(cm, 4*(r+k))//2
                    n = (r+t*t-1)//(t*t)
                    b = n*t
                    a = 1 << (floor_shift(k-1,b)+1) if k > b else 1
                    assert 0 < t <= isqrt(r) and b*a >= k and ((2*b*a) << (2*t)) <= m
                    assert a == 1 << ((k-1)//b).bit_length()
                    checks['group shifts'] += 1
                if k > r:
                    cap_m = min(m,16*(r+k))
                    e = floor_shift(cap_m-k, r)
                    g = ((cap_m-1) >> e)+1
                    assert (r << e) <= cap_m-k < (r << (e+1))
                    assert g <= 3*(r+k) and (g-1)*(cap_m-k) <= 2*cap_m*r
                    checks['bucket shifts'] += 1
                if k > 1000:
                    continue
                small = min(m,16*(r+k))
                size = 1 << floor_shift(small-k, r)
                for h in (1, 10):
                    c, seen = Buckets(r, small, k, h, size), set()
                    forest = Grouped(r, cm, k, h, short=True) if cm >= 16*(r+k) else None
                    for j in range(r+1):
                        ans = c.query()
                        if k <= r:
                            want = [x for x in range(r+k) if x not in seen][:k]
                        else:
                            bad = {x//size for x in seen if x < small}
                            want = [x for x in range(small) if x//size not in bad][:k]
                        assert tuple(want) == ans
                        checks['short support prefixes'] += 1
                        if forest:
                            ans = forest.query(checks)
                            assert max(ans) < m and len(set(ans)) == k and seen.isdisjoint(ans)
                            checks['short forest prefixes'] += 1
                        if j == r:
                            break
                        x = (ans[0], ans[-1], m-1, rng.randrange(m))[j%4]
                        seen.add(x)
                        width = (m-1).bit_length()
                        y = capped(x, width, word, small)
                        if y < small:
                            c.feed(y, checks)
                        if forest:
                            y = capped(x, width, word, cm)
                            if y < cm:
                                forest.feed(y)
    record("Corollary 12, seed 33012. Full outputs for k <= 1000, shift bounds only for huge lists.")
    record(str(dict(sorted(checks.items()))))


class WordSlices:
    """Test memory for a single regional operation with deliberately unaligned fields.

    A slice is at most one word wide. Counters charge backing reads and writes.
    The test harness and the independent expected answers are outside this array.
    """
    def __init__(self, w, t, align, stats):
        self.w, self.align, self.stats = w, align, stats
        self.at = {}
        self.count = 0
        end = align
        for name, size in (('record', 40*t), ('path', 2*t), ('input', 2*t),
                           ('first', 50*t), ('second', 50*t)):
            self.at[name] = (end, size)
            end += size
        assert end == align+144*t
        self.space = [low(w)]*((end+w-1)//w)  # nonzero scratch, incl. padding

    def field(self, name, pos, n, put=None):
        start, capacity = self.at[name]
        w = self.w
        assert 0 <= pos <= pos+n <= capacity and 0 <= n <= w
        if put is not None:
            assert 0 <= put <= low(n)
        if not n:
            return 0
        q, s = divmod(start+pos, w)
        first = min(n, w-s)
        self.stats['cross-word fields'] += first < n
        ans = 0
        for idx, at, length, shift in ((q, s, first, 0), (q+1, 0, n-first, first)):
            if not length:
                continue
            old = self.space[idx]
            self.count += 1
            mask = low(length)
            if put is None:
                ans |= ((old >> at) & mask) << shift
            else:
                keep = old & (low(w) ^ (mask << at))
                self.space[idx] = keep | (((put >> shift) & mask) << at)
                self.count += 1
                assert self.space[idx] <= low(w)
        return ans

    def window(self, pos, length):
        # [pos,pos+length) in the low-end-first input buffer with zero padding.
        _, size = self.at['input']
        a, b = max(0, pos), min(size, pos+length)
        if a >= b:
            return 0
        return self.field('input', a, b-a) << (a-pos)

    def load_oracle(self, name, value, length):
        # Harness initial conditions, never called within a simulated scan.
        for i in range(0, length, self.w):
            n = min(self.w, length-i)
            self.field(name, i, n, (value >> i) & low(n))

    def check_oracle(self, name, length, value):
        # Inspect whole words outside the operation count, including the last slice.
        assert value.bit_length() <= length
        for i in range(0, length, self.w):
            n = min(self.w, length-i)
            assert self.field(name, i, n) == (value >> i) & low(n)


def word_slices(record):
    """Execute the three clipped scans on bounded words. No whole-record access."""
    rng, checks = Random(33013), Counter()

    def fields(limit, *args):
        # Encode signed inputs by biasing before this call. Check actual widths.
        assert sum(bits for _, bits in args) <= limit
        assert all(0 <= x <= low(bits) for x, bits in args)

    def charge(mem, before, cap):
        touched = mem.count - before
        assert 0 < touched <= cap
        checks['lookups'] += 1
        checks['word accesses'] += touched
        checks['max per lookup'] = max(checks['max per lookup'], touched)

    for h in (1, 2, 3, 7):
        w = 83*h+1
        # Exercise every crossing with a nonzero neighbor on both sides.
        for s in range(w):
            mem = WordSlices(w, w, s, checks)
            for length in {1, w, w//2, min(w, w-s+1)}:
                v = rng.getrandbits(length)
                mem.field('record', 0, length, v)
                assert mem.field('record', 0, length) == v
                assert mem.space[0] & low(s) == low(s)
                assert mem.field('record', length, w) == low(w)
                mem.field('record', 0, length, low(length))
                checks['guard trials'] += 1
        for t in (1, 4, 17, 47, 83, 129, 257, 384):
            for d in sorted({0, 1, t//2, t-1, t}):
                # An interval of t consecutive addresses at any depth, based
                # on a root boundary. The compressed forest fits 8t tokens.
                room = t - ((t-1) >> (2*d)) - 1
                base = rng.randint(0, room) << (2*d)
                front = list(range(base, base+t))
                masks = {}
                if d < t:
                    for s in rng.sample(range(4*t), t-1):
                        u = front[s//4]
                        masks[u] = masks.get(u, 0) | 1 << (s%4)
                code, size = oracle(t, d, front, masks)
                assert size <= 8*t
                for mode in range(3):
                    mem = WordSlices(w, t, rng.randrange(w), checks)
                    mem.load_oracle('record', code, 5*size)
                    marked = dict(masks)
                    if d < t:
                        u = front[(0, t-1, t//2)[mode]]
                        x = ((4*u+mode) << (2*(t-d-1))) if mode < 2 else rng.randrange(t << (2*t))
                        target = x >> (2*t)
                        mem.load_oracle('input', x & low(2*t), 2*t)
                        root, dep, bad = -1, 0, 0
                        for i in range(0, size, h):
                            before = mem.count
                            n = min(h, size-i)
                            a = mem.field('record', 5*i, 5*n)
                            win = mem.window(2*(t-dep-h-1), 4*h+2)
                            off, b = clip(target-root, h), min(bad, h+1)
                            fields(17*h, (a,5*h), (n,h), (win,6*h), (off+h+1,3*h), (b,2*h))
                            z, dr, dd, db = hit_table(h, n, a, off, b, win)
                            fields(80*h, (z,5*h), (dr,h), (dd+h,2*h), (db+h,2*h))
                            mem.field('record', 5*i, 5*n, z)
                            root, dep, bad = root+dr, dep+dd, bad+db
                            charge(mem, before, 8)
                        v = x >> (2*(t-d))
                        if v in front:
                            marked[v] = marked.get(v, 0) | 1 << ((x >> (2*(t-d-1))) & 3)
                        expected = oracle(t, d, front, marked)
                        assert expected[1] == size and (root, dep, bad) == (t-1, 0, 0)
                        mem.check_oracle('record', 5*size, expected[0])
                        checks['mark scans'] += 1

                    clear = [4*u+j for u in front for j in range(4)
                             if not ((marked.get(u, 0) >> j) & 1)]
                    if d < t:
                        for start, name in [(0,'first'), (t,'second')]:
                            p = ranks = length = 0
                            for i in range(0, size, h):
                                before = mem.count
                                n = min(h, size-i)
                                a = mem.field('record', 5*i, 5*n)
                                l, r = clip(start-ranks, 4*h), clip(start+t-ranks, 4*h)
                                c = min(p, h+1)
                                fields(17*h, (a,5*h), (n,h), (c,2*h),
                                       (l+4*h+1,4*h), (r+4*h+1,4*h))
                                rm, z, add, dc, reset, dn = prune_table(n, a, c, l, r)
                                fields(80*h, (rm,h), (z,60*h), (add,4*h), (dc,3*h),
                                       (int(reset),1), (dn+h,2*h))
                                assert rm <= length and length-rm+add <= 10*t
                                mem.field(name, 5*(length-rm), 5*add, z)
                                length += add-rm
                                p = dn if reset else p+dn
                                ranks += dc
                                checks['clipped resets'] += c > h and reset
                                charge(mem, before, 6)
                            exp, num = oracle(t, d+1, clear[start:start+t], {})
                            assert length == num and p == 0
                            mem.check_oracle(name, 5*length, exp)
                            checks['candidate scans'] += 1

                    # Grow the path towards the lower addresses. The patch
                    # contains the oldest digit first, in significance order.
                    i, depth, root, used_masks, emitted = 0, 0, -1, 0, 0
                    visible = [u for u in front if d == t or marked.get(u, 0) != 15]
                    while i < size:
                        before = mem.count
                        n = min(h, size-i)
                        a = mem.field('record', 5*i, 5*n)
                        rm, b, add, dr, used, mask = answer_table(n, a, d == t)
                        fields(17*h, (a,5*h), (n,h), (int(d==t),1))
                        fields(80*h, (rm,h), (b,2*h), (add,h), (dr,h), (used,h),
                               (16 if mask is None else mask,5))
                        assert rm <= depth and (used == n or mask is not None)
                        depth += add-rm
                        mem.field('path', 2*(t-depth), 2*add, b)
                        root += dr
                        i += used
                        charge(mem, before, 6)
                        if mask is not None:
                            assert depth == d
                            u = visible[used_masks]
                            assert root == u >> (2*d) and mask == marked.get(u, 0)
                            for j in range(0, 2*d, w):
                                nbits = min(w, 2*d-j)
                                assert mem.field('path', 2*(t-d)+j, nbits) == (u >> j) & low(nbits)
                            used_masks += 1
                            emitted += 1 if d == t else 4-bin(mask).count('1')
                            checks['multiword readouts'] += 2*d > w
                    assert used_masks == len(visible) and emitted == (t if d == t else len(clear)) and depth == 0
                    checks['read scans'] += 1
    assert checks['clipped resets'] and checks['multiword readouts']
    record('Fixed-word slices, seed 33013. Scratch starts at all ones. Stress widths '
           'h=1,2,3,7 and w=83h+1. Array access counts per lookup exclude table construction, '
           'key arithmetic, setup, result export and oracle checks.')
    record(str(dict(sorted(checks.items()))))
