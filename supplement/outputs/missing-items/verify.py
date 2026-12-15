"""Reproduce PUB33 in the fact workspace with Python 3.9+.

python -B -X utf8 outputs/missing-items/verify.py
Use --tests-only for the Python checks alone. A full pass rebuilds
output/pdf/missing-items.pdf and replaces verification.txt on success.
Python checks coordinates and invariants, not the RAM cost of Python.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path
from random import Random
import argparse
import sys
import packed, wide

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
counts = Counter()
log = []


def record(line):
    print(line, flush=True)
    log.append(line)


class Layout:
    """Ordered forest before a phase. One byte per bitmap position for testing."""
    def __init__(self, b, depth, bits):
        self.b, self.d, self.bits = b, depth, bits
        self.h = max(1, ((b + 1).bit_length() - 1) // 2)
        self.table = [bin(i).count("1") for i in range(1 << self.h)]
        self.start, self.chunks = [], []
        n = 0
        for u in range(0, len(bits), self.h):
            value = sum(x << j for j, x in enumerate(bits[u:u+self.h]))
            self.chunks.append(value)
            self.start.append(n)
            n += self.table[value]
        self.n = n
        assert n <= 2*b + depth and len(bits) == b + 4*(n-b)
        assert len(bits) + 4*b <= 9*b + 4*depth

    def rank(self, u):
        j, i = divmod(u, self.h)
        return self.start[j] + self.table[self.chunks[j] & ((1 << i)-1)]

    def locate(self, child):
        """Global child address at depth d+1 to local slot, or -1."""
        u = child >> (2*self.d + 2)
        if u >= self.b:
            return -1
        for shift in range(2*self.d, -1, -2):
            if not self.bits[u]:
                return -1
            start = 4*self.rank(u)
            digit = (child >> shift) & 3
            if not shift:
                return start - 4*(self.n-self.b) + digit
            u = self.b + start + digit
        raise AssertionError

    def inverse(self, slot):
        """Breadth-first reference scan. Also handles a terminal frontier."""
        want, address = divmod(slot, 4)
        want += self.n - self.b
        rank, shift = self.n, 2
        for u in range(len(self.bits)-1, -1, -1):
            rank -= self.bits[u]
            if rank != want or not self.bits[u]:
                continue
            if u < self.b:
                return (u << shift) | address
            want, digit = divmod(u-self.b, 4)
            address |= digit << shift
            shift += 2
        raise AssertionError

    def successor(self, child):
        """Last turn to the right, followed by a leftmost descent."""
        if child % 4 != 3:
            return child + 1
        u = root = child >> (2*self.d + 2)
        turn = None
        for j in range(self.d):
            start = self.b + 4*self.rank(u)
            u = start + ((child >> (2*(self.d-j))) & 3)
            assert self.bits[u]
            v = self.bits.find(b"\x01", u+1, start+4)
            if v >= 0:
                turn = v, (child >> (2*(self.d-j+1)))*4 + v-start, j+1
        if turn is None:
            u = self.bits.index(1, root+1, self.b)
            x, j = u, 0
        else:
            u, x, j = turn
        for _ in range(j, self.d):
            start = self.b + 4*self.rank(u)
            u = self.bits.index(1, start, start+4)
            x = x*4 + u-start
        return 4*x

    def retain(self, slots):
        """Reverse propagation and forward compaction on a single bitmap."""
        tail = bytearray(4*self.b)
        for i in slots:
            tail[i] = 1
        keep = bytearray(len(self.bits)) + tail
        rank = self.n
        for u in range(len(self.bits)-1, -1, -1):
            if self.bits[u]:
                rank -= 1
                pos = self.b + 4*rank
                keep[u] = any(keep[pos:pos+4])
        out = keep[:self.b]
        for u, occupied in enumerate(self.bits):
            if occupied and keep[u]:
                pos = self.b + 4*rank
                out.extend(keep[pos:pos+4])
            rank += occupied
        return bytes(out)


def children(frontier):
    return [4*x+i for x in frontier for i in range(4)]


def explicit(frontier, d):
    return sum(len({x >> (2*i) for x in frontier}) for i in range(d+1))


def prune(old, hit, cells):
    clean = [i for i, bit in enumerate(hit) if not bit]
    candidate = []
    for start in (0, old.b):
        slots = clean[start:start+old.b]
        bits = old.retain(slots)
        chosen = tuple(cells[i] for i in slots)
        assert sum(bits) == explicit(chosen, old.d+1)
        candidate.append((sum(bits), bits, chosen))
    size, data, next_nodes = min(candidate, key=lambda x: x[0])
    assert 2*size <= 2*old.b + old.n + old.d + 1
    counts["strict right wins"] += candidate[0][0] > candidate[1][0]
    return data, next_nodes


def all_masks():
    for b, t in [(1, 6), (2, 5), (3, 3), (4, 2)]:
        layer = {bytes([1]*b): tuple(range(b))}
        for d in range(t):
            nxt = {}
            for data, front in layer.items():
                a = Layout(b, d, data)
                cells = children(front)
                assert cells == [a.inverse(i) for i in range(4*b)]
                assert cells[1:] == [a.successor(x) for x in cells[:-1]]
                index = {v:i for i, v in enumerate(cells)}
                for x in range(b*4**(d+1)+1):
                    assert a.locate(x) == index.get(x, -1)
                    counts["address lookups"] += 1
                for j in range(b+1):
                    for slots in combinations(range(4*b), j):
                        hit = bytearray(4*b)
                        for i in slots:
                            hit[i] = 1
                        new, selected = prune(a, hit, cells)
                        marks = {}
                        for i in slots:
                            u = cells[i]//4
                            marks[u] = marks.get(u, 0) | (1 << (i%4))
                        packed.check_phase(b, d, front, marks,
                                           1+counts["phase transitions"]%9, selected)
                        assert nxt.setdefault(new, selected) == selected
                        counts["phase transitions"] += 1
                counts["layouts expanded"] += 1
            for bits, front in nxt.items():
                a = Layout(b, d+1, bits)
                assert [a.inverse(4*i) // 4 for i in range(b)] == list(front)
            layer = nxt
    assert counts["strict right wins"] > 0
    record("All masks of weight <= b at each reachable phase, including underfull hit sets")
    record("Shapes (b,t) = (1,6) (2,5) (3,3) (4,2). " + str(dict(counts)))


class Run:
    """Marked slots and an independent frontier oracle, including final readout."""
    def __init__(self, r, m, k):
        self.t = min(isqrt(r), ((m//(r+k)).bit_length()-1)//2) if k > 1 else min(
            isqrt(r), ((m//r).bit_length()-1)//2)
        self.m, self.k, self.i = m, k, 0
        if self.t == 0:
            self.width, self.taken = (m-k)//r, set()
            return
        b = self.b = (r+self.t-1)//self.t
        self.width = (k+b-1)//b
        assert self.width*b*4**self.t <= m
        self.reset(Layout(b, 0, bytes([1]*b)), tuple(range(b)))

    def reset(self, layout, oracle):
        self.a = layout
        self.cells = children(oracle)
        self.hit = bytearray(4*self.b)
        self.slot, self.left = 0, layout.inverse(0)
        self.shift = 2*(self.t-layout.d-1)

    def answer(self):
        if not self.t:
            values = (x for x in range(self.m) if x//self.width not in self.taken)
        else:
            done = self.a.d == self.t
            if done:
                leaves = [self.a.inverse(i*4)//4 for i in range(self.b)]
                assert [4*x for x in leaves] == self.cells[::4]
            else:
                assert self.slot == self.hit.index(0)
                assert self.left == self.cells[self.slot] == self.a.inverse(self.slot)
                leaves = (self.a.inverse(i) << self.shift for i in range(len(self.hit))
                          if not self.hit[i])
            values = (x*self.width+j for x in leaves for j in range(self.width))
        return [next(values) for _ in range(self.k)]

    def feed(self, x):
        cell = x//self.width
        if not self.t:
            self.taken.add(cell)
            return
        addr = cell >> self.shift
        slot = self.a.locate(addr)
        assert slot == (self.cells.index(addr) if addr in self.cells else -1)
        if slot >= 0:
            self.hit[slot] = 1
        self.i += 1
        if self.i % self.b == 0:
            data, oracle = prune(self.a, self.hit, self.cells)
            self.reset(Layout(self.b, self.a.d+1, data), oracle)
        elif self.hit[self.slot]:
            j = self.hit.index(0)
            if (j-self.slot)*(self.a.d+1) >= self.b:
                self.left = self.a.inverse(j)
                counts["reverse jumps"] += 1
            else:
                for _ in range(j-self.slot):
                    self.left = self.a.successor(self.left)
                    counts["successors"] += 1
            self.slot = j


def streams():
    rng = Random(33)
    jobs = [(r, m, k) for r in [1, 2, 3, 4, 8, 13, 25, 64, 81, 121]
            for k in [1, 2, 13, 39] for m in
            [r+k, 4*(r+k)-1, 4*(r+k), 16*(r+k), (r+k)*4**isqrt(r), 2**521]]
    for r, m, k in jobs:
        for mode in range(5):
            a, seen = Run(r, m, k), set()
            for j in range(r+1):
                out = a.answer()
                assert len(set(out)) == k and not seen.intersection(out)
                assert min(out) >= 0 and max(out) < m
                counts["prefix answers"] += 1
                if j == r:
                    break
                if mode == 0:
                    x = rng.choice(out)
                elif mode == 1:
                    x = rng.randrange(m)
                elif mode == 2:
                    x = m-1
                elif mode == 3 and a.t and a.i % a.b < a.b-2:
                    x = (a.cells[1+(a.i % a.b)] << a.shift)*a.width
                else:
                    x = out[0]
                seen.add(x)
                a.feed(x)
    assert counts["reverse jumps"] and counts["successors"]
    record(f"Seed 33, {len(jobs)} parameter triples, five streams each (echo, random, "
           "largest repeated, premarked successors, first answer). "
           + str({k:counts[k] for k in ("prefix answers", "reverse jumps", "successors")}))
    cases = [(3, 5, 2, 0), (6, 8, 4, 5), (9, 9, 9, 100), (1081, 4, 7, 65)]
    for p, r, k, h in cases:
        m = (r+k) << h
        g = 1 if h*h <= 1024*r else min(p, (h*h+r-1)//r)
        a = [Run(g*r, m, k) for _ in range((p+g-1)//g)]
        history = [set() for _ in range(p)]
        order = list(range(p))*r
        rng.shuffle(order)
        for i in order:
            machine = a[i//g]
            x = rng.choice(machine.answer()) if rng.randrange(2) else rng.randrange(m)
            machine.feed(x)
            history[i].add(x)
            counts["tagged arrivals"] += 1
        for i, seen in enumerate(history):
            out = a[i//g].answer()
            assert len(set(out)) == k and min(out) >= 0 and max(out) < m
            assert seen.isdisjoint(out)
        record(f"Interleaving p={p} r={r} k={k} H={h} group cap={g}, machines={len(a)}")
    record(f"Tagged arrivals {counts['tagged arrivals']}. Answers compared to each tag's own history.")


def relations():
    """Check both block arguments on all nested two-tag output relations.

    This tests correlated outputs, without assuming that every such relation
    is reachable. Probabilities are evaluated with integer arithmetic.
    """
    total = 0
    for k in (1, 2):
        pairs = list(product(list(combinations(range(3), k)), repeat=2))
        stats = {}
        for mask in range(1, 1 << len(pairs)):
            rows = [v for i, v in enumerate(pairs) if mask & (1 << i)]
            u = [set(x for row in rows for x in row[j]) for j in range(2)]
            stats[mask] = rows, u
            sub = mask
            while sub:
                small, v = stats[sub]
                for j in range(2):
                    # A uniform tuple followed by its tag's least element.
                    avoid = sum(row[j][0] not in v[j] for row in rows)
                    assert avoid <= len(rows)-len(small)
                    assert v[j] <= u[j]
                # Independent draws from the two marginal unions. One round
                # suffices, as the bound is raised to the number of rounds.
                den = len(u[0])*len(u[1])
                num = len(v[0])*len(v[1])
                miss = len(u[0]-v[0])*len(u[1]-v[1])
                # sqrt(num)+sqrt(miss) <= sqrt(den).
                assert den-num-miss >= 0 and (den-num-miss)**2 >= 4*num*miss
                total += 1
                sub = (sub-1) & mask
    record(f"Theorem 9, two tags, m=3, k=1/2. Both avoidance bounds on all {total} "
           "nonempty nested relation pairs. No reachability assumption.")


def frequency_profiles():
    """Exact checks of the frequency proof, independent of the Lean build."""
    from itertools import combinations_with_replacement
    from math import prod
    # All sorted positive parts and all caps through 20. Zero entries
    # contribute one. Check the sharp integer minimum, including remainders.
    def parts(n, top):
        if n == 0:
            yield ()
        for a in range(1, min(n, top)+1):
            for tail in parts(n-a, a):
                yield (a,)+tail

    checks = 0
    for d in range(1, 21):
        values = [(c[0], prod(x+1 for x in c)) for c in parts(d, d)]
        for s in range(1, 21):
            feasible = [v for largest, v in values if largest <= s]
            assert min(feasible) == (1+s)**(d//s)*(1+d%s)
            checks += len(feasible)
    # Move p copies to a padding symbol, for every type of overlap
    # among the witness, test and pad. Use the tightest horizon.
    def vectors(n):
        for a in combinations_with_replacement(range(3), n):
            yield tuple(a.count(i) for i in range(3))

    moves = 0
    for d in range(2, 8):
        for c in vectors(d):
            for i in range(3):
                for h in range(1, c[i]):
                    for p in range(1, c[i]-h+1):
                        for j in range(d):
                            for w in vectors(j):
                                for z in range(3):
                                    u = [a+b for a, b in zip(c, w)]
                                    u[z] += 3*d-1-d-j
                                    v = u.copy()
                                    v[i] -= p
                                    v[z] += p
                                    assert all(min(a,h)==min(b,h) and a%p==b%p
                                               for a, b in zip(u,v))
                                    moves += 1
    # Eight letters. Ignore 0 and 1 individually, prioritizing 2 if
    # together they occur at least twice. There are always spare outputs.
    # Padding uses 7. Encode the complete residual function at the cut.
    def answer(w):
        assert len(w) == 5
        pref = (2,3,4,5,6,7) if w.count(0)+w.count(1) >= 2 else (3,4,2,5,6,7)
        return next(i for i in pref if i not in w)

    def signature(v, length):
        return tuple(answer(v+w+(7,)*(5-len(v)-len(w)))
                     for w in combinations_with_replacement(range(8), length))
    short = [(), *((i,) for i in range(8))]
    # The empty test is the test containing only the padding letter.
    goal = signature((0,1),1)
    assert all(signature(a,1) != goal for a in short)
    assert signature((0,),3) == signature((1,),3)
    witnesses = [v for v in combinations_with_replacement(range(8),2)
                 if signature(v,1) == goal]
    best = max(witnesses, key=lambda v: sum(x*x for x in Counter(v).values()))
    assert best[0] == best[1] and len({signature(best[:j],3) for j in range(3)}) == 3
    record(f"Theorem 8. {checks} partition and cap pairs, {moves} padding transfers. "
           "A shortest witness with a collision, resolved by maximizing squared counts.")


def rounding():
    for r in range(1, 64):
        for w in [2*r*r, 4*r*r-1, 4*r*r, 8*r*r+1, 2**50+r]:
            for m in [w+1, 2*w+3, 5*w+1, 2**100]:
                s = w//(2*r*r)
                v, u = (m+s-1)//s, w//s
                assert 2*r*r <= u <= 4*r*r and u <= v
                assert comb(v,r)*comb(w,r) <= 8*comb(u,r)*comb(m,r)
                counts["covering ratios"] += 1
    record(f"Integer checks at grouping boundaries, density inflation <= 8 on {counts['covering ratios']} cases.")


def generated_labels():
    """Reach every seed set and every productive oracle call, with arbitrary suffixes."""
    from functools import lru_cache

    def balanced(s, n):
        a, b = divmod(n,s)
        return (a+1)**(s-b)*(a+2)**b

    def maximum(p, q, L):
        return max((L+1)**k * balanced(p+1,min((p+1)*L,p+q-k*L))-1
                   for k in range(1+q//L))

    stats = Counter()
    cases = [(3,1,L,q) for L in (2,3,4) for q in range(1,L)]
    cases += [(5,1,L,q) for L in (2,3,4) for q in range(L,2*L)]
    cases += [(5,2,L,q) for L in (2,3,4) for q in range(1,L)]
    cases += [(7,1,2,5),(7,1,3,7),(7,2,2,3),(7,3,3,2)]
    for r,p,L,q in cases:
        m, d = (r+1)*L, p+q//L+1
        assert 2*d<=r+1 and m<256

        def supports(names, limit):
            return (frozenset(c) for i in range(1,min(len(names),limit)+1)
                    for c in combinations(names,i))

        @lru_cache(None)
        def choose(s):
            for i in range(r+1):
                terminal = (i+1)*L-1
                if terminal not in s:
                    where = max((x for x in s if i*L<=x<=terminal),default=i*L-1)
                    assert where+1 not in s
                    return where+1
            raise AssertionError("more than r symbols")

        suffixes = list(supports(range(m),r-d))

        @lru_cache(None)
        def residual(s):
            stats["terminal evaluations"] += len(suffixes)
            return bytes(choose(s|u) for u in suffixes)

        # Fewer seeds can be padded by extra labels from the start. Given
        # the whole transcript, a repeated output adds no future options.
        reached = {frozenset(c) for c in combinations(range(m),p)}
        current = reached
        for _ in range(q):
            following = set()
            for s in current:
                for query in supports(s,r):
                    y = choose(query)
                    stats["query supports"] += 1
                    if y not in s:
                        following.add(s | {y})
            reached = reached | following
            current = following
        observed = 0
        for s in reached:
            value = len({residual(a) for a in supports(s,d)})
            observed = max(observed,value)
        assert observed == maximum(p,q,L), (r,p,L,q,observed,maximum(p,q,L))
        stats["reachable alphabets"] += len(reached)
        stats["parameter choices"] += 1
        stats["distinct prefix supports"] += residual.cache_info().currsize
        residual.cache_clear()
        choose.cache_clear()
    record("Generated labels. Exact maximum vs. all oracle calls, prefix supports and "
           "unrestricted suffixes at the stated cut on small instances. "+str(dict(stats)))
    # Build every allocation, including the zero remainder, by legal calls.
    # Check the maximizing score separately. Sample assignments of
    # maxima and test the proposed common suffix on actual length-r words.
    rng = Random(33015)
    example = Counter()
    for b in (2,3,5,16,31,100):
        for p in (1,2,3,8):
            for q in sorted({1, b-1, b, 2*b, 3*b+1, 5*b-1, p*b, p*b+1}):
                H = p+1+q//b
                r = 2*H-1
                def score(j):
                    return (b+1)**j * balanced(p+1, min((p+1)*b,p+q-j*b))
                j = max(range(1+q//b),key=score)
                example["fewer than floor(q/b)"] += j<q//b
                assert score(j)-1 == maximum(p,q,b)
                example["parameter cases"] += 1
                example["strict last loss"] += score(q//b) < score(j)
                for j in range(1+q//b):
                    last = p+j
                    known = {(i,b) for i in range(p)}
                    def output(word):
                        assert len(word)==r
                        peaks = [0]*(r+1)
                        for i,v in word:
                            assert 0<=i<=r and 1<=v<=b
                            peaks[i] = max(peaks[i],v)
                        i = next(i for i in range(r+1) if peaks[i]<b)
                        return (i, peaks[i]+1)
                    def pad(xs,n):
                        assert 1<=len(xs)<=n
                        return xs+[xs[0]]*(n-len(xs))
                    def grow(i,count):
                        for v in range(1,count+1):
                            query = [(x,b) for x in range(i)]
                            if v>1:
                                query.append((i,v-1))
                            if not query:
                                query = [(last,1)]
                            assert set(query)<=known
                            y = output(pad(query,r))
                            assert y==(i,v) and y not in known
                            known.add(y)
                            example["calls"] += 1
                    for i in range(p,last):
                        grow(i,b)
                    v,e = divmod(min((p+1)*b,p+q-j*b),p+1)
                    example["no extra block"] += v==0
                    assert (v==0)==(q==j*b)
                    grow(last,v)
                    for i in range(p):
                        grow(i,v+int(i<e)-1)
                    assert len(known)<=p+q
                    options = [[0]+sorted(v for a,v in known if a==i) for i in range(last+1)]
                    prod = 1
                    for opt in options:
                        prod *= len(opt)
                    assert prod == score(j)
                    assert len(known)-p == j*b+min((p+1)*b,p+q-j*b)-p <= q
                    for test in range(32):
                        def select():
                            while True:
                                maxima = [rng.choice(a) for a in options]
                                if any(maxima):
                                    return maxima
                        left,right = select(),select()
                        while left==right:
                            right = select()
                        d = rng.choice([i for i in range(last+1) if left[i]!=right[i]])
                        tail = pad([(i,b) for i in range(d)] or [(1,1)],r-H)
                        def finish(maxima):
                            word = [(i,x) for i,x in enumerate(maxima) if x]
                            assert set(word)<=known
                            return output(pad(word,H)+tail)
                        assert finish(left)!=finish(right)
                        example["suffix distinctions"] += 1
                    example["constructions"] += 1
    record("Generated labels. Seed 33015, constructive transcripts and tests. "+str(dict(example)))


def compare_lean(work, record):
    """Run the compiled, bit-coded update on the same prefixes as packed.Grouped."""
    from check import L, env
    from paper_checks import run
    rng = Random(33014)
    program = """import MissingScans
open MissingItems.Scans.Forest.Stream

def checkBank (t h g c l a k : Nat) (xs : List Nat) : IO Unit := do
  let mut v := Codec.save t c l (List.replicate g (some (start t)))
  let mut first := true
  for x in 0 :: xs do
    if first then first := false
    else v := Codec.step t h c l g v (x/a)
    let bank := Codec.load t c l v g
    let groups := (collect t h ((k-1)/a + 1) bank).1
    let out := (expand a groups).take k
    IO.println ("prefix " ++ toString v ++ " " ++ String.intercalate " " (out.map toString))

def main : IO Unit := do
  let words ← IO.FS.readFile "Words.txt"
  for line in words.splitOn "\\n" do
    if !line.isEmpty then
      match (line.splitOn " ").map String.toNat! with
      | t::h::g::c::l::a::k::xs => checkBank t h g c l a k xs
      | _ => throw (IO.userError "missing test parameters")"""
    samples = []
    expected = []
    stats = Counter()
    for t in (1,2,3,5,7,9):
        r = 2*t*t+1
        n = (r+t*t-1)//(t*t)
        for h in (1,3,7,23):
            for mode,k in enumerate((1, 2*t+1, 3*n*t-1, 5*n*t+1)):
                m = 2*(r+k+1)*4**t
                obj = packed.Grouped(r,m,k,h)
                assert obj.t==t and obj.g==2*n
                span = t*4**t*obj.a
                def symbol(i):
                    if mode==0:
                        return 0
                    if mode==1:
                        return rng.randrange(span) if i <= t*t else rng.randrange(m)
                    if mode==2:
                        return (0, span-1, span, m-1, obj.limit*obj.a, i%span)[i%6]
                    return rng.randrange(span) + (i//(t*t+1))*span

                word = [symbol(i) for i in range(r)]
                assert all(0 <= x < m for x in word)
                samples.append(" ".join(map(str,(t,h,obj.g,obj.ck,obj.lenbits,obj.a,k,*word))))
                stats["streams"] += 1
                seen = set()
                for x in [None]+word:
                    if x is not None:
                        obj.feed(x)
                        seen.add(x)
                    # The logical code interleaves flags. Python keeps a separate
                    # directory and can leave unused bits in retired records.
                    v = 0
                    for i in range(obj.g):
                        if obj.flags.live(i):
                            raw = (obj.arena >> (i*obj.stride)) & packed.low(obj.stride)
                            v |= (1+2*raw) << (i*(obj.stride+1))
                            stats["live fields"] += 1
                            stats["at capacity"] += obj.get(i)[0]==t*t
                        else:
                            stats["retired fields"] += 1
                    out = obj.query(stats)
                    assert len(out)==len(set(out))==k and not seen.intersection(out)
                    assert all(0<=a<m for a in out)
                    expected.append((v,*out))
                    stats["answers"] += len(out)
    (work/"Words.txt").write_bytes("\n".join(samples).encode("ascii"))
    probe = work/"Compare.lean"
    probe.write_text(program+"\n",encoding="utf8")
    result = run([L,"--run",probe],work,env(work))
    assert "PANIC" not in result
    rows = [tuple(map(int,s.split()[1:])) for s in result.splitlines() if s.startswith("prefix ")]
    assert len(rows)==len(expected), (len(rows),len(expected),result[:256])
    for i,(got,want) in enumerate(zip(rows,expected)):
        assert got==want, (i,got,want)
    assert len(rows)==5600 and stats["answers"]==264880
    assert stats["at capacity"] and stats["retired fields"] and stats["partial last group"]
    record("Compiled Lean vs packed.Grouped, seed 33014. Complete logical bank and ordered "
           f"answers agree at {len(rows)} prefixes. {dict(stats)}")
    compare_pages(work,record)


def compare_pages(work, record):
    """Compare the actual three packed arrays and both lookups, including misses."""
    from check import L, env
    from paper_checks import run
    program = """import MissingWide
open MissingItems.Wide.Page

def showPage (p e : Nat) (a : Nat × List Nat) :=
  [a.1, a.2.length+1, pack p e a.1 a.2]

def asNat : Option Nat → Nat
  | none => 0
  | some x => x+1

def main : IO Unit := do
  let data ← IO.FS.readFile "Cases.txt"
  for l in data.splitOn "\\n" do
    if !l.isEmpty then
      match (l.splitOn " ").map String.toNat! with
      | [d,q,z] =>
        IO.println ("lane " ++ toString (MissingItems.Wide.Packed.firstLane d q z))
      | p::e::n::x::tail =>
        let R := pages p e x (tail.take (n-1))
        let A := indexData p e x (tail.take (n-1))
        let L := (R.map (showPage p e)).join
        let S := (List.range (n+1)).map fun j => asNat (A.select p e j)
        let F := (tail.drop (n-1)).map fun y => asNat (A.probe p e y)
        let h := [A.n,A.heads,A.starts,A.bodies,A.high.length] ++ A.high
        IO.println ("table " ++ String.intercalate " " ((h ++ L ++ S ++ F).map toString))
      | _ => throw (IO.userError "empty input")"""
    rng = Random(33018)
    stats = Counter()
    data, expected = [], []
    def check(keys, e):
        s = len(keys)
        p = s.bit_length()-1
        assert 0 < e <= p and wide.weight(keys,p) <= 5*s
        assert keys == sorted(set(keys)) and 0 <= keys[0] < keys[-1] < s*8**(s//8)
        obj = wide.Index(s,e)
        for y in keys:
            obj.append(y)
        fields = [obj.n,obj.heads,obj.starts,obj.bodies,len(obj.high),*obj.high]
        assert obj.n*(2*obj.f+16*e) <= 12480*s
        assert obj.n <= s and len(obj.high)<10
        for j in range(obj.n):
            head = wide.extract(obj.heads,j,obj.f)
            head = (obj.high[head >> (3*p)] << (3*p)) | (head & wide.mask(3*p))
            start = wide.extract(obj.starts,j,obj.f)
            stop = wide.extract(obj.starts,j+1,obj.f) if j+1<obj.n else s
            assert head == keys[start] and 0 < stop-start <= 4*e+1
            code = wide.extract(obj.bodies,j,16*e)
            fields.extend([head,stop-start,code])
            stats["empty bodies"] += code==0
            stats["full bodies"] += code.bit_length()==16*e
            stats["pages"] += 1
        queries = sorted({w for x in keys for w in
            (x, x-1, x+1, x ^ (1 << (3*p)), x ^ (1 << (3*e))) if w >= 0} |
            {0,keys[-1]+1})
        ranks = {x:i for i,x in enumerate(keys)}
        selected = [obj.at(j) for j in range(s)]
        assert selected == keys
        fields.extend(1+x for x in selected)
        fields.append(0)  # The Lean specification rejects ordinal s.
        for y in queries:
            i = obj.rank(y)
            assert i == ranks.get(y)
            fields.append(0 if i is None else i+1)
            stats["misses" if i is None else "found"] += 1
        data.append(" ".join(map(str,(p,e,s,*keys,*queries))))
        expected.append(fields)
        stats["lists"] += 1
        stats["canonical width"] += e == max(1,p//128)
        stats["several high parts"] += len(obj.high)>1
        stats["over 64 bits"] += keys[-1].bit_length()>64

    for s in (8,16,24,32,56,64,96,120,128,192,248):
        p = s.bit_length()-1
        for e in sorted({1,2,p//2,p}):
            check(list(range(s)),e)
            for count in (1,2,3):
                unit = 1 << (3*p)
                tops = s*8**(s//8)//unit
                if tops<count:
                    continue
                for _ in range(4):
                    keys = []
                    for j,h in enumerate(sorted(rng.sample(range(min(10000,tops)),count))):
                        h = h*(tops//min(10000,tops))
                        a = h*unit + (rng.randrange(unit//(2*s)) * 2*s)
                        keys.extend(a+b for b in rng.sample(range(2*s),len(range(j,s,count))))
                    keys.sort()
                    if wide.weight(keys,p)<=5*s:
                        check(keys,e)
    lanes = []
    for f in (2,3,4,5,12,20,36,68,256):
        for q in sorted({1, min(7,(1<<(f-1))-1), min(31,(1<<(f-1))-1)}):
            for bit in sorted({0,1,f-1,q*f-1,*[rng.randrange(q*f) for _ in range(24)]}):
                z = (1<<bit) | (rng.getrandbits(q*f-bit-1)<<(bit+1))
                data.append(f"{f-1} {q} {z}")
                assert wide.first(z,f,q,1)==bit
                lanes.append(bit//f)
    (work/"Cases.txt").write_bytes("\n".join(data).encode("ascii"))
    probe = work/"Pages.lean"
    probe.write_text(program+"\n",encoding="utf8")
    result = run([L,"--run",probe],work,env(work))
    assert "PANIC" not in result
    rows = [[int(n) for n in l.split()[1:]] for l in result.splitlines() if l.startswith("table ")]
    assert len(rows)==len(expected)
    assert [int(s[5:]) for s in result.splitlines() if s.startswith("lane ")]==lanes
    stats["bitmap lanes"] = len(lanes)
    for i,(got,want) in enumerate(zip(rows,expected)):
        assert got==want, (i,got[:18],want[:18])
    assert all(stats[k] for k in ("empty bodies","full bodies","misses","found",
                                   "several high parts","over 64 bits"))
    record("Compiled Lean vs wide.Index, seed 33018. High table, three arrays, pages, lanes, "
           "selected keys, exact ranks and misses agree. "+str(dict(sorted(stats.items()))))


def check_pages(pages):
    assert "Introduction" in pages[1]
    assert "Theorem 2" in pages[2] and "Requirement" in pages[2]
    assert "Theorem 8" in pages[6] and "profile_bound" in "".join(pages)
    assert "Theorem 9" in "".join(pages[1:11]) and "Proposition 10" in "".join(pages[1:11])
    assert "Proposition 11" in pages[11] and "pocket dictionary" in pages[12]
    assert "Corollary 12" in pages[13] and "Theorem 13" in pages[14]
    assert "A weighted bound" in pages[14] and "front coding" in pages[15]
    assert "Keeping queries live" in pages[15] and "128" in "".join(pages[14:17])
    formal = "".join(pages[16:18])
    assert "Localizing the work" in "".join(pages) and "MissingItems.Regions" in formal
    assert all(n in formal for n in ("regionalLists", "mark_window", "prune_window", "prune_patch",
                                    "read_patch", "mark_record", "prune_record", "compact", "temporary",
                                    "read_record", "Fields.roundtrip"))
    assert all(x in formal for x in ("Forest.Stream", "Codec.packed", "Codec.encoded_single",
                                    "Ready.cost", "5,600", "47gt", "Four.total", "Ready.switch",
                                    "edit_bound", "Ready.supply", "Page.packed_index", "Packed.first_correct", "12480s"))
    assert "Interleaved streams on the RAM" in pages[16] and "merge trees" in pages[17]
    assert "Proposition 14" in pages[18] and "Generated" in pages[18]
    credit = " ".join(" ".join(pages).split())
    assert ("The author supplied the main mathematical ideas. AI assisted with algorithm "
            "and proof development, writing, literature review, figures, code and Lean "
            "formalization.") in credit.replace("- ", "")
    assert "17h" in pages[11] and "80h" in pages[11]


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tests-only", action="store_true")
    options = parser.parse_args()
    record("PUB33 verification. Reproduce with python -B -X utf8 outputs/missing-items/verify.py")
    record("Python " + sys.version.split()[0] + ". Finite tests check semantics, not actual Python space or time.")
    all_masks()
    packed.exercise(record)
    packed.word_slices(record)
    packed.lists(record)
    packed.short_words(record)
    streams()
    relations()
    rounding()
    frequency_profiles()
    generated_labels()
    wide.check(record)
    wide.tagged(record)
    import storage
    storage.check(record)
    if not options.tests_only:
        sys.path.insert(0, str(ROOT/"knowledge/tools"))
        from paper_checks import rebuild
        names = ["MissingItems."+s for s in ["optimalUpper", "lowerPacking", "lower", "competitive"]]
        names += ["MissingItems.Regions.packing", "MissingItems.Regions.regional",
                  "MissingItems.Regions.regionalLists", "MissingItems.Buckets.bucketLists",
                  "ReplayedGates.canonicalStates"]
        freq = ["MissingItems.Frequency."+x for x in ("terminal_box","profile_bound")]
        freq += ["MissingItems.Frequency.Generated."+x for x in (
            "fresh", "Run.budget", "Run.chain", "Run.cost", "residuals", "choices_card",
            "total", "distinguish", "full")]
        scans = ["MissingItems.Scans."+x for x in (
            "mark_window", "patch_apply", "prune_window", "prune_pending", "prune_patch", "read_patch")]
        scans += ["MissingItems.Scans.Forest."+x for x in (
            "mark_record", "paint_chunks", "prune_record", "jumped", "temporary", "shared",
            "compact", "lookup_resume", "read_record")]
        scans += ["MissingItems.Scans.Fields."+x for x in ("read_bits", "write_bits", "roundtrip")]
        scans += ["MissingItems.Scans.Forest.Stream."+x for x in (
            "one_loss", "Good.mark", "Good.prune", "Ready.advance", "Ready.cost", "stream",
            "Bank.advance", "Bank.payment", "Bank.collect_ok", "single", "lists",
            "Codec.tag_round", "Codec.local_code", "Codec.replace_one", "Codec.packed",
            "Codec.encoded_single")]
        weighted = ["MissingItems.Wide."+x for x in (
            "before.overlap", "initial", "high_count", "split", "Four.total", "Four.best",
            "start", "Ready.supply", "Ready.refine", "Ready.switch", "evaluate", "edit_bound")]
        weighted += ["MissingItems.Wide.Page."+x for x in (
            "put_eq", "zero_tail", "scan_put", "decode", "directory", "restore", "local_rank",
            "local_select", "body_bound", "key_lookup", "ordinal_lookup", "index", "array_bits",
            "header", "checked", "short_le", "unshort", "key_rows", "ord_rows",
            "Valid.fetch", "Valid.key_rank", "Valid.ord_rank", "Valid.extent", "valid",
            "indexed", "packed_index", "reservation", "reserved_bits", "stride_bound")]
        weighted += ["MissingItems.Wide.Packed."+x for x in (
            "repeat_div", "step", "rank_correct", "first_correct", "scratch", "guarded",
            "lanes", "read", "extent")]
        rebuild(HERE, {"ReplayedGates": names, "MissingFrequencies": freq,
                       "MissingScans": scans, "MissingWide": weighted},
                check_pages, record, after_formal=compare_lean)
        record("PASS. Positive-depth token streams, disjoint banks, lists, storage and lookup bounds checked. "
               "Theorem 13 has Lean checks for weighted pruning, batch transfer, edit cost, "
               "page encoding, guard arithmetic, first occupied lane, the three packed arrays, "
               "exact ranks, retrieval, misses, the 12480s-bit array bound, partial indexes and "
               "a 300530t-bit reservation for the stated regional fields. "
               "Proposition 14 has conditional Lean checks of the chain, product and suffix. "
               "Whole-program RAM costs and external priority are outside the formal proof.")
        (HERE/"verification.txt").write_text("\n".join(log)+"\n", encoding="utf-8")
