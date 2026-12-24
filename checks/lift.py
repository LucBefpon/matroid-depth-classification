"""Independent finite tests of subdivision, signed estimates and interpolation.

All arithmetic is exact. The hierarchy enumeration uses old position labels
as colours, allowing every possible interleaving of their copies.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, lcm, prod


def constants():
    # e < 11/4 by summing through 3!, then a geometric tail of ratio 1/5.
    assert sum(Fraction(1, factorial(i)) for i in range(4))+Fraction(5, 96) < Fraction(11, 4)
    assert (60*11)**2 < 2**15 * 4**2 and 3**58 < 2**92
    assert 3960*11 < 2**14 * 4 and 2*3125**10 < 3456**10
    for q in range(2, 1001):
        R, N = 33*q, 3960*q
        assert N == 120*R and 9*N == 5*7128*q
        assert 1+comb(q, 2) <= 2**(q-1)
        assert comb(R, 2) < 2**R
        assert 2*(1+2**(9*R-R//2)+R*2**(9*R-N//50)) < 2**(9*R)
        if q <= 20:
            assert factorial(q) <= 2**comb(q, 2) and factorial(R) <= 2**comb(R, 2)
            assert comb(N, q) < 2**(14*q)
            assert sum(comb(60*R, i) for i in range(R+1))**2 < 2**(15*R)
            assert 2**(N//50)*3125**(N//5) < 3456**(N//5)
    print('Signed bound: exact constant inequalities, rounded failure sum q=2..1000,',
          'direct factorial, binomial and tail checks q=2..20')


def hierarchies(mult):
    # Leaves have weights 1. A node is mixed for a test when its colour
    # mask meets both sides. Two mixed children always fail.
    tests = range(1, 8)  # complement representatives on four old positions
    full = (mult,)*4
    nodes = defaultdict(list)
    for j in range(4):
        nodes[tuple(int(i==j) for i in range(4))].append((j, 2**j, 127))
    level = 1
    def mixes(mask, test):
        return bool(mask & test and mask & ~test)
    while level < 4*mult:
        nxt = defaultdict(list)
        for c, d in combinations_with_replacement(sorted(nodes), 2):
            together = tuple(a+b for a, b in zip(c, d))
            if max(together) > mult:
                continue
            for i, (tree1, m, good1) in enumerate(nodes[c]):
                for tree2, n, good2 in nodes[d][i if c == d else 0:]:
                    good = good1 & good2
                    for t in tests:
                        if mixes(m, t) and mixes(n, t):
                            good &= ~(1 << (t-1))
                    nxt[together].append(((tree1, tree2), m | n, good))
        nodes = nxt
        level *= 2
    return nodes[full]


def leaves(tree):
    return [tree] if type(tree) is int else leaves(tree[0])+leaves(tree[1])


def passing_list(order):
    # Direct definition: all mixed dyadic intervals must be nested.
    good = 0
    for t in range(1, 8):
        intervals = []
        w = 2
        while w <= len(order):
            for j in range(0, len(order), w):
                if len({bool(2**v & t) for v in order[j:j+w]}) == 2:
                    intervals.append(set(range(j, j+w)))
            w *= 2
        if all(a <= b or b <= a for a, b in combinations(intervals, 2)):
            good |= 2**(t-1)
    return good


def hierarchy_tests():
    base = {x[2] for x in hierarchies(1)}
    assert len(base) == 3
    good = {a for a in range(128) if any(not (a & ~b) for b in base)}
    for m in (2, 4):
        nodes = hierarchies(m)
        recovered, permuted, by_mask = set(), 0, Counter()
        for tree, mask, ok in nodes:
            assert mask == 15
            order = leaves(tree)
            assert passing_list(order) == ok
            by_mask[ok] += 1
            # Use ALL passing tests, even if few remain for scrambled copies.
            pat = [tuple(bool(t & 2**i) for t in range(1, 8) if ok >> (t-1) & 1)
                   for i in range(4)]
            available = defaultdict(list)
            for i in range(4):
                available[pat[i]].append(i)
            labels = []
            for k in range(0, 4*m, m):
                chunk = order[k:k+m]
                assert len(set(pat[i] for i in chunk)) == 1
                labels.append(available[pat[chunk[0]]].pop())
                if len(set(chunk)) > 1 and ok.bit_count() >= 2:
                    permuted += 1
            assert sorted(labels) == list(range(4)) and ok & ~passing_list(labels) == 0
            recovered.add(ok)
        fits = {a for a in range(128) if any(not (a & ~b) for b in recovered)}
        assert fits == good and permuted
        assert (2**(3-1) | 2**(6-1)) not in fits  # two overlapping pairs
        print('D', m, 'coloured trees', len(nodes), 'scrambled clusters with >=2 tests',
              permuted, 'families', len(fits), 'YES,', 128-len(fits), 'NO, all recovered')
    for _, _, ok in hierarchies(1):
        assert ok in recovered


class Field:
    def __init__(self, size):
        self.size = size   # 0 for rationals, 8 for GF(2)[x]/(x^3+x+1)
    def elt(self, a):
        return a if self.size else Fraction(a)
    def sub(self, a, b):
        if self.size == 8:
            return a ^ b
        return (a-b) % self.size if self.size else a-b
    def mul(self, a, b):
        if self.size == 8:
            x = 0
            while b:
                if b & 1:
                    x ^= a
                a <<= 1
                if a & 8:
                    a ^= 0b1011
                b >>= 1
            return x
        return a*b % self.size if self.size else a*b
    def div(self, a, b):
        if self.size == 8:
            return next(c for c in range(8) if self.mul(c, b) == a)
        return (a*pow(b, -1, self.size)) % self.size if self.size else a/b
    def rank(self, columns):
        basis = {}
        for c in columns:
            for i, v in enumerate(c):
                # Re-fetch coordinates after each elimination.
                if not c[i]:
                    continue
                if i in basis:
                    c = [self.sub(a, self.mul(c[i], b)) for a, b in zip(c, basis[i])]
                else:
                    basis[i] = [self.div(a, c[i]) for a in c]
                    break
        return len(basis)
    def template(self, q):
        points = [self.elt(i) for i in range(2*q-1)]
        def L(i, x):
            v = self.elt(1)
            for j, y in enumerate(points[:q]):
                if i != j:
                    v = self.mul(v, self.div(self.sub(x, y), self.sub(points[i], y)))
            return v
        return [tuple(L(i, x) for i in range(q)) for x in points]


def lift(q, field, v, edges):
    F = Field(field)
    B = F.template(q)
    assert all(B[i][j] == (i == j) for i in range(q) for j in range(q))
    assert all(sum(bool(x) for x in row) == q for row in zip(*B))
    assert all(F.rank(S) == q for S in combinations(B, q))
    if not field:
        scale = lcm(*(x.denominator for row in B for x in row))
        assert all(int(scale*x) == scale*x for row in B for x in row)
    A = [tuple(F.sub(F.elt(int(a == j)), F.elt(int(b == j))) for j in range(v-1))
         for a, b in edges]
    blocks = [[tuple(F.mul(x, y) for x in c for y in a) for c in B] for a in A]
    cols = sum(blocks, [])
    assert max(sum(bool(z) for z in row) for row in zip(*cols)) <= 3*q
    assert max(sum(bool(z) for z in row) for row in cols) <= 2*q
    for mask in range(2**len(A)):
        I = [i for i in range(len(A)) if mask >> i & 1]
        assert F.rank(sum([blocks[i] for i in I], [])) == q*F.rank(A[i] for i in I)
    return F, cols


def block_tests():
    for q, size in [(2, 3), (3, 5), (4, 7), (4, 8), (3, 0), (5, 0)]:
        v = q+1
        G = [(i, (i+1) % v) for i in range(v)]
        F, P = lift(q, size, v, G)
        assert F.rank(P) == q*q
        if q < 5:
            assert all(F.rank(S) == q for S in combinations(P, q))
        print('q', q, 'field', size or 'Q', 'cycle', v, 'all block unions',
              2**v, 'independent q-sets tested', comb(len(P), q) if q < 5 else 0)
    # Girth matters: first point in each of three blocks carries the cycle relation.
    F, P = lift(3, 5, 3, [(0, 1), (1, 2), (2, 0)])
    assert F.rank(P[::5]) == 2
    F, P = lift(2, 3, 4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    E = 2**len(P)-1
    r = [F.rank(c for i, c in enumerate(P) if x >> i & 1) for x in range(E+1)]
    dual = [x.bit_count()+r[E ^ x]-r[E] for x in range(E+1)]
    for x in range(1, E):
        assert r[x]+r[E ^ x]-r[E] >= min(2, x.bit_count(), (E ^ x).bit_count())
    d = [0]*(E+1)
    for x in range(1, E+1):
        opt = x.bit_count()-dual[x]
        a = (x-1) & x
        while a:
            opt = min(opt, dual[a]+dual[x ^ a]-dual[x]+max(d[a], d[x ^ a]))
            a = (a-1) & x
        d[x] = opt
    assert d[E] == 4
    print('q=3 triangle fails independence. Lifted C4 at q=2 over F3:',
          E//2, 'unordered nontrivial cuts, depth', d[E])


def subdivide():
    # Both chords of K4, then one chord. Enumerate simple cycle girth by
    # shortest path with each edge excluded, on actual expanded edge lists.
    for D in (4, 8, 16):
        for chord_count in (1, 2):
            v = 4*D
            edges = [(i, (i+1) % v) for i in range(v)]+[(0, 2*D), (D, 3*D)][:chord_count]
            adjacency = defaultdict(set)
            for u, w in edges:
                adjacency[u].add(w)
                adjacency[w].add(u)
            assert max(map(len, adjacency.values())) == 3
            girth = len(edges)+1
            for a, b in edges:
                seen, todo = {a}, deque([(a, 0)])
                while todo:
                    x, dist = todo.popleft()
                    if x == b:
                        girth = min(girth, dist+1)
                        break
                    for y in adjacency[x]-seen:
                        if (x, y) != (a, b):
                            seen.add(y)
                            todo.append((y, dist+1))
            assert girth == 2*D+1
        print('Subdivided cycle edges only, D', D, 'girth', girth, 'with 1 or 2 chords')


if __name__ == '__main__':
    constants()
    hierarchy_tests()
    subdivide()
    block_tests()
    print('PASS')
