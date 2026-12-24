"""Nested pruning with actual rank scans, original closures and reverse lifting.

This is a finite, structured stress test for Appendix A.3. The reduced solver
uses explicit optimality certificates (a tree and a matching circuit lower
bound) on a height-three family, not a general implementation of §9.
"""
from collections import Counter
from dataclasses import dataclass, field
from functools import cache
from itertools import combinations


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def plus(x, a, y, p):
    """Sparse x+a*y."""
    z = x.copy()
    for key, val in y.items():
        t = (z.get(key, 0)+a*val) % p
        if t:
            z[key] = t
        else:
            z.pop(key, None)
    return z


class Space:
    def __init__(self, p):
        self.p, self.rows = p, {}

    def reduce(self, x, track=None):
        while x and (j := min(x)) in self.rows:
            b, h = self.rows[j]
            if track is not None:
                track = plus(track, -x[j], h, self.p)
            x = plus(x, -x[j], b, self.p)
        return x, track

    def add(self, x, track=None):
        x, track = self.reduce(x, track)
        if not x:
            return track
        j = min(x)
        a = pow(x[j], -1, self.p)
        h = None if track is None else plus({}, a, track, self.p)
        self.rows[j] = (plus({}, a, x, self.p), h)
        return None


@dataclass
class Side:
    X: int
    W: int
    below: list
    protect: int
    keep: int = 0
    close: object = None
    indices: int = 0
    layers: list = field(default_factory=list)


@dataclass
class Component:
    C: int
    below: list
    depth: int = -1
    tree: object = None


def exercise(p, reverse, k=7, l=7, copies=8):
    H = 3
    cols, relations, counts = {}, [], Counter()
    def column(x):
        label = 1 << len(cols)
        cols[label] = x
        return label
    u = column({0:1})
    # Core column u. For each i, add a_i=v_i and scaled copies of
    # b_i=v_i+alpha_i*u. Under a_i add pairs w_ij, w_ij+gamma_ij*v_i.
    # Successive parallel relations deliberately touch different pruned pieces.
    family = {}
    pivots = {u}
    for i in range(k):
        v = 1+i
        a, bs, pairs = column({v:1}), [], []
        pivots.add(a)
        alpha = i % (p-1)+1
        for j in range(copies):
            scale = j % (p-1)+1
            b = column({v:scale, 0:scale*alpha % p})
            if bs:
                relations.append({b:1, bs[-1]:-scale*pow(cols[bs[-1]][v], -1, p) % p})
            else:
                relations.append({b:1, a:-1 % p, u:-alpha % p})
            bs.append(b)
        for j in range(l):
            w, gamma = k+1+i*l+j, (2*i+j) % (p-1)+1
            c = column({w:1})
            d = column({w:1, v:gamma})
            relations.append({d:1, c:-1 % p, a:-gamma % p})
            pairs.append(c | d)
            pivots.add(c)
        family[a] = (bs, pairs)
    E = sum(cols)
    @cache
    def span(A):
        s = Space(p)
        for x in bits(A):
            s.add(cols[x])
        return s
    def rank(A):
        return len(span(A).rows)
    def combine(row):
        v = {}
        for x, t in row.items():
            v = plus(v, t, cols[x], p)
        return v
    original = Space(p)
    for g in relations:
        assert len(g) <= 3 and not combine(g)
        original.add(g)
    assert len(original.rows) == len(cols)-rank(E) == len(relations)

    def components(X):
        s = Space(p)
        for e in bits(E ^ X):
            s.add(cols[e], {})
        parts = set()
        for e in bits(X):
            relation = s.add(cols[e], {e:1})
            item = e
            if relation:
                support = sum(relation)
                for C in list(parts):
                    if C & support:
                        parts.remove(C)
                        item |= C
            parts.add(item)
        return sorted(parts)

    def lam(X, B):
        return rank(X)+rank(B)-rank(X | B)
    def beta(X):
        return lam(X, E ^ X)
    def private(X):
        return rank(E)-rank(E ^ X)

    def scan(X):
        W, B = 0, E ^ X
        def step():
            # Use a different ordering at the outer cut. This can force
            # an inherited witness that the child's own scan would not save.
            order = list(bits(X ^ W))
            if X == E ^ u:
                last = max(family)
                first = (last, family[last][0][2])
                order.sort(key=lambda x: x not in first)
            for j in range(1, len(order)+1):
                for batch in combinations(order, j):
                    if lam(W | sum(batch), B) > lam(W, B):
                        counts['gains'] += 1
                        assert j <= 3
                        return sum(batch)
            raise AssertionError
        while lam(W, B) < beta(X):
            W |= step()
        assert W.bit_count() <= 3*beta(X)
        return W

    def side(X, h, inherit):
        assert beta(X) <= H-h
        W = scan(X)
        kids = [comp(C, h, inherit | W) for C in components(X)]
        return Side(X, W, kids, inherit | W)

    def comp(C, h, inherit):
        if C.bit_count() == 1:
            return Component(C, [])
        A = min(bits(C))
        B = C ^ A
        cost = private(C)-private(A)-private(B)
        assert A in pivots and cost == 1 <= h
        return Component(C, [side(A, h-cost, inherit), side(B, h-cost, inherit)])

    root = side(E, H, 0)
    assert len(root.below) == 1

    def select(S):
        I = (1 << len(S.below))-1
        S.indices = I
        def child(i):
            return S.below[i.bit_length()-1]
        assert all(c.depth >= 0 for c in S.below)
        @cache
        def rho(J):
            return lam(sum(child(i).C for i in bits(J)), E ^ S.X)
        @cache
        def cl(J):
            return sum(i for i in bits(I) if rho(J | i) == rho(J))
        S.close = cl
        # All flats by repeatedly adjoining one index, no representation used.
        flats, stack = {cl(0)}, [cl(0)]
        while stack:
            J = stack.pop()
            for i in bits(I ^ J):
                Q = cl(J | i)
                if Q not in flats:
                    flats.add(Q)
                    stack.append(Q)
        covers = {P | Q for P in flats for Q in flats}
        order = sorted(bits(I), key=lambda i: (-child(i).depth, i if S.X == E ^ u else -i))
        for _ in range(H+1):
            L = 0
            for i in order:
                if i & S.keep:
                    continue
                if any(not (A & i) and not (L & ~A) for A in covers):
                    L |= i
            for i in bits(I ^ S.keep):
                for A in covers:
                    if not A & i:
                        assert any(child(j).depth >= child(i).depth for j in bits(L & ~A))
            assert not L & S.keep
            S.layers.append(L)
            S.keep |= L
        S.keep |= order[0]
        ordinary = S.keep
        S.keep |= sum(i for i in bits(I) if child(i).C & S.protect)
        for i in bits(S.keep ^ ordinary):
            counts['inherited only' if not child(i).C & S.W else 'own extra'] += 1
        assert sum(4**beta(child(i).C) for i in bits(S.keep)) <= (
            2*H+3+(H+1)*3*H)*4**beta(S.X)
        for i in bits(S.keep):
            assert not (I ^ S.keep) & ~cl(S.keep ^ i)

    def inspect(D, live, tree):
        par, loc = tree
        assert D & live == 0 and set(bits(live)) == set(loc)
        assert len(par) == rank(D | live)-rank(D)
        def ancestors(v):
            path = []
            while v:
                assert v not in path
                path.append(v)
                v = par[v]
            return path
        under = {v:sum(x for x in loc if v in ancestors(loc[x])) for v in par}
        for v in par:
            branch = sum(v in ancestors(w) for w in par)
            assert branch <= rank(D | live)-rank(D | (live ^ under[v]))
        dep = {v:len(ancestors(v)) for v in par}
        counts['tree checks'] += 1
        return max(dep.values(), default=0), under, dep

    def certify(D, Z):
        # Exact trees for this family. Verify optimality on every reduced
        # instance by an actual circuit in the contracted representation.
        if Z.bit_count() == 1:
            t = int(rank(D | Z) > rank(D))
            return ({Z:0} if t else {}, {Z:Z if t else 0}), t
        if Z.bit_count() == 2:
            first = Z & -Z
            tree, circuit = ({first:0}, {x:first for x in bits(Z)}), Z
        else:
            par, loc = {}, {}
            top = u & Z
            if top:
                par[u], loc[u] = 0, u
            triangles = []
            for a, (bs, pairs) in family.items():
                if not a & Z:
                    continue
                par[a], loc[a] = top, a
                for b in bs:
                    if b & Z:
                        loc[b] = a
                for P in pairs:
                    if P & Z:
                        assert P & Z == P
                        c = P & -P
                        par[c] = a
                        loc[c] = loc[P ^ c] = c
                triangles.append((a, next(b for b in bs if b & Z), next(P for P in pairs if P & Z)))
            if top:
                circuit = sum(b | P for _, b, P in triangles[:2])
            else:
                a, _, P = triangles[0]
                circuit = a | P
            tree = par, loc
        target = rank(D)+circuit.bit_count()-1
        assert rank(D | circuit) == target
        assert all(rank(D | (circuit ^ x)) == target for x in bits(circuit))
        return tree, (circuit.bit_count()-1).bit_length()

    def images(D, Z, events):
        if not events:
            return
        omit = []
        for S, _, _, cut in events:
            assert not S.W & ~Z
            L = Space(p)
            for x in bits(S.W):
                L.add(cols[x], {x:1})
            omit.extend((child.C, L) for child in cut)
        assert sum(C for C, _ in omit) == (E ^ D ^ Z)
        assert sum(C.bit_count() for C, _ in omit) == (E ^ D ^ Z).bit_count()
        image = Space(p)
        for g in relations:
            base = {x:t for x, t in g.items() if x & Z}
            replacements = {}
            hits = 0
            for C, L in omit:
                summands = {x:t for x, t in g.items() if x & C}
                if not summands:
                    continue
                hits += 1
                residue, negative = L.reduce(combine(summands), {})
                assert not residue
                replacements = plus(replacements, -1, negative, p)
            row = plus(base, 1, replacements, p)
            bad = plus(base, -1, replacements, p)
            assert not span(D).reduce(combine(row))[0]
            assert len(row) <= 3+9*H and all(x & Z for x in row)
            counts['opposite sign detected'] += bool(span(D).reduce(combine(bad))[0])
            counts['multiple deleted pieces'] += hits >= 2
            image.add(row)
        assert len(image.rows) == Z.bit_count()-rank(D | Z)+rank(D)
        counts['surjections'] += 1

    def solve(C):
        D, live, events = E ^ C.C, C.C, []
        def prune(S):
            nonlocal live
            # Dropping exterior labels can only increase all private ranks.
            # Equality on the full side implies equality on every subset.
            assert S.X & live == S.X
            assert rank(D | live)-rank(D | (live ^ S.X)) == private(S.X)
            cuts = [child for j, child in enumerate(S.below) if not (S.keep >> j & 1)]
            before = live
            live ^= sum(child.C for child in cuts)
            if cuts:
                events.append((S, before, live, cuts))
                for child in cuts:
                    assert rank(D | before)-rank(D | (before ^ child.C)) == private(child.C)
                    counts['positive cuts' if private(child.C) else 'zero cuts'] += 1
            for j, child in enumerate(S.below):
                if S.keep >> j & 1:
                    for sub in child.below[::reverse]:
                        prune(sub)
        for S in C.below[::reverse]:
            prune(S)
        if C.C == E:
            assert len(events) >= 3
            assert events[0][0].X & events[1][0].X == events[1][0].X
            assert not (events[1][0].X & events[2][0].X)
            print(f'F{p} sibling direction {reverse}: root {E.bit_count()} -> {live.bit_count()},',
                  'deletion batches', len(events))
        images(D, live, events)
        tree, opt = certify(D, live)
        assert inspect(D, live, tree)[0] == opt
        for S, before, after, cuts in reversed(events):
            assert live == after
            par, loc = tree
            _, under, dep = inspect(D, live, tree)
            for child in cuts:
                j = 1 << S.below.index(child)
                needed = []
                for v, Xv in under.items():
                    A = sum(1 << k for k, part in enumerate(S.below)
                            if (S.keep >> k & 1) and not (Xv & part.C))
                    if not j & S.close(A):
                        needed.append(v)
                    else:
                        exterior = D | (after ^ Xv)
                        assert rank(exterior | child.C)-rank(exterior) == private(child.C)
                at = max(needed, key=dep.get, default=0)
                assert dep.get(at, 0)+child.depth <= opt
                assert all(not under[at] & ~under[v] for v in needed)
                subpar, subloc = child.tree
                assert not par.keys() & subpar.keys() and not loc.keys() & subloc.keys()
                par.update({x:(y or at) for x, y in subpar.items()})
                loc.update({x:(y or at) for x, y in subloc.items()})
            live = before
            assert inspect(D, live, tree)[0] == opt
        assert live == C.C
        C.tree, C.depth = tree, opt

    def postorder(S):
        for child in S.below:
            for sub in child.below:
                postorder(sub)
            solve(child)
        if S is not root:
            select(S)
    postorder(root)
    assert root.below[0].depth == H
    assert counts['inherited only'] and counts['own extra']
    assert counts['multiple deleted pieces'] and counts['surjections'] == k+1
    assert bool(counts['opposite sign detected']) == (p != 2)
    print(' ', dict(counts))
    span.cache_clear()


if __name__ == '__main__':
    for prime in (2, 3, 5, 7):
        for direction in (1, -1):
            exercise(prime, direction)
    print('PASS')
