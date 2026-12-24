"""Small independent oracle and record checks for §§2, 5 and 9.

Use actual GF(2) ranks.  Each bit in a set is an individual label.
No supplied check or transcript is imported.
"""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def nonempty(x):
    y = x
    while y:
        yield y
        y = (y-1) & x


def gf2(columns):
    pivots = {}
    for x in columns:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def rank_table(columns):
    return tuple(gf2(columns[j.bit_length()-1] for j in bits(x))
                 for x in range(1 << len(columns)))


def pieces(r, x):
    # Components from all direct cuts, independent of a basis.
    parts = []
    while x:
        c = x
        for z in nonempty(x):
            if (x & -x) & z and r[z]+r[x ^ z] == r[x]:
                c &= z
        assert c and r[c]+r[x ^ c] == r[x]
        parts.append(c)
        x ^= c
    return tuple(parts)


def dual_depth(r):
    # Minimum split cost along a worst path, on duals of restrictions.
    d = [0] * len(r)
    for x in range(1, len(r)):
        d[x] = (1-r[x] if x.bit_count() == 1 else min(
            r[z]+r[x ^ z]-r[x]+max(d[z], d[x ^ z])
            for z in nonempty(x ^ (x & -x))))
    return d


def prefix_checks():
    # All multisets of <=6 columns of GF(2)^3 including loops.
    hist = Counter()
    for n in range(7):
        for columns in combinations_with_replacement(range(8), n):
            hist["matrices"] += 1
            r = rank_table(columns)
            E = len(r)-1
            summands = set(pieces(r, E))
            # An independent restricted-depth reference via all binary splits.
            # r_{(M|U)*}(A) on A <= U.
            @cache
            def exact(U):
                dual = [0]*(E+1)
                for A in nonempty(U):
                    dual[A] = A.bit_count()+r[U ^ A]-r[U]
                @cache
                def opt(X):
                    if X.bit_count() < 2:
                        return X.bit_count()-dual[X]
                    return min(dual[A]+dual[X ^ A]-dual[X]+max(opt(A), opt(X ^ A))
                               for A in nonempty(X & (X-1)))
                return opt(U)

            d = exact(E)
            s = max(3, *(sum((x >> j) & 1 for x in columns) for j in range(3)))
            for D in range(E+1):
                if not (r[D] == D.bit_count() == r[E]):
                    continue
                hist["bases"] += 1
                for t in range(1, r[E]+1):
                    hist["thresholds"] += 1
                    circuits = []
                    failed = False
                    for e in bits(E ^ D):
                        stack, supp = [D] if D else [], 0
                        while stack:
                            Z = stack.pop()
                            S = (D ^ Z) | e
                            if r[S] < S.bit_count():
                                continue
                            if Z.bit_count() == 1:
                                supp |= Z
                                if supp.bit_count() == 2**t:
                                    failed = True
                                    break
                            else:
                                half = sum(list(bits(Z))[:Z.bit_count()//2])
                                stack.extend([half, Z ^ half])
                        if failed:
                            break
                        direct = sum(x for x in bits(D) if r[(D ^ x) | e] == r[E])
                        assert direct == supp
                        circuits.append(supp | e)
                    if failed:
                        assert d > t
                        hist["circuit failures"] += 1
                        continue
                    # Try every connected order, merging identical prefixes.
                    @cache
                    def visit(U):
                        assert len(pieces(r, U)) == 1
                        assert (U & D).bit_count() == r[U]
                        assert U.bit_count() <= (4*s)**t + 2**t
                        if exact(U) > t:
                            assert d > t
                            hist["later failures"] += 1
                            return False
                        assert U.bit_count() <= (4*s)**t
                        hist["successes"] += 1
                        moves = [c for c in circuits if c & U and c & ~U]
                        if not moves:
                            assert U in summands
                            return True
                        nexts = {visit(U | c) for c in moves}
                        assert len(nexts) == 1
                        return nexts.pop()

                    verdicts = [visit(c) for c in circuits]
                    assert all(verdicts) == (d <= t)
    assert hist["later failures"] and hist["circuit failures"]
    print('Prefix tests, all binary 3-row multisets through n=6:', dict(hist))
    # K4, a path basis and its closing edge. Dual row support 3 via self-duality.
    K4 = rank_table([2**i + 2**j for i, j in combinations(range(4), 2)])
    assert all(K4[x]+K4[63 ^ x]-K4[63] >= min(2, x.bit_count(), 6-x.bit_count())
               for x in range(64))
    D, U = 1+8+32, 1+4+8+32
    assert K4[D] == 3 and all(K4[U ^ i] == 3 for i in bits(U))
    assert K4[1+8]+K4[4+32]-K4[U] == 1
    assert all(A.bit_count()+K4[U ^ A]-K4[U] == 1 for A in nonempty(U))
    print('K4: 3-connected, fundamental C4 loses connectivity and has dual U(1,4)')


# Trees are (incoming-independent event cost u, recorded budget, left, right).
# A zero u denotes a stop. Each forest is a sorted tuple, including ().
def weight(T):
    u, g, L, R = T
    return (u*max(1, int(bool(L))+bool(R)) if u else 1) * 2**g + sum(
        weight(child) for child in L+R)


def prefix_ok(T, s):
    # All ancestor-closed sets via independent inclusion choices at each child.
    def deficits(t):
        u, _, L, R = t
        scores = {len(L+R)-1-(s-1)*u}
        for c in L+R:
            scores = {a+b for a in scores for b in deficits(c)}
        return scores | {0}
    return max(deficits(T)) == 0


def stop(j):
    return (0, j, (), ())


@cache
def syntax(f):
    out = {stop(j) for j in range(f+1)}
    for g in range(f):
        # Enumerate multisets by total weight, before any rank or prefix test.
        packs = [{()}] + [set() for _ in range(2**g)]
        for c in sorted(syntax(g)):
            k = weight(c)
            for j in range(k, len(packs)):
                packs[j].update(F+(c,) for F in packs[j-k])
        arr = set.union(*packs)
        for v in range(3):
            for u in range(1, 2+f-g-v):
                for L, R in product(arr if v else [()], arr if v == 2 else [()]):
                    if int(bool(L))+bool(R) != v:
                        continue
                    T = (u, g, L, R)
                    if weight(T) <= 2**f:
                        out.add(T)
                        out.add((u, g, R, L))
    return frozenset(out)


def local(m, triangular=False):
    # Root rank r and private rank p of the m-pair group, contracting e.
    basis = [1 << i for i in range(m-1)]
    x = basis+[sum(basis)]
    e = 1 << (m-1)
    z = [sum(basis[:j]) for j in range(2, m-1)] if triangular else []
    col = x+[y ^ e for y in x]+z
    r, p = rank_table(col), rank_table([v & ~e for v in col])
    d = dual_depth(r)
    J = len(r)-1
    assert len(pieces(p, J)) == 1 and r[J] == p[J]+1
    # Verify beta and F=(M0)|J by dual ranks on every subset. Then
    # add a copy of x0 outside X and check that the rule must not apply.
    for ext in ([e, e], [e, e, x[0]]):
        b = gf2(col)+gf2(ext)-gf2(col+ext)
        assert b == len(ext)-1
        for A in range(J+1):
            F = A.bit_count()+p[J ^ A]-p[J]
            M0 = A.bit_count()+gf2(ext+[col[k.bit_length()-1] for k in bits(J ^ A)])-gf2(ext+col)
            assert M0-F in range(b) and (A != J or M0-F == b-1)
    # First method. Check proposed records by matching private components.
    @cache
    def match(active, f, forest):
        if not active or not forest:
            return not active and not forest
        return any(accept(active[0], f, tree) and
                   match(active[1:], f, forest[:i]+forest[i+1:])
                   for i, tree in enumerate(forest))

    @cache
    def entrance(U, f, F):
        if bool(r[U]-p[U]) != bool(F) or sum(map(weight, F)) > 2**f:
            return False
        if not F:
            return d[U] <= f
        active = tuple(z for z in pieces(p, U) if r[z] > p[z])
        return d[U ^ sum(active)] <= f and match(active, f, F)

    @cache
    def accept(U, f, tree):
        u, g, L, R = tree
        if not u:
            return d[U] <= g <= f
        v = int(bool(L))+bool(R)
        if g >= f or u+v-1 > f-g or weight(tree) > 2**f:
            return False
        return any(p[A]+p[U ^ A]-p[U] == u and
                   entrance(A, g, L) and entrance(U ^ A, g, R)
                   for A in nonempty(U) if A != U)

    # Second method. Generate just realizable records, from the label sets up.
    @cache
    def records(U, f):
        out = {stop(j) for j in range(d[U], f+1)}
        for A in nonempty(U & (U-1)):
            B = U ^ A
            u = p[A]+p[B]-p[U]
            v = r[A]-p[A]+r[B]-p[B]
            assert u > 0
            for g in range(min(f, f-u-v+2)):
                for L, R in product(real_forests(A, g), real_forests(B, g)):
                    if weight((u, g, L, R)) <= 2**f:
                        out.update(((u, g, L, R), (u, g, R, L)))
        return out

    @cache
    def real_forests(U, g):
        if r[U] == p[U]:
            return {()} if d[U] <= g else set()
        active = []
        for z in pieces(p, U):
            if p[z] < r[z]:
                active.append(records(z, g))
            elif d[z] > g:
                return set()
        return {tuple(sorted(F)) for F in product(*active) if sum(map(weight, F)) <= 2**g}

    data = []
    for f in range(4):
        top = {T for T in syntax(f) if entrance(J, f, (T,))}
        assert top == records(J, f)
        assert all(prefix_ok(T, 3 if triangular else max(3, m)) for T in top)
        data.append(top)
    print('m', m, 'triangulated', triangular, 'D(J)', d[J],
          'actual admissions f=0..3', list(map(len, data)))
    if m == 4 and not triangular:
        assert len(data[-1]) == 11 and sum(not prefix_ok(x, 3) for x in data[-1]) == 9
    if triangular:
        # A valid whole tree with a subtree that would be wrongly filtered.
        sub = (1, 1, (stop(0),)*2, (stop(0),)*2)
        whole = (1, 3, (), (sub,))
        assert entrance(J, 4, (whole,)) and prefix_ok(whole, 3) and not prefix_ok(sub, 3)
        print('At f=4 an admitted root passes the prefix test and a child fails in isolation')
    return d[J], data


def union_checks():
    for f in range(4):
        pool = syntax(f)
        assert len(pool) == (1, 6, 31, 332)[f]
        assert all(c in pool for _, _, L, R in pool for c in L+R)
        assert all(T in pool for j in range(f) for T in syntax(j))
        print('Syntax f', f, 'unfiltered', len(pool), 'prefix s=3',
              sum(prefix_ok(T, 3) for T in pool))
    two, three, four, tri = local(2), local(3), local(4), local(4, True)
    # Synthetic list of case-table inputs assembled from the actual groups.
    # Repetitions in both side and class fields must have no effect.
    cases = [(1, three), (1, four), (1, tri), (2, four), (1, two)]
    count = []
    for a in range(4):
        entries = {}
        pretest = []
        for j, (beta, (depth, table)) in enumerate(cases):
            if depth <= a:
                pretest.append(j)
                if beta == 1:
                    for side, cls, f in product((0, 1), (0, 1), range(a+1)):
                        entries[j, side, cls, f] = table[f]
        U = set().union(*entries.values())
        assert U == set().union(*(tables[a] for beta, (d, tables) in cases if beta == 1 and d <= a))
        count.append(len(U))
        if a == 3:
            assert 3 in pretest and not any(k[0] == 3 for k in entries)
            assert len(U) < sum(map(len, entries.values()))
        print('Trial', a, 'pretests passing D<=a', pretest,
              'table memberships', sum(map(len, entries.values())), 'distinct', len(U))
    assert count[0] <= 1 and count == sorted(count) and count[-1] > 32
    # Later unions contain the last one, by keeping all old entrance budgets.
    print('Cutoffs for these table inputs at h=8,16,24,32,40:',
          [max(a for a, k in enumerate(count) if k <= 2**(h//8)) for h in range(8, 41, 8)])
    genuine_case(two, three)


def genuine_case(two, three):
    # A real case of 2.12 with k=1, h=8 in a t=9 trial. Build N0 over F2
    # from two circuits (sizes 2 and 3), their shifts by e=1, four e's
    # and one variable exterior column z. The first and last e's are B1,B2.
    # z is contracted in M0. Local N, including the seed, is independent of z.
    fixed = (1, 1 << 13)
    cols = [1, 2, 2, 3, 3, 4, 8, 12, 5, 9, 13, 1, 1, 1]
    groups = (15 << 1, 63 << 5, 1 << 11, 1 << 12)
    T = (3 << 1) | (7 << 5)
    X = (1 << len(cols))-1
    z, E = X+1, 2*X+1
    S = X ^ T
    r = rank_table(cols)
    assert pieces(r, X) == (X,)
    D = X ^ (1 | 2 | 32 | 64)
    primal = lambda Y: Y.bit_count()+r[X ^ Y]-r[X]
    assert primal(D) == D.bit_count() == primal(X) == 10
    assert primal(S) == S.bit_count()-1 and S & ~D == 1
    assert all(primal(S ^ x) == S.bit_count()-1 for x in bits(S))
    assert all(r[T|x]-r[T] == 1 for x in bits(S))  # one seed class
    assert pieces(r, T) == (6, 7 << 5)
    for B in fixed:
        # Requirements agree on both sides. The two nonempty sets give
        # distinct cliques in the forcing graph, with B1,B2 isolated.
        for C, J in zip(pieces(r,T), groups):
            F = (T ^ C) | B
            assert sum(x for x in bits(S) if r[F|x] > r[F]) == (S & J)
        priv = [r[B|A]-1 for A in range(X+1)]
        assert pieces(priv, sum(groups)) == groups
    d = dual_depth(r)
    assert tuple(d[J] for J in groups) == (1, 3, 0, 0)
    depths = {}
    for sides in product((0,1), repeat=4):
        A = fixed[0] | sum(G for G,i in zip(groups,sides) if not i)
        B = X ^ A
        assert r[A]+r[B]-r[X] == 1
        depths[sides] = (d[A], d[B])
    assert min(1+max(pair) for pair in depths.values()) == d[X]
    # Direct admissions on the two one-label groups. For the larger groups
    # local() above used two independent enumeration directions.
    one = (0, [{stop(j) for j in range(f+1)} for f in range(4)])
    info = (two, three, one, one)
    for exterior in (1, 2, 4):
        # z is parallel to an existing column. Relations from the circuits,
        # the five shift triangles and four duplicate pairs span the kernel.
        full = rank_table(cols+[exterior])
        assert pieces(full,E) == (E,) and full[X]+full[z]-full[E] == 1
        rel = [G for G in nonempty(E) if G.bit_count() <= 3 and
               full[G] == G.bit_count()-1 and
               all(full[G ^ g] == G.bit_count()-1 for g in bits(G))]
        assert gf2(rel) == E.bit_count()-full[E]
        assert (D|z).bit_count() == E.bit_count()-full[E] and full[X ^ D] == full[E]
        beta = tuple(full[G]+full[E ^ G]-full[E] for G in groups)
        assert beta == (1+(exterior==2), 1+(exterior==4), 1, 1)
        for J,b in zip(groups,beta):
            for B in fixed:
                for Y in subsets_of(J):
                    # r_M0(Y) minus the rank in the dual private matroid.
                    loss = full[E ^ Y]-full[E]-r[(J ^ Y)|B]+r[J|B]
                    assert 0 <= loss <= b-1 and (Y != J or loss == b-1)
        # At a=1 exactly the two stops occur. At every higher trial
        # a singleton gives at least three actual stops, so it fails.
        for a in range(4):
            union = set().union(*(entry[1][f] for i,entry in enumerate(info)
                                  if entry[0] <= a and beta[i] == 1
                                  for f in range(a+1)))
            assert (len(union) <= 2) == (a <= 1)
        small = [j for j in range(4) if beta[j] == 1 and d[groups[j]] <= 1]
        # For each original split, use the two actual child optima. For each
        # small group give a stop at its own depth. Check every matching to
        # these slots, keeping deep and exceptional groups fixed throughout.
        matches = bad_without_test = 0
        for source,budget in depths.items():
            for perm in permutations(small):
                dest = list(source)
                for j,k in zip(small,perm):
                    dest[k] = source[j]
                okay = all(a <= b for a,b in zip(depths[tuple(dest)],budget))
                if all(stop(d[groups[j]]) in info[k][1][1] for j,k in zip(small,perm)):
                    assert okay
                    matches += 1
                elif not okay:
                    bad_without_test += 1
        assert matches == 32 and bad_without_test == (0 if exterior == 2 else 8)
        print('Actual common-class case, beta', beta, 'cutoff 1, assignments', len(depths),
              'admissible permutations', matches, 'failures ignoring admission', bad_without_test)


def subsets_of(J):
    yield 0
    yield from nonempty(J)


def wide_boundaries():
    # Thirty-two pairs with a common exterior. Columns are not replicated
    # by the DP here. Check ranks of each witness directly.
    m = 32
    x = [1 << j for j in range(m-1)]+[(1 << (m-1))-1]
    e = 1 << (m-1)
    shifted = [a ^ e for a in x]
    J = x+shifted
    assert gf2(J+[e, e]) == m and gf2(x) == m-1
    assert all(gf2(x+[b]) == m and gf2([e, b]) == 2 for b in shifted)
    assert gf2(J+[e])-gf2([e]) == m-1
    def balanced(indices):
        vectors = [x[i] for i in indices]+[shifted[i] for i in indices]
        if len(indices) == 1:
            assert gf2(vectors) == 2
            return 0
        k = len(indices)//2
        A, B = indices[:k], indices[k:]
        assert gf2(vectors) == len(indices)+1
        return 1+max(balanced(A), balanced(B))
    keys, lost = set(), set()
    for j in range(1, m):
        L, R = (stop(0),)*j, (stop(0),)*(m-j)
        assert gf2(x[:j])+gf2(x[j:])-gf2(x) == 1
        assert gf2(x[:j]+shifted[:j])+gf2(x[j:]+shifted[j:])-gf2(J) == 2
        assert max(balanced(range(j)), balanced(range(j, m))) <= 5
        t = (1, 5, L, R)
        assert weight(t) == 96 and prefix_ok(t, 32)
        keys.add(t)
        lost.add((t[:2], L+R, bool(L), bool(R)))
    assert len(keys) == 31 and len(lost) == 1
    print('66 labels, 31 feasible ordered boundaries collapse to one if the boundary is removed')


if __name__ == '__main__':
    prefix_checks()
    union_checks()
    wide_boundaries()
    print('PASS')
