"""Compare a restarting scan with the single pass, for every order of two examples.

Bit sets index labels.  Ranks are computed via modular row reduction, never
from the intended transcript of the scan.  No source script is imported.
"""
from collections import Counter
from itertools import combinations, permutations
from math import factorial


def rank(rows, field):
    a = [list(row) for row in rows]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][j] % field), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        for i in range(r + 1, len(a)):
            if a[i][j] % field:
                a[i] = [(a[r][j]*x - a[i][j]*y) % field
                        for x, y in zip(a[i], a[r])]
        r += 1
    return r


def instance(add_triangles, field):
    e, f, g, a, c, u = [tuple(int(i == j) for j in range(6)) for i in range(6)]
    def plus(x, y, scale=1):
        return tuple((s + scale*t) % field for s, t in zip(x, y))
    b, d, v = plus(e, a), plus(f, c), plus(g, u)
    w, z = plus(a, u), plus(c, v, -1)
    k = plus(w, z)  # a + c - g
    X = [k, a, b, c, d, u, v]
    if add_triangles:
        X.extend((w, z))
    B = [e, f, g]
    all_columns = X + B
    m = len(X)
    # b-a=e, d-c=f, v-u=g. Last identities generate the whole kernel.
    relations = [{2:1, 1:-1, m:-1}, {4:1, 3:-1, m+1:-1}, {6:1, 5:-1, m+2:-1}]
    if add_triangles:
        relations.extend(({7:1, 1:-1, 5:-1}, {8:1, 3:-1, 6:1}, {0:1, 7:-1, 8:-1}))
    else:
        relations.append({0:1, 1:-1, 3:-1, m+2:1})
    for rel in relations:
        assert all(not sum(c*all_columns[i][j] for i, c in rel.items()) % field
                   for j in range(6))
    assert rank([[rel.get(i, 0) for i in range(m+3)] for rel in relations], field) == (
        len(relations)) == len(all_columns) - rank(all_columns, field)
    table = []
    for mask in range(1 << m):
        Y = [x for j, x in enumerate(X) if mask >> j & 1]
        table.append(rank(Y, field) + rank(B, field) - rank(Y + B, field))
    assert table[-1] == 3
    return table, max(map(len, relations)), tuple(1 << j for j in range(m))


def scan(order, table, restart, trace=False):
    W, path = 0, []
    while table[W] < table[-1]:
        start = W
        choices = tuple(b for b in order if not b & W) if restart else order
        for width in range(1, len(choices) + 1):
            for block in combinations(choices, width):
                if table[W | sum(block)] > table[W]:
                    W |= sum(block)
                    if trace:
                        path.append((''.join('kabcduvwz'[b.bit_length()-1]
                                             for b in block), table[W]))
                    if restart or table[W] == table[-1]:
                        break
            if W != start:
                if restart or table[W] == table[-1]:
                    break
        assert W != start
        if not restart:
            assert table[W] == table[-1]
    return W, width, path


if __name__ == '__main__':
    for more in (False, True):
        gain, cap, bits = instance(more, 2)
        for prime in (3, 5, 7):
            assert instance(more, prime) == (gain, cap, bits)
        print(f'Fields 2,3,5,7 agree on all {len(gain)} gains, dual cap {cap}.')
        for restart in (True, False):
            W, width, path = scan(bits, gain, restart, True)
            print(f'  restart={restart}: {path}, |W|={W.bit_count()}')
            assert W.bit_count() == (5 if restart else 6)
        results = Counter()
        for order in permutations(bits):
            R, i, _ = scan(order, gain, True)
            S, j, _ = scan(order, gain, False)
            assert gain[R] == gain[S] == gain[-1] and max(i, j) < cap
            assert max(R.bit_count(), S.bit_count()) <= (cap-1) * gain[-1]
            results[(R.bit_count(), S.bit_count(), R == S)] += 1
        assert results.total() == factorial(len(bits)) and results[5, 6, False] > 0
        print('  (restart size, single-pass size, same set) over', results.total(),
              'orders:', sorted(results.items()))
    print('PASS')
