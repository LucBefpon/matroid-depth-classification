"""Two interface checks. All arithmetic is exact, with no external packages.

B.1 uses an example of variable-length dense input. For A.3, use an exact
small solver to check the release and stopping rule separately from pruning.
Only rank tables are used in the second part.
"""
from collections import Counter
from functools import cache
from itertools import permutations


def prime_of_length(d):
    # p = k * 2^j + 1 with k odd and 0 < k < 2^j. If a^((p-1)/2) = -1,
    # the order of a modulo every prime factor is divisible by 2^j.
    # A composite p would then have no factor <= sqrt(p).
    for w in range(1, min(16, d // 2) + 1):
        j = d - w
        for k in range(2**(w-1) | 1, 2**w, 2):
            p = (k << j) + 1
            assert p.bit_length() == d and p < 2**(2*j) and p % 4 == 1
            for a in range(2, min(12, p)):
                if pow(a, (p-1)//2, p) == p-1:
                    return p, a
    raise AssertionError(d)


def gamma(x):
    digits = bin(x+1)[2:]
    return '0'*(len(digits)-1) + digits


def fields():
    # The norm of a new square root to the preceding field is the negative
    # of the radicand. Since -1 is a square, each new root is a nonsquare.
    # Hence X^d-a is irreducible for d a power of two.
    print("degree, original L, order length b, padded coefficient bits")
    for d in (4, 8, 16, 32, 64, 128, 256, 512):
        p, a = prime_of_length(d)
        poly = [p-a] + [0]*(d-1) + [1]
        # Dense defining polynomial and one 1-by-1 zero matrix.
        residues = poly + [0]*d
        encoded = ''.join(map(gamma, [p, d, 1, 1] + residues))
        width = (p-1).bit_length()
        padded = ''.join(format(x, f'0{width}b') for x in residues)
        assert [int(padded[t:t+width], 2) for t in range(0, len(padded), width)] == residues
        b = (p**d).bit_length()
        L = len(encoded)
        assert d*(d-1) < b <= d*d <= L*L and L <= 12*d
        assert len(padded) <= 6*b
        print(d, L, b, len(padded))


@cache
def bits(m):
    return tuple(1 << i for i in range(m.bit_length()) if m >> i & 1)


@cache
def subsets(m):
    all_subsets = [0]
    for bit in bits(m):
        all_subsets += [u | bit for u in all_subsets]
    return tuple(all_subsets)


def verify(n, rank, cap=None):
    E = (1 << n)-1
    r = tuple(rank(S) for S in range(E+1))
    assert r[0] == 0
    gains = Counter()
    for U in range(E+1):
        for x in bits(E ^ U):
            a = r[U|x] - r[U]
            assert a in (0, 1)
            for y in bits(E ^ U ^ x):
                assert r[U|x|y] - r[U|y] <= a
        # Full witness scan in this particular order. No cap supplied.
        B = E ^ U
        def cut(S):
            return r[S]+r[B]-r[S|B]
        W = 0
        while cut(W) < cut(U):
            Y = min((Y for Y in subsets(U ^ W) if cut(W|Y) > cut(W)),
                    key=lambda Z: (Z.bit_count(), Z))
            gains[Y.bit_count()] += 1
            W |= Y
            if cap:
                assert Y.bit_count() <= cap
        assert cut(U) == cut(W)
        if cap:
            assert W.bit_count() <= cap*cut(U)
    # Effective rank of M/(E-U). Path dictionaries identify every edge by
    # its construction node and index, with the root path first.
    nu = [r[E]-r[E ^ U] for U in range(E+1)]
    opt = {}
    checked = Counter()
    def certify(U, h, paths):
        assert set(paths) == set(bits(U))
        assert max(map(len, paths.values()), default=0) == h
        for S in subsets(U):
            edges = set().union(*(paths[e] for e in bits(S)))
            assert r[(E ^ U) | S]-r[E ^ U] <= len(edges)
            if S == U:
                assert len(edges) == nu[U]
        checked['trees'] += 1
    for U in range(E+1):
        if U.bit_count() <= 1:
            h = nu[U]
            paths = {x: tuple((U, i) for i in range(h)) for x in bits(U)}
        else:
            h, A = min((nu[U]-nu[A]-nu[U^A] + max(opt[A][0], opt[U^A][0]), A)
                       for A in subsets(U) if 0 < A < (U^A))
            B = U ^ A
            stem = tuple((U, i) for i in range(nu[U]-nu[A]-nu[B]))
            paths = {x: stem+path for side in (A,B) for x,path in opt[side][1].items()}
        certify(U, h, paths)
        opt[U] = (h, paths)
        for e in bits(U):
            if nu[U]-nu[U^e] != 1:
                continue
            before, tree = opt[U^e]
            extended = {x: ((U,0),)+p for x,p in tree.items()}
            extended[e] = ((U,0),)
            certify(U, before+1, extended)
            assert before <= h <= before+1
            checked['release pairs'] += 1
    for D in range(E+1):
        if D.bit_count() != r[E] or r[D] != r[E]:
            continue
        for order in permutations(bits(D)):
            checked['basis orders'] += 1
            u = E ^ D
            assert opt[u][0] == 0
            depths = [0]
            for e in order:
                assert nu[u|e] == nu[u]+1
                u |= e
                depths.append(opt[u][0])
            for t in range(r[E]+1):
                fail = next((j for j,h in enumerate(depths) if h>t), None)
                assert (fail is None) == (opt[E][0] <= t)
                if fail is not None:
                    assert depths[fail-1] == t and depths[fail] == t+1
                checked['threshold trials'] += 1
    checked['matroids'] += 1
    return checked, gains


def release():
    total, widths = Counter(), Counter()
    def check(*args):
        count, gains = verify(*args)
        total.update(count)
        widths.update(gains)
    for n in range(9):
        for k in range(n+1):
            # Uniform matroids. The elementary dependence generators have
            # size k+1 (or none for a free matroid).
            check(n, lambda S: min(S.bit_count(), k), k+1)
    check(8, lambda S: (S & 31).bit_count(), 1)  # loops and coloops
    check(8, lambda S: bool(S & 7) + bool(S & 56) + bool(S & 64), 2)
    # A rank-four table with five exceptional quadruples, tested on its
    # own axioms. No representation is needed for correctness.
    a, b, c, d = 3, 12, 48, 192
    exceptional = {a|b, a|c, a|d, b|c, b|d}
    check(8, lambda S: min(S.bit_count(), 4) - int(S in exceptional))
    assert 7 in widths and len(widths) == 7
    print("Basis release", dict(total))
    print("Greedy gain sizes", sorted(widths.items()))


if __name__ == '__main__':
    fields()
    release()
    print('PASS')
