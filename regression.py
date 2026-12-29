"""Small independent checks. Coordinates are stored least significant first."""
from itertools import permutations, product

def pivots(xs, order):
    rows = [[sum(1 << j for j, s in enumerate(order) if x & s == s), 1 << i]
            for i, x in enumerate(xs)]
    for i in range(len(xs)):
        k = min(range(i, len(xs)), key=lambda j: (rows[j][0] & -rows[j][0]))
        rows[i], rows[k] = rows[k], rows[i]
        a, b = rows[i]
        assert a
        for j in range(i + 1, len(xs)):
            if rows[j][0] & (a & -a):
                rows[j][0] ^= a
                rows[j][1] ^= b
    return [(order[(v & -v).bit_length()-1], r) for v, r in rows]

def match(rows, cols):
    # Find a permutation of the rows supported by the pairing matrix.
    return next(p for p in permutations(rows)
                if all((r & c).bit_count() % 2 for (_, r), c in zip(p, cols)))

def check(fibres, orders):
    parity, left, right = orders
    ps = match(pivots(fibres, parity), [1 << i for i in range(len(fibres))])
    assert len({s for s, _ in ps}) == len(ps)
    for (s, _), xs in zip(ps, fibres.values()):
        a, b = pivots(xs, left), pivots(xs, right)
        for (t, _), (u, _) in zip(match(a, [v for _, v in b]), b):
            tails = [o[o.index(k):] for o, k in zip(orders, (s, t, u))]
            assert any(not ((i & j) | (j & k) | (i & k)) for i,j,k in product(*tails))
            if parity == left == right:
                assert s.bit_count()+t.bit_count()+u.bit_count() <= n

for n in range(3):
    pts = list(product(range(4), repeat=n))
    forbidden = {sum(1 << i for i in (a,b,c)) for a,b,c in permutations(range(len(pts)),3)
                 if a < b and all((x+y-2*z) % 4 == 0 for x,y,z in zip(pts[a],pts[b],pts[c]))}
    deg = sorted(range(1 << n), key=int.bit_count)
    total = biggest = 0
    for mask in range(1 << len(pts)):
        if any(mask & w == w for w in forbidden):
            continue
        f = {}
        for i, v in enumerate(pts):
            if (mask >> i) & 1:
                lo, hi = [sum(((x >> d) & 1) << j for j,x in enumerate(v)) for d in (0,1)]
                f.setdefault(lo, []).append(hi)
        check(f, (deg,deg,deg))
        check(f, (deg[::-1],deg[1:]+deg[:1],deg))
        total += 1
        biggest = max(biggest,mask.bit_count())
    print(f'n={n}: free subsets={total}, maximum={biggest}, both pivot checks passed')
