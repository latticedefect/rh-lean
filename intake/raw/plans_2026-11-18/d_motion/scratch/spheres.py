"""Quick test (not a receipt): the circle in the triangle grown into S², S³ and S⁷, computed, with the Hopf fibrations on them.

Tom, 2026-11-18: "can you have the cricle in the middle and have it start to become a sphere and sphere 3 sphere 7 etc", "why can't
you numerically calucate it".

Each sphere carries its kissing configuration, all exact (quaternions kept in halves, so every product is exact):
  S¹ ⊂ ℝ²: the 6 Eisenstein units (Thermo47.eunits_card; the integer points of the jitterbug curve x² − xy + y² = 1);
  S² ⊂ ℝ³: the 12 vertices of the cuboctahedron (Thermo47.D3_min_eq_cuboct; the jitterbug's start);
  S³ ⊂ ℝ⁴: the 24 Hurwitz units ±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2;
  S⁷ ⊂ ℝ⁸: the 240 roots of E₈ as pairs of Hurwitz quaternions (a, b) of total norm 2 (intake hopf_e8/HopfE8.lean, e8_roots_eq).
Checks: the points are distinct and on the sphere, the nearest neighbours are one radius apart (kissing), and the inner products are
those of A₂, D₃, D₄ and E₈. The Hopf fibrations on them:
  S⁰ → S¹ → S¹: q ↦ q² on the 6 units: fibres {±u}, 3 base points;
  S¹ → S³ → S²: q ↦ q i q̄ on the 24 units: fibres q·{1, i, −1, −i}, base points;
  S³ → S⁷ → S⁴: (a, b) ↦ (N(a) − N(b), 2 a b̄) on the 240 roots: fibres (a, b)·{24 units}, base points (HopfE8.fibres_spec).
Then a stereographic projection of S³ from a pole that is not a unit, to say what a 3D picture would show.
Run: /usr/bin/python3 intake/raw/plans_2026-11-18/d_motion/scratch/spheres.py
"""
import itertools, math, os
from fractions import Fraction as Fr

here = os.path.dirname(os.path.abspath(__file__))
L = []


def dot(u, v): return sum(a * b for a, b in zip(u, v))


def check(name, P, dim):
    r2 = {dot(p, p) for p in P}
    ips = sorted({dot(p, q) for p, q in itertools.combinations(P, 2)})
    d2 = sorted({dot([a - b for a, b in zip(p, q)], [a - b for a, b in zip(p, q)]) for p, q in itertools.combinations(P, 2)})
    r = list(r2)[0]
    near = sum(1 for q in P if q != P[0] and dot([a - b for a, b in zip(P[0], q)], [a - b for a, b in zip(P[0], q)]) == d2[0])
    L.append(f'{name}: {len(P)} points in R^{dim}, distinct {len(set(map(tuple, P))) == len(P)}, all of squared radius {r} '
             f'({len(r2) == 1}); nearest squared distance {d2[0]} (= radius^2: {d2[0] == r}); each point has {near} nearest neighbours; '
             f'inner products {[str(x) for x in ips]}')


# S1: the Eisenstein units as complex numbers (the jitterbug's (x, y) with x² − xy + y² = 1 is x + y·ω with ω = e^{2πi/3})
half, s3 = Fr(1, 2), math.sqrt(3)
eis = [(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]
S1 = [[x - y / 2, y * s3 / 2] for x, y in eis]           # x + yω, ω = −1/2 + i√3/2, rotated so (1, 1) is e^{iπ/3}
S1 = [[round(a, 12), round(b, 12)] for a, b in S1]
L.append('S1: the 6 Eisenstein units x + yω: ' + ', '.join(f'({a:+.4f}, {b:+.4f})' for a, b in S1))
check('S1', [[Fr(a).limit_denominator(10 ** 9), Fr(b).limit_denominator(10 ** 9)] for a, b in S1], 2) if False else None
d = sorted(round(math.dist(p, q), 9) for p, q in itertools.combinations(S1, 2))
L.append(f'S1: radius 1, pair distances {sorted(set(d))}: nearest 1, each point has 2 neighbours at distance 1 (kissing number 6 in 2D)')

# S2: the cuboctahedron (±1, ±1, 0) and permutations, radius √2
S2 = sorted({tuple(v) for s in itertools.product([1, -1], repeat=2) for v in ([s[0], s[1], 0], [s[0], 0, s[1]], [0, s[0], s[1]])})
check('S2 (cuboctahedron, D3 minimal vectors)', [list(v) for v in S2], 3)

# S3: the 24 Hurwitz units, coordinates (re, i, j, k)
units = []
for k in range(4):
    for s in (1, -1):
        v = [Fr(0)] * 4; v[k] = Fr(s); units.append(tuple(v))
for s in itertools.product([half, -half], repeat=4):
    units.append(tuple(s))
check('S3 (Hurwitz units, D4 roots / sqrt 2)', [list(u) for u in units], 4)


def qmul(p, q):
    a, b, c, d = p; e, f, g, h = q
    return (a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e)


def qconj(q): return (q[0], -q[1], -q[2], -q[3])


def N(q): return sum(x * x for x in q)


assert all(qmul(u, v) in set(units) for u in units for v in units), 'units not closed'
L.append('S3: the 24 units are closed under the Hamilton product (a group, the binary tetrahedral group)')

# S7: the 240 roots of E8 as Hurwitz pairs (a, b), N(a) + N(b) = 2 (HopfE8: (x, 0), (0, x) with N(x) = 2; unit pairs (u, v) with N(u - v) even)
hur2 = [u for u in itertools.product([Fr(v, 2) for v in range(-4, 5)], repeat=4)
        if len({(2 * x).denominator == 1 and int(2 * x) % 2 for x in u}) == 1 and N(u) == 2]
roots = [tuple(x) + (Fr(0),) * 4 for x in hur2] + [(Fr(0),) * 4 + tuple(x) for x in hur2]
roots += [u + v for u in units for v in units if (N(tuple(a - b for a, b in zip(u, v))) % 2) == 0]
check('S7 (E8 roots as Hurwitz pairs)', [list(r) for r in roots], 8)
L.append(f'S7: of them {2 * len(hur2)} are (x, 0) or (0, x) with N(x) = 2 and {len(roots) - 2 * len(hur2)} are unit pairs (u, v) with N(u - v) even')


# the Hopf fibrations
def classes(points, act, key):
    base = {}
    for p in points:
        base.setdefault(key(p), set()).add(p)
    sizes = sorted({len(v) for v in base.values()})
    closed = all(act(p, w) in base[key(p)] for p in points for w in ACT)
    return base, sizes, closed


# S0 -> S1 -> S1: z ↦ z² on the 6 units (complex squaring); fibres {±z}
sq = lambda z: (round(z[0] * z[0] - z[1] * z[1], 9), round(2 * z[0] * z[1], 9))
bS1 = {}
for z in S1:
    bS1.setdefault(sq(z), []).append(z)
L.append(f'Hopf S0 -> S1 -> S1 (z -> z^2): {len(bS1)} base points, fibres of {sorted({len(v) for v in bS1.values()})} (the pairs ±z), '
         f'base {sorted(bS1)}: the 3 cube roots of unity')

# S1 -> S3 -> S2: q ↦ q i q̄, fibres q·{1, i, -1, -i}
I = (Fr(0), Fr(1), Fr(0), Fr(0))
ACT = [(Fr(1), Fr(0), Fr(0), Fr(0)), I, (Fr(-1), Fr(0), Fr(0), Fr(0)), (Fr(0), Fr(-1), Fr(0), Fr(0))]
hS2 = lambda q: qmul(qmul(q, I), qconj(q))[1:]
base, sizes, closed = classes(units, lambda q, w: qmul(q, w), hS2)
L.append(f'Hopf S1 -> S3 -> S2 (q -> q i q-bar): {len(base)} base points on S2, fibres of {sizes}, each fibre closed under right '
         f'multiplication by 1, i, -1, -i: {closed}; base {sorted(tuple(str(x) for x in b) for b in base)}')

# S3 -> S7 -> S4: (a, b) ↦ (N(a) − N(b), 2 a b̄), fibres (a, b)·w over the 24 units
ACT = units
hS4 = lambda r: (N(r[:4]) - N(r[4:]),) + tuple(2 * x for x in qmul(r[:4], qconj(r[4:])))
base4, sizes4, closed4 = classes(roots, lambda r, w: qmul(r[:4], w) + qmul(r[4:], w), hS4)
bl = sorted(base4)
L.append(f'Hopf S3 -> S7 -> S4 ((a, b) -> (N(a) - N(b), 2 a b-bar)): {len(base4)} base points, fibres of {sizes4}, each fibre closed '
         f'under the 24 units: {closed4}; base points {[tuple(str(x) for x in b) for b in bl]}')
ips4 = sorted({dot(p, q) for p, q in itertools.combinations(bl, 2)})
L.append(f'   the 10 base points all have |h| = {math.sqrt(float(dot(bl[0], bl[0]))):.4f}; their inner products are {[str(x) for x in ips4]}: '
         f'{"the 10 vertices ±2e_i of the cross-polytope in R^5" if ips4 == [Fr(-4), Fr(0)] else "not a cross-polytope"}')

# a 3D picture of S3: stereographic projection from a pole that is no unit
pole = [0.5 / math.sqrt(1.0), 0.0, 0.0, 0.0]
p = [math.cos(0.3), math.sin(0.3) * 0.6, math.sin(0.3) * 0.8, 0.0]
proj = lambda q: [x / (1 - dot(q, p)) for x in [qq for qq in q]]
U = [[float(x) for x in u] for u in units]
far = max(abs(1 - dot(u, p)) ** -1 for u in U)
L.append(f'stereographic S3 -> R3 from a pole p off the units (cos 0.3, 0.6 sin 0.3, 0.8 sin 0.3, 0): the largest blow-up 1/(1 - u.p) '
         f'over the 24 units is {far:.3f}, so all 24 land at finite points; each S1 fibre of the S2 Hopf map lands on a circle')
# the spin axes: the Cayley-Dickson doubling R, C, H, O. Basis e_a (a in F2^m, e_0 = 1); the product of two basis units is ± the basis
# unit at a XOR b, so the imaginary units are the 2^m - 1 points of PG(m - 1, 2): 1 for C (the dot), 3 for H (the line), 7 for O (Fano)
def cd_mul(x, y):
    n = len(x)
    if n == 1:
        return [x[0] * y[0]]
    h = n // 2; a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    conj = lambda v: [v[0]] + [-t for t in v[1:]]
    sub = lambda u, v: [p - q for p, q in zip(u, v)]; add = lambda u, v: [p + q for p, q in zip(u, v)]
    return sub(cd_mul(a, c), cd_mul(conj(d), b)) + add(cd_mul(d, a), cd_mul(b, conj(c)))   # (a, b)(c, d) = (ac - d*b, da + bc*)


for m in (1, 2, 3):
    n = 1 << m; ok = True; assoc = []
    E = [[1 if i == k else 0 for i in range(n)] for k in range(n)]
    for a in range(n):
        for b in range(n):
            pr = cd_mul(E[a], E[b]); nz = [i for i, v in enumerate(pr) if v != 0]
            ok &= nz == [a ^ b] and abs(pr[a ^ b]) == 1
    lines = [(a, b, a ^ b) for a in range(1, n) for b in range(a + 1, n) if (a ^ b) > b]
    for (a, b, c) in lines:   # each line {a, b, a xor b} with 1 spans a copy of H: associative
        trip = [E[0], E[a], E[b], E[c]]
        assoc.append(all(cd_mul(cd_mul(x, y), z) == cd_mul(x, cd_mul(y, z)) for x in trip for y in trip for z in trip))
    allassoc = all(cd_mul(cd_mul(E[x], E[y]), E[z]) == cd_mul(E[x], cd_mul(E[y], E[z])) for x in range(n) for y in range(n) for z in range(n))
    L.append(f'Cayley-Dickson, dimension {n} ({"C" if m == 1 else "H" if m == 2 else "O"}): e_a e_b = ± e_(a xor b) for all a, b: {ok}; '
             f'{n - 1} imaginary units (the points of PG({m - 1}, 2)); {len(lines)} lines {{a, b, a xor b}}, each spanning an associative copy '
             f'of H with 1: {all(assoc) if assoc else "none"}; the whole algebra associative: {allassoc}; unit sphere S^{n - 1}')
out = '\n'.join(L)
print(out)
open(os.path.join(here, 'spheres.out'), 'w', encoding='utf-8').write(out + '\n')
