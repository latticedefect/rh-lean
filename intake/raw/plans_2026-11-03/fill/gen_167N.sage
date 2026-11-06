# gen_167N.sage -- data generator for the level 167*N cascade levels (N prime, N != 2, 167) and the degeneracy map
# 167 <- 167*N (FillM8 Part 6).  Run:  sage gen_167N.sage N   (Sage 10.9, no network, no install; writes l167x<N>.json)
#
# PROPOSAL (filled before the run, 2026-11-06; Tom: "Yes, 167*5"): as gen_501.sage, for a general prime N: the Brandt
# module of the level-N Eichler order in the quaternion algebra ramified at 167, in the supersingular model of gen_m8.sage
# (same field, same j order, so the level-167 indices are FillM8's c167): classes = Aut(E)-orbits of the N + 1 cyclic
# subgroups C of order N at each supersingular j, computed over GF(167^8) (there all 2-, 3- and 5-torsion is rational:
# 167^4 = 1 mod 5 and mod 3); mass = 12/|Aut(E, C)| (sum = (N + 1) * 83); T2 by 2-isogenies carrying C; Fricke =
# Frobenius; deg = (E, C) -> E. Verdict criteria: n = dim BrandtModule(167, N); sum mass = (N + 1) * 83; row sums 3;
# mass-self-adjointness; Fricke an involution preserving mass and B; charpoly(B) = charpoly(BrandtModule(167, N)
# .hecke_matrix(2)); the level-167 T2 by isogenies = c167's B; deg Hecke- and Fricke-compatible; fibre masses (N + 1) m.
# Nothing here is trusted: every property used in Lean is re-checked by the kernel; this file only supplies integers.
import json, sys
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

N = int(sys.argv[1]); assert N in Primes() and N not in (2, 167)
q = 167
Fq = GF(q); R = PolynomialRing(Fq, 'x'); x = R.gen()
nr = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)
F = GF(q**2, 's', modulus=x**2 - nr); s = F.gen()
def coords(e):
    c = [int(t) for t in e.polynomial().list()]; c += [0] * (2 - len(c)); return (int(c[1]), int(c[0]))
P = supersingular_j_polynomial(q).change_ring(F)
roots = set(P.roots(multiplicities=False))
if q % 3 == 2: roots.add(F(0))
if q % 4 == 3: roots.add(F(1728))
js = sorted(roots, key=coords); n1 = len(js); jidx = {j: i for i, j in enumerate(js)}

K = GF(q**8, 'u'); sK = K(nr).sqrt()
def toK(e):
    b, a = coords(e); return K(a) + K(b) * sK
jK = [toK(j) for j in js]; jKidx = {j: i for i, j in enumerate(jK)}
E = [EllipticCurve_from_j(j).short_weierstrass_model() for j in jK]

def standardize(Ecod, Pt):
    i = jKidx[Ecod.j_invariant()]
    return i, Ecod.isomorphism_to(E[i])(Pt)

def subgroup_xs(Ec, Pt):
    """The x-coordinates of the nonzero points of <Pt> (order N)."""
    return frozenset((k * Pt).xy()[0] for k in range(1, (N - 1) // 2 + 1))

def subgroups(i):
    xs = E[i].division_polynomial(N).roots(multiplicities=False)
    assert len(xs) == (N * N - 1) // 2, (i, len(xs))
    seen = set(); out = []
    for x0 in xs:
        if x0 in seen: continue
        S = subgroup_xs(E[i], E[i].lift_x(x0)); seen |= S; out.append(S)
    assert len(out) == N + 1, (i, len(out))
    return out

def orbit(i, S):
    Pt = E[i].lift_x(min(S))
    return frozenset(subgroup_xs(E[i], a(Pt)) for a in E[i].automorphisms())

classes = []; cidx = {}
for i in range(n1):
    for S in subgroups(i):
        o = orbit(i, S)
        if (i, o) not in cidx:
            cidx[(i, o)] = len(classes); classes.append((i, o))
nN = len(classes)
def cls_of(i, Pt): return cidx[(i, orbit(i, subgroup_xs(E[i], Pt)))]
def rep(c):
    i, o = classes[c]; S = min(o, key=lambda S: min(S)); return i, E[i].lift_x(min(S))

mass = [12 * len(classes[c][1]) // len(E[classes[c][0]].automorphisms()) for c in range(nN)]

BN = [[0] * nN for _ in range(nN)]
for c in range(nN):
    i, Pt = rep(c)
    isos = E[i].isogenies_prime_degree(2); assert len(isos) == 3
    for phi in isos:
        k, Q = standardize(phi.codomain(), phi(Pt))
        BN[c][cls_of(k, Q)] += 1
B1 = [[0] * n1 for _ in range(n1)]
for i in range(n1):
    for phi in E[i].isogenies_prime_degree(2):
        B1[i][jKidx[phi.codomain().j_invariant()]] += 1

def frob_curve(Ec): return EllipticCurve(K, [a**q for a in Ec.a_invariants()])
frN = []
for c in range(nN):
    i, Pt = rep(c)
    Ep = frob_curve(E[i]); Pp = Ep(Pt.xy()[0]**q, Pt.xy()[1]**q)
    k, Q = standardize(Ep, Pp); frN.append(cls_of(k, Q))
fr1 = [jidx[j**q] for j in js]
deg = [classes[c][0] for c in range(nN)]

mass1 = [3 if j == F(1728) else (2 if j == F(0) else 6) for j in js]
m8 = {e['q']: e for e in json.load(open('m8_levels.json'))}[167]
assert m8['B'] == B1 and m8['mass'] == mass1 and m8['fr'] == fr1, "level-167 data differs from c167"
assert nN == BrandtModule(167, N).dimension(), (nN, BrandtModule(167, N).dimension())
assert sum(mass) == (N + 1) * sum(mass1), sum(mass)
assert all(sum(r) == 3 for r in BN)
assert all(mass[a] * BN[a][b] == mass[b] * BN[b][a] for a in range(nN) for b in range(nN))
assert all(frN[frN[c]] == c and mass[frN[c]] == mass[c] for c in range(nN))
assert all(BN[frN[a]][frN[b]] == BN[a][b] for a in range(nN) for b in range(nN))
assert matrix(ZZ, BN).charpoly() == BrandtModule(167, N).hecke_matrix(2).charpoly(), "charpoly mismatch"
assert all(sum(BN[c][d] for d in range(nN) if deg[d] == j) == B1[deg[c]][j] for c in range(nN) for j in range(n1))
assert all(deg[frN[c]] == fr1[deg[c]] for c in range(nN))
assert all(sum(mass[c] for c in range(nN) if deg[c] == j) == (N + 1) * mass1[j] for j in range(n1))
print("level 167 *", N, ": n =", nN, " sum mass =", sum(mass), " masses", sorted(set(mass)),
      " charpoly =", matrix(ZZ, BN).charpoly().factor())
json.dump(dict(N=N, B=BN, mass=mass, fr=frN, deg=deg), open('l167x%d.json' % N, 'w'), default=int)
