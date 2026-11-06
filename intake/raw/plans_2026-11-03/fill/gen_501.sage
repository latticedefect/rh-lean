# gen_501.sage -- data generator for the level 167*3 cascade level and the degeneracy map 167 <- 501 (FillM8 Part 5).
# Run:  sage gen_501.sage   (Sage 10.9, no network, no install; writes l501.json next to this file)
#
# PROPOSAL (filled before the run, 2026-11-06; Tom: "Yes, 167*3"): the Brandt module of the level-3 Eichler order in the
# quaternion algebra ramified at 167 is the free module on the iso classes of pairs (E, C), E supersingular over
# GF(167^2)-bar, C a cyclic subgroup of order 3 (Deuring). Build it in the supersingular model of gen_m8.sage, with the same
# field and the same j ordering, so that the level-167 indices are exactly FillM8's c167:
#   classes   = Aut(E)-orbits of the 4 subgroups C at each supersingular j (points over GF(167^4), where all 2- and
#               3-torsion is rational);  mass = 12/|Aut(E, C)| (so sum mass = 4 * 83 = 332);
#   T2        = B[c][c'] = number of 2-isogenies phi: E -> E' with (E', phi(C)) in class c';
#   Fricke    = Frobenius (E, C) -> (E^(167), C^(167));
#   deg       = the degeneracy map a: (E, C) -> E  (into the level-167 classes).
# Verdict criteria: n = 56 (= dim BrandtModule(167, 3)); sum mass = 332; row sums 3; mass-self-adjointness; Fricke an
# involution preserving mass and B; charpoly(B) = charpoly(BrandtModule(167, 3).hecke_matrix(2)); the level-167 T2
# computed by isogenies equals c167's B; a is Hecke-compatible (the a-images of the neighbours of c are the neighbours of
# a(c), with multiplicity) and Fricke-compatible. Nothing here is trusted: every property used in Lean is re-checked by the
# kernel; this file only supplies integers.
import json
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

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

K = GF(q**4, 'u'); sK = K(nr).sqrt()
def toK(e):
    b, a = coords(e); return K(a) + K(b) * sK
jK = [toK(j) for j in js]; jKidx = {j: i for i, j in enumerate(jK)}
E = [EllipticCurve_from_j(j).short_weierstrass_model() for j in jK]        # standard model at each j

def standardize(Ecod, Pt):
    """(curve, point) -> (j index, x-coordinate of the image of Pt in the standard model)."""
    i = jKidx[Ecod.j_invariant()]
    iso = Ecod.isomorphism_to(E[i])
    return i, iso(Pt).xy()[0]

def subgroups(i):
    """The 4 subgroups of order 3 of E[i], as x-coordinates of a generator."""
    xs = E[i].division_polynomial(3).roots(multiplicities=False)
    assert len(xs) == 4, (i, xs)
    return xs

def orbit(i, x0):
    Pt = E[i].lift_x(x0)
    return frozenset(a(Pt).xy()[0] for a in E[i].automorphisms())

classes = []; cidx = {}
for i in range(n1):
    for x0 in subgroups(i):
        o = orbit(i, x0)
        if (i, o) not in cidx:
            cidx[(i, o)] = len(classes); classes.append((i, o))
n3 = len(classes)
def cls(i, xx): return cidx[(i, orbit(i, xx))]

def rep(c):
    i, o = classes[c]; return i, min(o)

# mass 12/|Aut(E, C)| = 12 * |orbit| / |Aut(E)|
mass = [12 * len(classes[c][1]) // len(E[classes[c][0]].automorphisms()) for c in range(n3)]

# T2 at level 501 and at level 167, by 2-isogenies
B3 = [[0] * n3 for _ in range(n3)]
for c in range(n3):
    i, x0 = rep(c); Pt = E[i].lift_x(x0)
    isos = E[i].isogenies_prime_degree(2)
    assert len(isos) == 3, (c, len(isos))
    for phi in isos:
        k, xx = standardize(phi.codomain(), phi(Pt))
        B3[c][cls(k, xx)] += 1
B1 = [[0] * n1 for _ in range(n1)]
for i in range(n1):
    for phi in E[i].isogenies_prime_degree(2):
        B1[i][jKidx[phi.codomain().j_invariant()]] += 1

# Frobenius (Fricke at 167)
def frob_curve(Ec): return EllipticCurve(K, [a**q for a in Ec.a_invariants()])
fr3 = []
for c in range(n3):
    i, x0 = rep(c); Pt = E[i].lift_x(x0)
    Ep = frob_curve(E[i]); Pp = Ep(Pt.xy()[0]**q, Pt.xy()[1]**q)
    k, xx = standardize(Ep, Pp); fr3.append(cls(k, xx))
fr1 = [jidx[j**q] for j in js]
deg = [classes[c][0] for c in range(n3)]

# --- verdict checks ---
mass1 = [3 if j == F(1728) else (2 if j == F(0) else 6) for j in js]
import json as _j
m8 = {e['q']: e for e in _j.load(open('m8_levels.json'))}[167]
assert m8['B'] == B1 and m8['mass'] == mass1 and m8['fr'] == fr1, "level-167 data differs from c167"
assert n3 == BrandtModule(167, 3).dimension() == 56, n3
assert sum(mass) == 4 * sum(mass1) == 332, sum(mass)
assert all(sum(r) == 3 for r in B3)
assert all(mass[a] * B3[a][b] == mass[b] * B3[b][a] for a in range(n3) for b in range(n3))
assert all(fr3[fr3[c]] == c and mass[fr3[c]] == mass[c] for c in range(n3))
assert all(B3[fr3[a]][fr3[b]] == B3[a][b] for a in range(n3) for b in range(n3))
assert matrix(ZZ, B3).charpoly() == BrandtModule(167, 3).hecke_matrix(2).charpoly(), "charpoly mismatch"
# a is Hecke-compatible: sum over c' of B3[c][c'] [deg c' = j] = B1[deg c][j]
assert all(sum(B3[c][d] for d in range(n3) if deg[d] == j) == B1[deg[c]][j] for c in range(n3) for j in range(n1))
assert all(deg[fr3[c]] == fr1[deg[c]] for c in range(n3))
# fibre masses: sum of masses over a(c) = j is 4 * mass1[j]
assert all(sum(mass[c] for c in range(n3) if deg[c] == j) == 4 * mass1[j] for j in range(n1))
print("level 501: n =", n3, " sum mass =", sum(mass), " charpoly =", matrix(ZZ, B3).charpoly().factor())
json.dump(dict(B=B3, mass=mass, fr=fr3, deg=deg, B1=B1, mass1=mass1, fr1=fr1), open('l501.json', 'w'), default=int)
