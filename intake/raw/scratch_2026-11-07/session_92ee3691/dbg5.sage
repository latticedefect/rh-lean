# gen_167x15.sage -- data generator for the level 167*15 cascade level and its degeneracy maps to the levels 167*3,
# 167*5 and 167 (FillM8 Part 7).  Run:  sage gen_167x15.sage   (Sage 10.9, no network, no install; writes l167x15.json)
#
# PROPOSAL (filled before the run, 2026-11-06; Tom: "Yes, 167*15"): the Brandt module of the level-15 Eichler order in
# the quaternion algebra ramified at 167, in the supersingular model of gen_m8.sage: classes = Aut(E)-orbits of pairs
# (C3, C5) of cyclic subgroups of orders 3 and 5 at each supersingular j (over GF(167^8)); mass = 12/|Aut(E, C3, C5)|
# (sum = 24 * 83 = 1992); T2 by 2-isogenies carrying both subgroups, written SPARSELY as the 3 targets of each class
# (`nb`); Fricke = Frobenius; the degeneracy maps d3 : (E, C3, C5) -> (E, C3) into the classes of l501.json (recomputed
# over GF(167^4) exactly as gen_501.sage does, and carried to GF(167^8) by the field embedding fixing sqrt(nr)), d5 :
# (E, C3, C5) -> (E, C5) into the classes of l167x5.json (recomputed exactly as gen_167N.sage 5 does) and d1 : -> E.
# Verdict criteria: n = dim BrandtModule(167, 15) = 332; sum mass = 1992; mass-self-adjointness; Fricke an involution
# preserving mass and T2; charpoly(T2) = charpoly(BrandtModule(167, 15).hecke_matrix(2)); the recomputed level-3 and
# level-5 data equal l501.json and l167x5.json; d3, d5, d1 Hecke- and Fricke-compatible, fibre masses 6 m501, 4 m835,
# 24 m167; d1 = deg501 o d3 = deg835 o d5. Nothing here is trusted: every property used in Lean is re-checked by the
# kernel; this file only supplies integers.
import json
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

q = 167
Fq = GF(q); R = PolynomialRing(Fq, 'x'); x = R.gen()
nr = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)
F = GF(q**2, 's', modulus=x**2 - nr)
def coords(e):
    c = [int(t) for t in e.polynomial().list()]; c += [0] * (2 - len(c)); return (int(c[1]), int(c[0]))
P = supersingular_j_polynomial(q).change_ring(F)
roots = set(P.roots(multiplicities=False))
if q % 3 == 2: roots.add(F(0))
if q % 4 == 3: roots.add(F(1728))
js = sorted(roots, key=coords); n1 = len(js); jidx = {j: i for i, j in enumerate(js)}
fr1 = [jidx[j**q] for j in js]

def setup(K):
    sK = K(nr).sqrt()
    def toK(e):
        b, a = coords(e); return K(a) + K(b) * sK
    jK = [toK(j) for j in js]
    E = [EllipticCurve_from_j(j).short_weierstrass_model() for j in jK]
    return sK, jK, {j: i for i, j in enumerate(jK)}, E

# ---- level 3 exactly as gen_501.sage (over GF(q^4)) ----
K4 = GF(q**4, 'u'); sK4, jK4, jKidx4, E4 = setup(K4)
classes3_K4 = []; cidx3_K4 = {}
for i in range(n1):
    for x0 in E4[i].division_polynomial(3).roots(multiplicities=False):
        Pt = E4[i].lift_x(x0); o = frozenset(a(Pt).xy()[0] for a in E4[i].automorphisms())
        if (i, o) not in cidx3_K4:
            cidx3_K4[(i, o)] = len(classes3_K4); classes3_K4.append((i, o))

# ---- the field of level 15 ----
K8 = GF(q**8, 'u'); sK8, jK8, jKidx8, E8 = setup(K8)
phi = next(h for h in Hom(K4, K8) if h(sK4) == sK8)
# the standard models over K8 are those over K4 pushed by phi (same Weierstrass coefficients, as they come from j in F)
assert all(E8[i].a_invariants() == tuple(phi(a) for a in E4[i].a_invariants()) for i in range(n1))
key3 = {(i, frozenset(phi(t) for t in o)): c for c, (i, o) in enumerate(classes3_K4)}

def xs_of(Ec, Pt, N): return frozenset((k * Pt).xy()[0] for k in range(1, (N - 1) // 2 + 1))
def subgroups(i, N):
    xs = E8[i].division_polynomial(N).roots(multiplicities=False); seen = set(); out = []
    for x0 in xs:
        if x0 in seen: continue
        S = xs_of(E8[i], E8[i].lift_x(x0), N); seen |= S; out.append((S, E8[i].lift_x(x0)))
    assert len(out) == N + 1; return out

# ---- level 5 exactly as gen_167N.sage 5 (over GF(q^8)) ----
def orbit5(i, S):
    Pt = E8[i].lift_x(min(S)); return frozenset(xs_of(E8[i], a(Pt), 5) for a in E8[i].automorphisms())
classes5 = []; cidx5 = {}
for i in range(n1):
    xs = E8[i].division_polynomial(5).roots(multiplicities=False); seen = set()
    for x0 in xs:
        if x0 in seen: continue
        S = xs_of(E8[i], E8[i].lift_x(x0), 5); seen |= S
        o = orbit5(i, S)
        if (i, o) not in cidx5:
            cidx5[(i, o)] = len(classes5); classes5.append((i, o))


l5 = json.load(open('l167x5.json'))
def std8(Ecod, Pt):
    i = jKidx8[Ecod.j_invariant()]; return i, Ecod.isomorphism_to(E8[i])(Pt)
B5re = [[0]*len(classes5) for _ in classes5]
for c, (i, o) in enumerate(classes5):
    S = min(o, key=lambda S: min(S)); Pt = E8[i].lift_x(min(S))
    for h in E8[i].isogenies_prime_degree(2):
        k, Q = std8(h.codomain(), h(Pt)); B5re[c][cidx5[(k, orbit5(k, xs_of(E8[k], Q, 5)))]] += 1
print("level-5 B recomputed == l167x5 B:", B5re == l5['B'])
# compare class keys: how does gen_167N define the orbit?  orbit(i,S): Pt = lift_x(min(S)); {subgroup_xs(a(Pt))}
print("n5", len(classes5), len(l5['mass']))
