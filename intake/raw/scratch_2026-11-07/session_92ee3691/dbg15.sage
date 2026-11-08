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

# ---- level 15 ----
def key15(i, P3, P5):
    """Aut-orbit of the pair of subgroups <P3>, <P5> at E8[i]."""
    return frozenset((xs_of(E8[i], a(P3), 3), xs_of(E8[i], a(P5), 5)) for a in E8[i].automorphisms())
classes = []; cidx = {}; reps = []
for i in range(n1):
    for S3, P3 in subgroups(i, 3):
        for S5, P5 in subgroups(i, 5):
            k = (i, key15(i, P3, P5))
            if k not in cidx:
                cidx[k] = len(classes); classes.append(k); reps.append((i, P3, P5))
n15 = len(classes)
def std(Ecod, Pt):
    i = jKidx8[Ecod.j_invariant()]; return i, Ecod.isomorphism_to(E8[i])(Pt)
def cls15(Ecod, Q3, Q5):
    i, A = std(Ecod, Q3); _, Bp = std(Ecod, Q5); return cidx[(i, key15(i, A, Bp))]
def cls3(i, P3):   # the level-3 class of (E8[i], <P3>), in l501.json's indexing
    return key3[(i, frozenset(a(P3).xy()[0] for a in E8[i].automorphisms()))]
def cls5(i, P5):
    return cidx5[(i, orbit5(i, xs_of(E8[i], P5, 5)))]

mass = [12 * len(classes[c][1]) // len(E8[classes[c][0]].automorphisms()) for c in range(n15)]
nb = []
for c in range(n15):
    i, P3, P5 = reps[c]; isos = E8[i].isogenies_prime_degree(2); assert len(isos) == 3
    nb.append(sorted(cls15(h.codomain(), h(P3), h(P5)) for h in isos))
def frob_curve(Ec): return EllipticCurve(K8, [a**q for a in Ec.a_invariants()])
def frobP(Ep, Pt): return Ep(Pt.xy()[0]**q, Pt.xy()[1]**q)
fr = []
for c in range(n15):
    i, P3, P5 = reps[c]; Ep = frob_curve(E8[i]); fr.append(cls15(Ep, frobP(Ep, P3), frobP(Ep, P5)))
d1 = [classes[c][0] for c in range(n15)]
d3 = [cls3(reps[c][0], reps[c][1]) for c in range(n15)]
d5 = [cls5(reps[c][0], reps[c][2]) for c in range(n15)]

# ---- verdict checks ----
l3 = json.load(open('l501.json')); l5 = json.load(open('l167x5.json'))
assert len(classes3_K4) == len(l3['mass']) and [c[0] for c in classes3_K4] == l3['deg'], "level-3 recomputation differs"
assert [c[0] for c in classes5] == l5['deg'] and len(classes5) == len(l5['mass']), "level-5 recomputation differs"
B15 = [[0] * n15 for _ in range(n15)]
for c in range(n15):
    for t in nb[c]: B15[c][t] += 1
assert n15 == BrandtModule(167, 15).dimension() == 332, n15
assert sum(mass) == 24 * 83, sum(mass)
assert all(mass[a] * B15[a][b] == mass[b] * B15[b][a] for a in range(n15) for b in range(n15))
assert all(fr[fr[c]] == c and mass[fr[c]] == mass[c] for c in range(n15))
assert all(B15[fr[a]][fr[b]] == B15[a][b] for a in range(n15) for b in range(n15))
assert matrix(ZZ, B15).charpoly() == BrandtModule(167, 15).hecke_matrix(2).charpoly(), "charpoly mismatch"

import collections
for (nm, d, L, psi) in [("d3", d3, l3, 6), ("d5", d5, l5, 4)]:
    nL = len(L['mass'])
    bad = [(c, j) for c in range(n15) for j in range(nL) if sum(B15[c][e] for e in range(n15) if d[e] == j) != L['B'][d[c]][j]]
    print(nm, "hecke mismatches:", len(bad), "of", n15*nL,
          " fricke ok:", all(d[fr[c]] == L['fr'][d[c]] for c in range(n15)),
          " fib mass ok:", all(sum(mass[c] for c in range(n15) if d[c] == j) == psi * L['mass'][j] for j in range(nL)),
          " d1 ok:", all(L['deg'][d[c]] == d1[c] for c in range(n15)))
B3re = [[0]*len(l3['mass']) for _ in l3['mass']]
for c, (i, o) in enumerate(classes3_K4):
    P3 = E8[i].lift_x(phi(min(o)))
    for h in E8[i].isogenies_prime_degree(2):
        k, Q = std(h.codomain(), h(P3)); B3re[c][cls3(k, Q)] += 1
print("level-3 B recomputed over K8 == l501 B:", B3re == l3['B'])
