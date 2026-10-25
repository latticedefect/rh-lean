# 28_fcc_neighbours_under_c3.sage  (2026-09-03)
# Re-verifies the computable content of Ch8 §8.1.5 (Lean GaugeGroupFCC.lean): the 12 FCC nearest-neighbour vectors
# (+-1, +-1, 0) and cyclic; the C_3 rotation about [111] (cyclic coordinate permutation) as a permutation of the 12;
# its orbits; the character decomposition of the 12-dim permutation representation into C_3 irreps; the [111]
# components of the 12 vectors; the six vectors perpendicular to [111] and the three-element 120-degree triples
# among them; dim SU(3) = 8 = rank E8; the counts 8 + 3 + 1 = 12 as the chapter states them.  Numbers only.
from sage.all import *
from itertools import product
vecs = []
for s1, s2 in product([1, -1], repeat=2):
    for perm in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        v = [0, 0, 0]; v[perm[0]] = s1; v[perm[1]] = s2; vecs.append(tuple(v))
vecs = sorted(set(vecs)); n = len(vecs)
print("FCC nearest neighbours:", n, vecs)
rot = lambda v: (v[2], v[0], v[1])       # C_3 about [111]
idx = {v: i for i, v in enumerate(vecs)}
perm = Permutation([idx[rot(v)] + 1 for v in vecs])
orbits = perm.cycle_tuples()
print("C_3 permutation cycle type:", perm.cycle_type(), "; number of orbits:", len(orbits))
chi = [n, sum(1 for v in vecs if rot(v) == v), sum(1 for v in vecs if rot(rot(v)) == v)]
print("character of the permutation rep on (e, g, g^2):", chi, " -> multiplicities: trivial", (chi[0] + chi[1] + chi[2])/3, "; each nontrivial", (chi[0] - (chi[1] + chi[2])/2)/3)
d111 = vector(QQ, [1, 1, 1])
comps = sorted(set(vector(QQ, v)*d111 for v in vecs))
print("[111]-components (times sqrt3):", comps, "; counts:", {c: sum(1 for v in vecs if vector(QQ, v)*d111 == c) for c in comps})
perp = [v for v in vecs if vector(QQ, v)*d111 == 0]
print("perpendicular to [111]:", len(perp), perp)
triples = [t for t in Combinations(perp, 3) if all(vector(QQ, a)*vector(QQ, b) == -1 for a, b in Combinations(t, 2))]
print("120-degree triples among them (pairwise inner product -1):", len(triples), triples)
print("dim SU(3) = n_c^2 - 1 =", 3**2 - 1, "; rank E8 =", 8, "; chapter's split 8 + 3 + 1 =", 8 + 3 + 1, "= Z_A")
print("equal-spin Myers-Perry isometry enhancement: U(1)^3 -> U(3) = U(1) x SU(3) (Emparan-Reall 2008; Gibbons-Lu-Page-Pope 2005): dim U(3) =", 9)
