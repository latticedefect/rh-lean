"""Exact vertex, spectral, and Clifford controls for Chapter 4 FC-01; 2026-09-09."""

from sage.all import *
from sage.env import SAGE_VERSION
import json
from pathlib import Path

claims = [
    {"id": "FC-01a", "hypothesis": "The loop-bearing and enhanced-automorphism vertex sets coincide.",
     "test": "Compare nonzero diagonal support with monodromy weight greater than one."},
    {"id": "FC-01b", "hypothesis": "The four-vertex chiral coordinate subspace and its complement are invariant under B2.",
     "test": "Compute both off-diagonal blocks and the commutator with its coordinate projector."},
    {"id": "FC-01c", "hypothesis": "The spectral factors give invariant subspaces of dimensions 1, 2, 12.",
     "test": "Factor the exact characteristic polynomial and compute polynomial-kernel dimensions."},
    {"id": "FC-01d", "hypothesis": "The explicit Chapter 10 Pauli-tensor matrices satisfy the Clifford and chirality relations.",
     "test": "Verify all relations exactly over QQ(i); this does not test a full 15-dimensional action."},
]
module = BrandtModule(167)
B = module.hecke_matrix(2).change_ring(QQ)
n = B.nrows()
Id = identity_matrix(QQ, n)
weights = list(module.monodromy_weights())
loops = [i for i in range(n) if B[i, i] != 0]
enhanced = [i for i in range(n) if weights[i] > 1]
A = (B-B.transpose())/2
chiral = [i for i in range(n) if any(A[i,j] != 0 for j in range(n))]
rest = [i for i in range(n) if i not in chiral]
P = diagonal_matrix(QQ, [int(i in chiral) for i in range(n)])
cross = [[int(i), int(j), int(B[i,j])] for i in chiral for j in rest if B[i,j] != 0]
reverse = [[int(i), int(j), int(B[i,j])] for i in rest for j in chiral if B[i,j] != 0]
assert all(sum(row) == 3 for row in B.rows())
assert all(B[i,j]*weights[j] == B[j,i]*weights[i] for i in range(n) for j in range(n))
assert loops == [0, 12, 14] and enhanced == [0, 11] and chiral == [0, 1, 2, 11]
assert [B[i,i] for i in loops] == [1, 2, 1]

factors = list(B.charpoly().factor())
spectral = [{"factor": str(f), "degree": int(f.degree()), "multiplicity": int(e),
             "kernel_dimension": int(f(B).right_kernel().dimension())} for f, e in factors]
assert sorted(row["kernel_dimension"] for row in spectral) == [1, 2, 12]
assert all(row["multiplicity"] == 1 for row in spectral)

K = QuadraticField(-1, 'ii')
ii = K.gen()
sx = matrix(K, [[0,1],[1,0]])
sy = matrix(K, [[0,-ii],[ii,0]])
sz = diagonal_matrix(K, [1,-1])
I2 = identity_matrix(K,2)
I4 = identity_matrix(K,4)
gammas = [sx.tensor_product(I2)] + [(ii*sy).tensor_product(s) for s in (sx,sy,sz)]
g5 = sz.tensor_product(I2)
signature = [1,-1,-1,-1]
clifford = [gammas[i]*gammas[j]+gammas[j]*gammas[i] ==
            (2*signature[i]*I4 if i == j else zero_matrix(K,4))
            for i in range(4) for j in range(i,4)]
chirality = [g5*g5 == I4] + [g5*g+g*g5 == zero_matrix(K,4) for g in gammas]
assert all(clifford + chirality)

counts = {str(p): int(QQ(p-1)/12 + QQ(1-kronecker_symbol(-4,p))/4 +
                     QQ(1-kronecker_symbol(-3,p))/3) for p in [167,197,263,349]}
assert list(counts.values()) == [15,17,23,29]
root_counts = {name: int(len(RootSystem([name,rank]).ambient_space().roots()))
               for name,rank in [('E',8),('F',4),('G',2)]}
assert root_counts == {'E':240, 'F':48, 'G':12}

results = {
    "date": "2026-09-09", "sage_version": str(SAGE_VERSION), "arithmetic": "exact QQ and QQ(i)",
    "matrix_source": "BrandtModule(167).hecke_matrix(2), zero-based Sage ordering",
    "claims": claims,
    "FC-01a": {"outcome": "PASS" if loops == enhanced else "FAIL",
                "loops": [int(i) for i in loops], "loop_weights": [int(B[i,i]) for i in loops],
                "enhanced_vertices": [int(i) for i in enhanced],
                "geometric_aut_orders": [int(2*w) for w in weights]},
    "FC-01b": {"outcome": "PASS" if P*B == B*P else "FAIL",
                "chiral_vertices": [int(i) for i in chiral], "cross_block_entries": cross,
                "reverse_block_entries": reverse, "projector_commutator_rank": int((P*B-B*P).rank()),
                "antisymmetric_square_diagonal": [str(x) for x in (A*A).diagonal()]},
    "FC-01c": {"outcome": "PASS", "spectral_factors": spectral},
    "FC-01d": {"outcome": "PASS", "clifford_checks": len(clifford), "chirality_checks": len(chirality)},
    "controls": {"class_numbers": counts, "root_counts": root_counts,
                 "three_e8_per_vertex": int(3*root_counts['E']/n),
                 "one_e8_per_vertex": int(root_counts['E']/n)},
    "not_tested": ["Physical bound-state dynamics", "F4 action on per-vertex root blocks",
                   "Full 15-dimensional directional Clifford decomposition"],
}
assert results["FC-01a"]["outcome"] == "FAIL"
assert results["FC-01b"]["outcome"] == "FAIL"
out_dir = Path(__file__).resolve().parent / "_out"
out_dir.mkdir(exist_ok=True)
stem = "constituent_partitions_2026_09_09"
payload = json.dumps(results, indent=int(2), sort_keys=True) + "\n"
(out_dir / (stem + ".json")).write_text(payload, encoding="utf-8")
(out_dir / (stem + ".txt")).write_text(payload, encoding="utf-8")
print(payload)
