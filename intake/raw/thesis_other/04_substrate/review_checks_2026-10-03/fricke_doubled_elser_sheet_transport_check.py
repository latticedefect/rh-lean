"""Construct the minimal transported two-sheet Elser-Sloane data.

The full Fano/Fricke U8 does not preserve the fixed standard E8 model set.
Define a second embedded lattice L-=U L+, and transport its projection rows
R-=R U^-1, P-=P U^-1. Orthogonality transports Voronoi cells and accepted
window membership exactly. Check all root-edge projected vectors, one actual
root triangle/cochain Ward identity, transported window symmetry, and the
conditional E197 antiunitary charge-phase reversal. This is a sufficient
two-sheet data construction, not a thesis-derived second vacuum or QED action.
Run with sage -python this file.
"""

import importlib.util
import json
from pathlib import Path

from sage.all import (PolynomialRing, QQ, QuadraticField, RootSystem,
                      block_diagonal_matrix, identity_matrix, matrix,
                      vector, zero_matrix)


HERE = Path(__file__).resolve().parent
prior = json.loads((HERE / "fricke_u8_elser_window_compatibility.json").read_text())
assert prior["all_checks_pass"] and prior["shared_roots"] == 112
source = json.loads((HERE.parent / "sage/_out/fricke_two_fano_hexagon_2026_09_12.json").read_text())
spec = importlib.util.spec_from_file_location(
    "elser_window_symmetry",
    HERE.parent / "review_checks_2026-10-02/elser_voronoi_spatial_symmetry_check.py"
)
elser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(elser)
points = [(0, 0, 0)]+[tuple(row) for row in source["point_order"]]
indices = {point: i for i, point in enumerate(points)}
axis = (0, 0, 1)


def flip(point):
    if point in ((0, 0, 0), axis):
        return point
    return tuple(a ^ b for a, b in zip(point, axis))


U_construction = matrix(QQ, 8, 8, lambda i, j:
                        1 if i == indices[flip(points[j])] else 0)
H = block_diagonal_matrix([matrix(QQ, [[1, 1], [1, -1]])]*4)
U = H*U_construction*H/2
assert U*U == U.transpose()*U == identity_matrix(QQ, 8)
assert U.det() == -1
K = elser.K
Uk = U.change_ring(K)
Rplus, Pplus = elser.R, elser.P
Rminus, Pminus = Rplus*Uk, Pplus*Uk  # U^-1=U
assert Rminus*Uk == Rplus and Pminus*Uk == Pplus
assert Rminus*Rminus.transpose() == Rplus*Rplus.transpose()
assert Pminus*Pminus.transpose() == Pplus*Pplus.transpose()
assert Rminus*Pminus.transpose() == 0*Rplus*Pplus.transpose()
# A physical time reversal is an additional sheet-identification choice:
# both O_phys=I and a displayed-fourth-axis reflection preserve the metric.
Otime = matrix(K, 4, 4, 0)
for j, sign in enumerate((1, 1, 1, -1)):
    Otime[j, j] = sign
Rminus_time = Otime*Rplus*Uk
assert Rminus_time*Uk == Otime*Rplus
assert Rminus_time*Rminus_time.transpose() == Rplus*Rplus.transpose()
assert Rminus_time*Pminus.transpose() == zero_matrix(K, 4)
assert Otime != identity_matrix(K, 4)

roots_plus = {
    tuple(root[i] for i in range(8))
    for root in RootSystem(["E", 8]).ambient_space().roots()
}
roots_minus = {tuple(U*vector(QQ, root)) for root in roots_plus}
assert len(roots_plus) == len(roots_minus) == 240
assert len(roots_plus & roots_minus) == 112
assert all(
    Rminus*vector(K, U*vector(QQ, root)) == Rplus*vector(K, root)
    and Pminus*vector(K, U*vector(QQ, root)) == Pplus*vector(K, root)
    for root in roots_plus
)

# Vor(U L)=U Vor(L) follows for every lattice point because U is
# orthogonal. Hence P- Vor(L-)=P+ Vor(L+) with the transported P-.
# The exact root-facet inequalities transform pairwise as a finite witness.
assert all((U*vector(QQ, root))*(U*vector(QQ, root))
           == vector(QQ, root)*vector(QQ, root)
           for root in roots_plus)

# Transport one nontrivial root triangle and its cochain incidence.
root_lookup = set(roots_plus)
triangle = next(
    (r, s) for r in sorted(root_lookup) for s in sorted(root_lookup)
    if tuple(vector(QQ, s)-vector(QQ, r)) in root_lookup
)
r, s = (vector(QQ, row) for row in triangle)
edges_plus = (r, s-r, -s)
edges_minus = tuple(U*edge for edge in edges_plus)
assert all(tuple(edge) in roots_plus for edge in edges_plus)
assert all(tuple(edge) in roots_minus for edge in edges_minus)
assert all(Rminus*vector(K, moved) == Rplus*vector(K, original)
           for original, moved in zip(edges_plus, edges_minus))
d0 = matrix(QQ, [[-1, 1, 0], [0, -1, 1], [1, 0, -1]])
d1 = matrix(QQ, [[1, 1, 1]])
assert d1*d0 == zero_matrix(QQ, 1, 3)
A = PolynomialRing(QQ, names=("a0", "a1", "a2"))
potential = vector(A, A.gens())
flux_plus = (d1.change_ring(A)*potential)[0]
flux_minus = (d1.change_ring(A)*(-potential))[0]
assert flux_minus == -flux_plus and flux_minus**2 == flux_plus**2

# The 60 within-sheet spatial symmetries transport to the second sheet.
M5 = elser.generators[0][0].change_ring(K)
M5minus = Uk*M5*Uk
assert {tuple(M5minus*vector(K, root)) for root in roots_minus} == {
    tuple(vector(K, root)) for root in roots_minus
}
O5 = Rplus*M5*Rplus.transpose()/(5+elser.s5)
assert Rminus*M5minus == O5*Rminus
assert Pminus*M5minus*Rminus.transpose() == zero_matrix(K, 4)

# Conditional electron field identification between sheets may use the
# previously checked antiunitary J_e=W_197 K, which reverses unit phases.
charge = json.loads((HERE.parents[1] / "10_sm_lagrangian/review_checks_2026-10-03"
                     / "e197_fricke_clock_charge_representation.json").read_text())
projector = json.loads((HERE.parents[1] / "10_sm_lagrangian/review_checks_2026-10-02"
                        / "e197_charged_projector.json").read_text())
assert charge["all_checks_pass"] and projector["all_checks_pass"]
C = QuadraticField(-1, "ii")
ii = C.gen()
Pe = matrix(C, [[C(value) for value in row]
                for row in projector["rank_one_projector"]])
We = matrix(C, [[C(value) for value in row]
                for row in charge["level_197_classical_Fricke_matrix"]])
I17 = identity_matrix(C, 17)
phase_plus = I17-Pe+ii*Pe
phase_minus = I17-Pe-ii*Pe
assert We*phase_plus.conjugate()*We == phase_minus
assert (We*We.conjugate()) == I17

report = {
    "scope": "exact transported two-sheet E8 model-set data and conditional electron clock phase rule",
    "sheet_plus_roots": len(roots_plus),
    "sheet_minus_roots": len(roots_minus),
    "common_embedded_roots": len(roots_plus & roots_minus),
    "sheet_exchange_determinant": int(U.det()),
    "transported_projection_identities": "R- U=R+, P- U=P+",
    "physical_gluing_identity_and_displayed_time_reflection_both_possible": True,
    "ambient_orientation_sign_selects_physical_time_reflection": False,
    "Voronoi_window_transport": "Vor(U L)=U Vor(L), hence P- Vor(L-)=P+ Vor(L+)",
    "root_edge_projected_vectors_checked": len(roots_plus),
    "nontrivial_root_triangle": [list(map(str, row)) for row in triangle],
    "triangle_d1_d0_zero_on_both_sheets": True,
    "opposite_photon_flux_same_quadratic_energy": True,
    "within_sheet_icosahedral_generator_transported": True,
    "conditional_E197_antiunitary_link_phase_reversal": True,
    "single_physical_QED_copy_or_Lorentzian_CPT_derived": False,
    "second_sheet_selected_by_thesis_dynamics": False,
    "all_checks_pass": True,
}
(HERE / "fricke_doubled_elser_sheet_transport.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: two transported E8 sheets have identical projected accepted-window data")
print("PASS: root-edge and triangle Maxwell incidence transport exactly")
print("PASS: conditional E197 antiunitary charge phase matches opposite sheet")
