"""Exact E8/H4 mirror test, continuing Turok notebook 04 and cell receipt 203.

The four H4 generators are products of commuting E8 simple-root reflections.
This receipt tests their action on all 240 roots and both golden four-planes.
Its positive mirror-distance calculation is a specified Euclidean model; it
does not derive an eight-dimensional Myers-Perry field or physical coupling.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


K = QuadraticField(5, "sqrt5", embedding=AA(5).sqrt())
sqrt5 = K.gen()
phi = (1 + sqrt5) / 2
x = polygen(K, "x")
I8 = identity_matrix(K, 8)

ambient = RootSystem(["E", 8]).ambient_space()
simple = [vector(K, a.to_vector()) for a in ambient.simple_roots()]
roots = [vector(K, a.to_vector()) for a in ambient.roots()]
root_set = {tuple(a) for a in roots}


def reflection(a):
    return I8 - 2 * a.column() * a.row() / (a * a)


s = [reflection(a) for a in simple]
# Bourbaki indices, ordered along the 5-3-3 path in notebook 04.
pairs = [(2, 5), (4, 6), (3, 7), (1, 8)]
rho = [s[i - 1] * s[j - 1] for i, j in pairs]
C = prod(rho)
check("e8_has_240_roots", len(roots) == 240)
check("paired_simple_roots_are_orthogonal", all(simple[i - 1] * simple[j - 1] == 0 for i, j in pairs))
check("four_rho_are_orthogonal_involutions", all(r * r == I8 and r.transpose() * r == I8 for r in rho))
check("four_rho_permute_all_240_roots", all({tuple(r * a) for a in roots} == root_set for r in rho))
check("rho_path_has_H4_orders", (rho[0] * rho[1])**5 == I8 and
      (rho[1] * rho[2])**3 == I8 and (rho[2] * rho[3])**3 == I8 and
      all((rho[i] * rho[j])**2 == I8 for i, j in [(0, 2), (0, 3), (1, 3)]))
check("folded_coxeter_is_order_30", C**30 == I8 and all(C**d != I8 for d in [1, 2, 3, 5, 6, 10, 15]))

q_plus = x**4 - (x**3 + x**2 + x) / phi + 1
q_minus = x**4 + phi * (x**3 + x**2 + x) + 1
check("golden_quartics_factor_phi30", q_plus * q_minus == cyclotomic_polynomial(30)(x)
      and C.charpoly(x) == cyclotomic_polynomial(30)(x))
Vplus = q_plus(C).right_kernel()
Vminus = q_minus(C).right_kernel()
check("fold_has_two_orthogonal_four_planes", Vplus.dimension() == Vminus.dimension() == 4
      and Vplus.intersection(Vminus).dimension() == 0
      and all(u * v == 0 for u in Vplus.basis() for v in Vminus.basis()))


def projector(V):
    B = V.basis_matrix().transpose()
    return B * (B.transpose() * B).inverse() * B.transpose()


Pplus, Pminus = projector(Vplus), projector(Vminus)
check("fold_projectors_resolve_identity", Pplus + Pminus == I8
      and Pplus * Pplus == Pplus and Pminus * Pminus == Pminus)
check("each_rho_preserves_both_golden_planes", all(r * P == P * r for r in rho for P in [Pplus, Pminus]))
check("rho_one_is_noncentral", rho[0] != I8 and rho[0] != -I8 and C * rho[0] != rho[0] * C)

# Notebook 04 / Chapter 4 witness from the q_minus block to the displayed
# Elser-Sloane projection plane.  Keep its row-vector convention explicit.
Rthesis = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi**2, phi - 1],
])
beta = [vector(K, v) for v in [
    [1, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 0, -1, 1, 0],
]]
w = prod(reflection(b) for b in beta)
VR = Rthesis.row_space()
check("projection_witness_is_e8_weyl_isometry", w * w.transpose() == I8
      and {tuple(w * a) for a in roots} == root_set)
check("golden_minus_plane_maps_to_displayed_projection",
      (Vminus.basis_matrix() * w).row_space() == VR)
Jdisplay = w.inverse() * rho[0] * w
check("transported_mirror_preserves_displayed_projection",
      Jdisplay**2 == I8 and
      {tuple(Jdisplay * a) for a in roots} == root_set and
      (Rthesis * Jdisplay.transpose()).row_space() == VR and
      VR.intersection((Jdisplay - I8).right_kernel()).dimension() == 3 and
      VR.intersection((Jdisplay + I8).right_kernel()).dimension() == 1)


def parity_ranks(V, J):
    return (V.intersection((J - I8).right_kernel()).dimension(),
            V.intersection((J + I8).right_kernel()).dimension())


check("each_rho_is_a_mirror_on_each_four_plane",
      all(parity_ranks(V, r) == (3, 1) for V in [Vplus, Vminus] for r in rho))
check("global_mirror_is_orientation_preserving_double_reflection",
      rho[0].det() == 1 and parity_ranks(K**8, rho[0]) == (6, 2))
fixed_roots = sum(rho[0] * a == a for a in roots)
opposed_roots = sum(rho[0] * a == -a for a in roots)
check("rho_one_root_orbit_counts", fixed_roots == 60 and opposed_roots == 4
      and (240 - fixed_roots) % 2 == 0)
fixed_positive = [vector(K, a.to_vector()) for a in ambient.positive_roots()
                  if rho[0] * vector(K, a.to_vector()) == vector(K, a.to_vector())]
fixed_positive_set = {tuple(a) for a in fixed_positive}
fixed_simple = [a for a in fixed_positive
                if not any(tuple(a - b) in fixed_positive_set for b in fixed_positive)]
fixed_gram = matrix(K, [[a * b for b in fixed_simple] for a in fixed_simple])
fixed_graph = Graph()
fixed_graph.add_vertices(range(len(fixed_simple)))
fixed_graph.add_edges((i, j) for i in range(len(fixed_simple))
                      for j in range(i + 1, len(fixed_simple)) if fixed_gram[i, j] == -1)
D6_cartan = CartanMatrix(["D", 6])
D6_graph = Graph()
D6_graph.add_vertices(range(6))
D6_graph.add_edges((i, j) for i in range(6) for j in range(i + 1, 6)
                   if D6_cartan[i, j] == -1)
check("fixed_root_subsystem_is_D6", len(fixed_positive) == 30 and
      len(fixed_simple) == 6 and fixed_gram.rank() == 6 and
      all(fixed_gram[i, i] == 2 for i in range(6)) and
      all(fixed_gram[i, j] in [0, -1] for i in range(6) for j in range(6) if i != j) and
      fixed_graph.is_isomorphic(D6_graph))
negative_roots = [a for a in roots if rho[0] * a == -a]
check("reversed_root_subsystem_is_two_A1", len(negative_roots) == 4 and
      len({tuple(a) for a in negative_roots}) == 4 and
      len({tuple(a) for a in negative_roots + [-a for a in negative_roots]}) == 4 and
      any(a * b == 0 for a in negative_roots for b in negative_roots))
check("root_label_parities_are_150_and_90", fixed_roots + (240 - fixed_roots)//2 == 150
      and (240 - fixed_roots)//2 == 90)

Q = rho[0] * rho[1]
check("adjacent_mirrors_generate_order_five", Q**5 == I8 and Q != I8)
check("dihedral_reversal_has_no_preferred_direction", rho[0] * Q * rho[0] == Q.inverse()
      and (Q - I8).right_kernel().dimension() == 4)


def active_plane(V):
    L1 = V.intersection((rho[0] + I8).right_kernel())
    L2 = V.intersection((rho[1] + I8).right_kernel())
    return L1 + L2


def restricted_matrix(A, W, label):
    B = W.basis_matrix()
    check("restriction_space_invariant_" + label,
          (B * A.transpose()).row_space() == W)
    return B * A.transpose() * B.transpose() * (B * B.transpose()).inverse()


Wplus, Wminus = active_plane(Vplus), active_plane(Vminus)
check("active_mirror_planes_are_two_dimensional", Wplus.dimension() == Wminus.dimension() == 2)
Qplus, Qminus = restricted_matrix(Q, Wplus, "q_plus"), restricted_matrix(Q, Wminus, "q_minus")
poly_low = x**2 - (phi - 1) * x + 1
poly_high = x**2 + phi * x + 1
check("active_rotations_have_golden_conjugate_quadratics",
      {Qplus.charpoly(x), Qminus.charpoly(x)} == {poly_low, poly_high})
check("active_rotations_have_order_five", all(M**5 == identity_matrix(K, 2) and
      M.det() == 1 for M in [Qplus, Qminus]))

mirrors = [Q**k * rho[0] * Q**(-k) for k in range(5)]
check("five_distinct_exact_e8_mirrors", len({tuple(M.list()) for M in mirrors}) == 5
      and all(M**2 == I8 and {tuple(M * a) for a in roots} == root_set for M in mirrors))
transport_exponents = [k for k, M in enumerate(mirrors) if M == rho[1]]
check("second_mirror_is_exact_weyl_conjugate", len(transport_exponents) == 1)
T = Q**transport_exponents[0]
check("adaptive_e8_transport_erases_mirror_defect", rho[1] * T - T * rho[0] == 0
      and {tuple(T * a) for a in roots} == root_set)
check("central_antipode_has_no_moving_conjugacy", all(Q**k * (-I8) * Q**(-k) == -I8 for k in range(5)))


def frobenius_square(A):
    return (A.transpose() * A).trace()


D = rho[0] - rho[1]
distance_plus = frobenius_square(Pplus * D * Pplus)
distance_minus = frobenius_square(Pminus * D * Pminus)
check("e8_mirror_distance_is_ten", frobenius_square(D) == 10
      and distance_plus + distance_minus == 10)
check("block_distances_are_golden_conjugates",
      {distance_plus, distance_minus} == {5 - sqrt5, 5 + sqrt5})
check("larger_to_smaller_distance_ratio_is_phi_squared",
      (5 + sqrt5) / (5 - sqrt5) == phi**2)

# Myers's even-dimensional metric contains a positive coefficient times
# (dt + sum_i a_i mu_i^2 dphi_i)^2.  Test its differential-form symmetry
# without assigning E8 coordinates to the Lorentzian metric.
MP = PolynomialRing(QQ, names=("dt", "b1", "brest", "dphi1"))
dt, b1, brest, dphi1 = MP.gens()
frame_drag = (dt + b1 * dphi1 + brest)**2
one_azimuth_reversed = (dt - b1 * dphi1 + brest)**2
time_and_all_azimuths_reversed = (-dt - b1 * dphi1 - brest)**2
check("one_azimuth_mirror_breaks_fixed_spin_MP_square",
      one_azimuth_reversed != frame_drag and
      (one_azimuth_reversed - frame_drag).coefficient({dt: 1, dphi1: 1}) == -4 * b1)
check("joint_time_all_azimuth_reversal_preserves_MP_square",
      time_and_all_azimuths_reversed == frame_drag)
check("spin_sign_and_azimuth_reversal_preserve_MP_square",
      (dt + (-b1) * (-dphi1) + brest)**2 == frame_drag)

# The existing Hartnoll/Heegner bridge uses the two embeddings of the
# level-167 golden Hecke eigenvalue.  Galois exchange and a quadratic-twist
# sign flip are different operations on this local factor.
sigma = K.hom([-sqrt5])
a_plus, a_minus = 1 / phi, -phi
t = polygen(K, "t")
check("golden_hecke_pair_is_galois_not_sign_pair",
      sigma(a_plus) == a_minus and a_minus == -1 - a_plus and a_minus != -a_plus)
check("quadratic_twist_is_not_galois_exchange_at_two",
      (1 + a_plus * t + 2 * t**2) != (1 - a_minus * t + 2 * t**2))

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
project = source.parents[2]
inputs = [
    project / "notes/Turok Correspondance/notebooks/04_coxeter_fold_e8_h4_e10.sage",
    project / "04_substrate/chapter.md",
    source.parent / "203_inplane_involution_checkerboard.md",
    project / "04_substrate/QUEENS_KERR_CELL_DERIVATION_2026-09-12.md",
    project / "E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md",
    project / "notes/Turok Correspondance/notebooks/137_chemical_potentials_and_heights.sage",
    project / "Refs/_inbox/1010.2218v1.pdf",
]
payload = {
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(c["passed"] for c in checks),
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "input_sha256": {str(p.relative_to(project)): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
    "fold_pairs_bourbaki": pairs,
    "projection_witness_roots": [[str(t) for t in b] for b in beta],
    "displayed_plane_mirror_matrix": [[str(t) for t in row] for row in Jdisplay.rows()],
    "root_orbits_rho_one": {"fixed": fixed_roots, "negative": opposed_roots,
                            "two_cycles": (240 - fixed_roots) // 2},
    "root_label_parity_dimensions": {"even": 150, "odd": 90},
    "fixed_root_simple_gram": [[str(t) for t in row] for row in fixed_gram.rows()],
    "adaptive_transport_power": transport_exponents[0],
    "active_rotation_polynomials": [str(Qplus.charpoly(x)), str(Qminus.charpoly(x))],
    "mirror_distance_squared": {"whole_e8": str(frobenius_square(D)),
                                "q_plus_block": str(distance_plus),
                                "q_minus_block": str(distance_minus)},
    "scope": "Exact Euclidean E8/H4 geometry and a selected Frobenius mirror distance. "
             "One-spin-plane mirror fails the fixed-spin Myers-Perry cross term. "
             "No induced action on the Brandt directed orbits, Hartnoll chemical potentials, or Heegner points. "
             "No continuous exact lattice motion, unique kinetic/link action, "
             "Kerr field representation, clock normalization, or gravity derivation.",
}
output = source.parent / "_out" / "214_e8_h4_involution_mirror.json"
output.write_text(json.dumps(payload, indent=2) + "\n")
print(json.dumps({"checks": len(checks), "all_pass": payload["all_pass"], "output": str(output)}))
