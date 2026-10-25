"""Receipt 185: tetrahedral quark breaking at the Kerr-Newman limit.

The displayed jitterbug coordinate t compresses an embedded matter
tetrahedron but leaves V_T(0)=1/6, so it cannot by itself describe the
tetrahedron breaking.  This receipt introduces a separate distortion amplitude
eta and asks what an exact Kerr-Newman stability matching would say.

STANDARD GR LAYER
-----------------
In geometrized units, a=J/M and

    Delta_KN(r) = r^2 - 2 M r + a^2 + Q^2
                = (r-M)^2 - Xi,
    Xi = M^2 - a^2 - Q^2.

Xi>0 gives two horizons, Xi=0 an extremal double horizon, and Xi<0 no real
horizon in the classical Kerr-Newman family.

CONSTITUTIVE MATCHING (HYPOTHESIS, NOT GR)
------------------------------------------
Let eta be a tetrahedral breaking mode independent of the one-dimensional
jitterbug coordinate.  A continuous soft-mode potential is

    F(t,eta) = 2 g lambda^2 V_T(t)
               + (kappa/2) delta_KN eta^2 + (beta/4) eta^4,

where delta_KN=Xi/M^2=1-(J/M^2)^2-(Q/M)^2 and g,kappa,beta>0.
Then eta=0 is stable below extremality, marginal at extremality, and unstable
in the over-extremal continuation.  This makes "the tetrahedral quark breaks
at the Kerr-Newman limit" mathematically precise once the matching of the
lattice Hessian to delta_KN is adopted.  The matching itself remains to be
derived from the Brandt/lattice dynamics.

If the packing becomes a sheet exactly at Xi=0, the transition is instead
first-order.  An exact flattening coordinate s has s=1 for the regular
tetrahedron and s=0 for the rank-two triangular sheet.  A two-well potential
whose endpoint energies exchange at delta_KN=0 realizes that jump explicitly.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)
SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    assert passed, name


# ---------------------------------------------------------------------------
# 1. Exact Kerr-Newman discriminant and double-horizon boundary
# ---------------------------------------------------------------------------

P.<r, M, a, Q> = PolynomialRing(QQ)
Xi = M^2 - a^2 - Q^2
Delta_KN = r^2 - 2 * M * r + a^2 + Q^2

check("Kerr_Newman_radial_polynomial_is_shifted_square_minus_Xi",
      Delta_KN == (r - M)^2 - Xi)
check("quadratic_discriminant_is_four_Xi",
      Delta_KN.discriminant(r) == 4 * Xi)

# Normalize by M>0: x=J/M^2=a/M, y=Q/M, rho=r/M.
N.<rho, x, y> = PolynomialRing(QQ)
delta = 1 - x^2 - y^2
Delta_normalized = rho^2 - 2 * rho + x^2 + y^2
check("normalized_radial_polynomial",
      Delta_normalized == (rho - 1)^2 - delta)

subextreme = delta(x=QQ(1)/2, y=QQ(1)/2)
extreme = delta(x=QQ(3)/5, y=QQ(4)/5)
overextreme = delta(x=1, y=QQ(1)/2)
check("subextreme_sample_has_positive_discriminant", subextreme == QQ(1)/2)
check("three_four_five_sample_is_exactly_extremal", extreme == 0)
check("overextreme_sample_has_negative_discriminant", overextreme == -QQ(1)/4)
check("extremal_radial_polynomial_has_double_root_at_rho_one",
      Delta_normalized(x=QQ(3)/5, y=QQ(4)/5) == (rho - 1)^2)


# ---------------------------------------------------------------------------
# 2. The jitterbug compresses but does not break the tetrahedron
# ---------------------------------------------------------------------------

T.<t> = PolynomialRing(QQ)
radial_edge_square = 1 + t^2
face_edge_square = 2 * (t^2 - t + 1)
tetrahedral_volume = (1 + t^3) / 6

check("jitterbug_shape_splitting_is_second_order",
      face_edge_square - radial_edge_square == (t - 1)^2)
check("tetrahedral_volume_remains_nonzero_at_octahedral_endpoint",
      tetrahedral_volume(t=0) == QQ(1)/6)


# ---------------------------------------------------------------------------
# 3. An exact rank-three tetrahedron to rank-two sheet flattening
# ---------------------------------------------------------------------------

S.<s> = PolynomialRing(QQ)
face_vertices = [
    vector(S, [1, 1, 0]),
    vector(S, [1, 0, 1]),
    vector(S, [0, 1, 1]),
]
face_centroid = sum(face_vertices) / 3
# s=1 is the original central point o=0; s=0 moves it to the face centroid.
moving_centre = (1 - s) * face_centroid
relative_vertices = [vertex - moving_centre for vertex in face_vertices]
sheet_matrix = matrix(S, relative_vertices).transpose()
sheet_six_volume = sheet_matrix.det()
centre_edge_squares = [vertex * vertex for vertex in relative_vertices]

check("outer_triangle_lies_in_plane_x_plus_y_plus_z_equals_2",
      all(sum(vertex) == 2 for vertex in face_vertices))
check("flattened_centre_is_face_centroid",
      moving_centre(s=0) == face_centroid)
check("tetrahedral_centre_is_origin",
      moving_centre(s=1) == vector(QQ, [0, 0, 0]))
check("flattening_six_volume_is_minus_2s",
      sheet_six_volume == -2 * s)
check("flattening_volume_is_s_over_3",
      -sheet_six_volume / 6 == s / 3)
check("three_moving_centre_edges_remain_equal",
      centre_edge_squares == [(2 + 4 * s^2) / 3] * 3)
check("regular_tetrahedron_recovered_at_s1",
      [value(s=1) for value in centre_edge_squares] == [2] * 3)
check("all_four_points_are_coplanar_at_s0",
      sheet_matrix(s=0).rank() == 2 and sheet_six_volume(s=0) == 0)
check("unbroken_tetrahedron_has_rank_three_at_s1",
      sheet_matrix(s=1).rank() == 3)


# ---------------------------------------------------------------------------
# 4. Continuous Landau stability model for an independent breaking mode
# ---------------------------------------------------------------------------

# Work in the normalized black-hole variables and the distortion amplitude.
R.<eta, d, kappa, beta> = PolynomialRing(QQ)
F_break = kappa * d * eta^2 / 2 + beta * eta^4 / 4
first_eta = F_break.derivative(eta)
second_eta = first_eta.derivative(eta)

check("breaking_potential_is_even", F_break(eta=-eta) == F_break)
check("unbroken_tetrahedron_is_stationary", first_eta(eta=0) == 0)
check("tetrahedral_Hessian_is_kappa_times_delta_KN",
      second_eta(eta=0) == kappa * d)

# Exact representatives with kappa=beta=1.
check("subextreme_tetrahedron_has_positive_breaking_Hessian",
      second_eta(eta=0, d=subextreme, kappa=1, beta=1) == QQ(1)/2)
check("extremal_tetrahedron_has_zero_breaking_Hessian",
      second_eta(eta=0, d=extreme, kappa=1, beta=1) == 0)
check("overextreme_tetrahedron_has_negative_breaking_Hessian",
      second_eta(eta=0, d=overextreme, kappa=1, beta=1) == -QQ(1)/4)

# In the broken phase d<0, the two nonzero stationary branches obey
# eta^2=-kappa*d/beta.  Verify their energy lies below eta=0.
broken_eta_square = -kappa * d / beta
broken_energy = (kappa * d * broken_eta_square / 2 +
                 beta * broken_eta_square^2 / 4)
check("broken_branch_energy_is_minus_kappa2_d2_over_4beta",
      broken_energy == -kappa^2 * d^2 / (4 * beta))


# ---------------------------------------------------------------------------
# 5. First-order tetrahedron-to-sheet packing transition at extremality
# ---------------------------------------------------------------------------

U.<z, delta_u, barrier, coupling> = PolynomialRing(QQ)
smooth_step = 3 * z^2 - 2 * z^3
two_well = (barrier * z^2 * (1 - z)^2 -
            coupling * delta_u * smooth_step)
two_well_prime = two_well.derivative(z)
sheet_energy = two_well(z=0)
tetrahedron_energy = two_well(z=1)

check("sheet_and_tetrahedron_are_stationary_endpoints",
      two_well_prime(z=0) == 0 and two_well_prime(z=1) == 0)
check("tetrahedron_minus_sheet_energy_is_minus_coupling_delta",
      tetrahedron_energy - sheet_energy == -coupling * delta_u)
check("tetrahedron_is_lower_in_subextreme_sample",
      (tetrahedron_energy - sheet_energy)(
          delta_u=subextreme, coupling=1, barrier=1) == -QQ(1)/2)
check("sheet_and_tetrahedron_are_degenerate_at_extremality",
      (tetrahedron_energy - sheet_energy)(
          delta_u=extreme, coupling=1, barrier=1) == 0)
check("sheet_is_lower_in_overextreme_sample",
      (tetrahedron_energy - sheet_energy)(
          delta_u=overextreme, coupling=1, barrier=1) == QQ(1)/4)
check("extremal_transition_retains_finite_barrier",
      two_well(z=QQ(1)/2, delta_u=0, coupling=1, barrier=1) == QQ(1)/16)


# ---------------------------------------------------------------------------
# 6. Combine the exact golden compression force with the breaking Hessian
# ---------------------------------------------------------------------------

K.<sqrt5> = QuadraticField(5)
phi = (1 + sqrt5) / 2
lambda_minus = -phi

# F_comp=2*g*lambda^2*V_T gives at t=1:
# dF/dt=g*lambda^2 and d2F/dt2=2*g*lambda^2.
compression_force_at_t1_per_g = lambda_minus^2
compression_stiffness_at_t1_per_g = 2 * lambda_minus^2
check("negative_golden_mode_pushes_t_toward_contraction",
      compression_force_at_t1_per_g == phi^2 and
      compression_force_at_t1_per_g > 0)
check("compression_coordinate_remains_stiff_at_KN_breaking_limit",
      compression_stiffness_at_t1_per_g == 2 * phi^2 and
      compression_stiffness_at_t1_per_g > 0)


payload = {
    "receipt": "185_tetrahedral_quark_kerr_newman_breaking_limit",
    "standard_GR": {
        "a": "J/M",
        "Xi": "M^2-a^2-Q^2",
        "Delta_KN": "r^2-2Mr+a^2+Q^2=(r-M)^2-Xi",
        "horizon_regimes": {
            "Xi_positive": "two real horizons",
            "Xi_zero": "extremal double horizon at r=M",
            "Xi_negative": "no real Kerr-Newman horizon; over-extremal continuation",
        },
    },
    "lattice_geometry": {
        "quark": "one embedded E8 A2 tetrahedral matter unit",
        "jitterbug_coordinate": "t",
        "breaking_coordinate": "eta, independent of t",
        "volume": str(tetrahedral_volume),
        "volume_at_t0": str(tetrahedral_volume(t=0)),
        "conclusion": "t compression alone does not break the tetrahedron",
    },
    "sheet_flattening": {
        "coordinate": "s=1 tetrahedron; s=0 sheet",
        "moving_centre": str(moving_centre),
        "six_volume": str(sheet_six_volume),
        "volume_for_0_le_s_le_1": "s/3",
        "centre_to_face_vertex_edge_square": str(centre_edge_squares[0]),
        "rank_at_s1": 3,
        "rank_at_s0": 2,
        "meaning": (
            "Packing break is a rank change into the triangular face plane, "
            "not the finite t=0 jitterbug compression."
        ),
    },
    "constitutive_matching": {
        "status": "hypothesis to be derived",
        "delta_KN": "Xi/M^2=1-(J/M^2)^2-(Q/M)^2",
        "potential": (
            "F=2*g*lambda^2*V_T(t)+(kappa/2)*delta_KN*eta^2"
            "+(beta/4)*eta^4"
        ),
        "breaking_Hessian": "d2F/deta2 at eta=0 = kappa*delta_KN",
        "phase_reading": {
            "delta_positive": "stable tetrahedral quark",
            "delta_zero": "marginal tetrahedron and extremal Kerr-Newman limit",
            "delta_negative": "broken lattice phase; not a classical black hole horizon",
        },
    },
    "golden_compression": {
        "lambda_minus": str(lambda_minus),
        "initial_t_gradient_per_g": str(compression_force_at_t1_per_g),
        "initial_t_stiffness_per_g": str(compression_stiffness_at_t1_per_g),
        "meaning": (
            "At the KN breaking boundary the independent eta mode softens, "
            "while the golden-driven jitterbug compression coordinate remains stiff."
        ),
    },
    "first_order_packing_transition": {
        "status": "explicit constitutive model, not derived",
        "coordinate": "z=s with z=1 tetrahedron and z=0 sheet",
        "potential": (
            "F=A*z^2*(1-z)^2-kappa*delta_KN*(3*z^2-2*z^3)"
        ),
        "endpoint_energy_difference": "F_tetra-F_sheet=-kappa*delta_KN",
        "delta_positive": "tetrahedron is the lower-energy packing",
        "delta_zero": "tetrahedron and sheet are degenerate; finite barrier",
        "delta_negative": "sheet is the lower-energy packing",
    },
    "boundary": (
        "The calculation makes the proposed coincidence precise but does not "
        "derive delta_KN as the microscopic tetrahedral Hessian.  Past the "
        "classical extremal surface, a black-hole interpretation requires "
        "charge/spin shedding, surgery, or new lattice dynamics."
    ),
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "185_tetrahedral_quark_kerr_newman_breaking_limit.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "KN_discriminant": "Xi=M^2-a^2-Q^2",
    "extremal_condition": "Xi=0",
    "breaking_Hessian": "kappa*Xi/M^2",
    "golden_t_stiffness_at_limit_per_g": str(compression_stiffness_at_t1_per_g),
    "boundary": payload["boundary"],
    "output": str(output_path),
}, indent=2, default=str))
