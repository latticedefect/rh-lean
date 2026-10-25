"""Receipt 196: Elser--Sloane projected-moment bridge.

Receipt 195 proved a local perfect-square continuum limit for the
translation-invariant E8 minimal-vector stencil.  The canonical chapter uses
two explicit 4 by 8 maps: the matrix R_parallel used in Receipts 15, 28, and
190, which gives two 120-root H4 shells, and [I | phi I], which gives the five
shells 24+24+144+24+24.  They are distinct four-planes in the displayed E8
coordinate convention.  This receipt tests both instead of silently treating
them as one projection.

There are three different claims, kept separate here.

1. Linear projected multisets (proved exactly): after dividing either thesis
   matrix by its forced conformal scale, all 240 projected E8 roots have

       sum y_mu y_nu = 60 delta_mu_nu,
       sum y_mu y_nu y_rho y_sigma
         = 12(delta_mu_nu delta_rho_sigma + two pairings).

   Hence the full four-dimensional Euclidean projected stencil has exactly
   the same normalized leading Laplacian, carre-du-champ, and a^2 remainder
   coefficients as Receipt 195.  There is no anisotropic tensor to fit.

2. Complex-time continuation (proved as an algebraic continuation): applying
   W=diag(1,1,1,i) changes the bilinear moment metric from delta to
   eta=diag(1,1,1,-1), and the fourth moment changes to the corresponding
   symmetrized eta tensor.  This is not a real positive graph Laplacian; it is
   the exact Wick continuation of the Euclidean moments.

   Every complete shell in both the two-shell and five-shell classifications
   is also second- and fourth-order isotropic separately.

3. Physical cut-and-project operator (open): an Elser--Sloane quasicrystal
   uses an acceptance window.  A point-dependent accepted-neighbour set need
   not contain the complete 240-direction multiset.  The calculations here do
   not prove that the windowed local stencil has the same moments, nor do they
   identify the fourth projected coordinate with physical time dynamically.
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


def kronecker(i, j):
    return 1 if i == j else 0


def second_moment(vectors):
    dimension = len(vectors[0])
    ring = vectors[0].base_ring()
    return sum(
        (v.column() * v.row() for v in vectors),
        matrix(ring, dimension, dimension, 0),
    )


def fourth_entry(vectors, i, j, k, ell):
    return sum(v[i] * v[j] * v[k] * v[ell] for v in vectors)


def isotropic_fourth(vectors, coefficient, metric=None):
    dimension = len(vectors[0])
    ring = vectors[0].base_ring()
    if metric is None:
        metric = identity_matrix(ring, dimension)
    return all(
        fourth_entry(vectors, i, j, k, ell)
        == coefficient * (
            metric[i, j] * metric[k, ell]
            + metric[i, k] * metric[j, ell]
            + metric[i, ell] * metric[j, k]
        )
        for i in range(dimension)
        for j in range(dimension)
        for k in range(dimension)
        for ell in range(dimension)
    )


# ---------------------------------------------------------------------------
# 1. The exact projection used by the thesis
# ---------------------------------------------------------------------------

K.<sqrt_five> = QuadraticField(5)
phi = (1 + sqrt_five) / 2
phi_bar = (1 - sqrt_five) / 2

R_parallel = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi^2, 1/phi],
])
R_perp = matrix(K, [
    [1, phi_bar, 0, -1, phi_bar, 0, 0, 0],
    [phi_bar, 0, 1, phi_bar, 0, -1, 0, 0],
    [0, 1, phi_bar, 0, -1, phi_bar, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_bar^2, 1/phi_bar],
])

conformal_parallel = 5 + sqrt_five
conformal_perp = 5 - sqrt_five
I4 = identity_matrix(K, 4)
I8 = identity_matrix(K, 8)

check("thesis_parallel_matrix_is_conformal",
      R_parallel * R_parallel.transpose() == conformal_parallel * I4)
check("thesis_perpendicular_matrix_is_conformal",
      R_perp * R_perp.transpose() == conformal_perp * I4)
check("parallel_and_perpendicular_row_spaces_are_orthogonal",
      R_parallel * R_perp.transpose() == 0)

P_parallel = R_parallel.transpose() * R_parallel / conformal_parallel
P_perp = R_perp.transpose() * R_perp / conformal_perp
check("projectors_are_complementary_rank_four",
      P_parallel^2 == P_parallel
      and P_perp^2 == P_perp
      and P_parallel + P_perp == I8
      and P_parallel.rank() == P_perp.rank() == 4)

roots = [
    vector(K, root.to_vector())
    for root in RootSystem(["E", 8]).ambient_space().roots()
]
check("canonical_E8_root_source_has_240_norm_two_vectors",
      len(roots) == 240 and all(root * root == 2 for root in roots))

parallel_vectors = [R_parallel * root for root in roots]
perp_vectors = [R_perp * root for root in roots]
check("parallel_projection_has_240_distinct_images",
      len({tuple(v) for v in parallel_vectors}) == 240)

# The separate five-shell map stated in Chapter 4 section 4.5.1.
R_five = block_matrix(K, 1, 2, [
    identity_matrix(K, 4),
    phi * identity_matrix(K, 4),
])
R_five_perp = block_matrix(K, 1, 2, [
    identity_matrix(K, 4),
    phi_bar * identity_matrix(K, 4),
])
conformal_five = 1 + phi^2
conformal_five_perp = 1 + phi_bar^2
P_five = R_five.transpose() * R_five / conformal_five
P_five_perp = (
    R_five_perp.transpose() * R_five_perp / conformal_five_perp
)
five_vectors = [R_five * root for root in roots]
five_perp_vectors = [R_five_perp * root for root in roots]

check("five_shell_matrix_is_conformal",
      R_five * R_five.transpose() == conformal_five * I4)
check("five_shell_complement_is_conformal_and_orthogonal",
      R_five_perp * R_five_perp.transpose()
      == conformal_five_perp * I4
      and R_five * R_five_perp.transpose() == 0)
check("five_shell_projectors_are_complementary",
      P_five^2 == P_five
      and P_five_perp^2 == P_five_perp
      and P_five + P_five_perp == I8)
check("five_shell_and_two_shell_maps_are_distinct_four_planes",
      P_five != P_parallel
      and matrix(K, list(R_five.rows()) + list(R_parallel.rows())).rank() == 8)
check("five_shell_projection_has_240_distinct_images",
      len({tuple(v) for v in five_vectors}) == 240)


# ---------------------------------------------------------------------------
# 2. Full projected second and fourth moments
# ---------------------------------------------------------------------------

parallel_second = second_moment(parallel_vectors)
perp_second = second_moment(perp_vectors)
check("unnormalized_parallel_second_moment_is_conformal",
      parallel_second == 60 * conformal_parallel * I4)
check("unnormalized_perpendicular_second_moment_is_conformal",
      perp_second == 60 * conformal_perp * I4)

check("unnormalized_parallel_fourth_moment_is_isotropic",
      isotropic_fourth(
          parallel_vectors,
          12 * conformal_parallel^2,
      ))
check("unnormalized_perpendicular_fourth_moment_is_isotropic",
      isotropic_fourth(
          perp_vectors,
          12 * conformal_perp^2,
      ))

# Dividing coordinates by sqrt(conformal_parallel) gives an isometric row
# map.  Moment normalization can be checked without adjoining that square root.
normalized_parallel_second = parallel_second / conformal_parallel
check("normalized_parallel_second_moment_is_60_identity",
      normalized_parallel_second == 60 * I4)
check("normalized_parallel_fourth_coefficient_is_12",
      (12 * conformal_parallel^2) / conformal_parallel^2 == 12)

five_second = second_moment(five_vectors)
check("five_shell_map_full_second_moment_is_isotropic",
      five_second == 60 * conformal_five * I4)
check("five_shell_map_full_fourth_moment_is_isotropic",
      isotropic_fourth(five_vectors, 12 * conformal_five^2))
check("five_shell_map_normalized_moments_match_two_shell_map",
      five_second / conformal_five == normalized_parallel_second
      and (12 * conformal_five^2) / conformal_five^2 == 12)


# ---------------------------------------------------------------------------
# 3. The two 120-root H4 shells are separately isotropic
# ---------------------------------------------------------------------------

shell_inner = [v for v in parallel_vectors if v * v == 4]
shell_outer = [v for v in parallel_vectors if v * v == 4 * phi^2]
check("projected_roots_split_as_two_H4_shells",
      len(shell_inner) == 120 and len(shell_outer) == 120)

check("inner_H4_shell_second_moment",
      second_moment(shell_inner) == 120 * I4)
check("outer_H4_shell_second_moment",
      second_moment(shell_outer) == 120 * phi^2 * I4)
check("inner_H4_shell_fourth_moment_is_isotropic",
      isotropic_fourth(shell_inner, 80))
check("outer_H4_shell_fourth_moment_is_isotropic",
      isotropic_fourth(shell_outer, 80 * phi^4))

check("two_shell_moments_sum_to_full_projected_moments",
      second_moment(shell_inner) + second_moment(shell_outer)
      == parallel_second
      and 80 + 80 * phi^4 == 12 * conformal_parallel^2)


# ---------------------------------------------------------------------------
# 3b. The chapter's distinct [I | phi I] map gives five isotropic shells
# ---------------------------------------------------------------------------

five_shells = {}
for vector_image in five_vectors:
    five_shells.setdefault(vector_image * vector_image, []).append(vector_image)

expected_five_shells = [
    ((3 - sqrt_five) / 2, 24),
    (2, 24),
    ((5 + sqrt_five) / 2, 144),
    (3 + sqrt_five, 24),
    ((7 + 3 * sqrt_five) / 2, 24),
]
ordered_five_shells = sorted(
    ((radius_squared, len(vectors))
     for radius_squared, vectors in five_shells.items()),
    key=lambda item: float(item[0]),
)
check("chapter_five_shell_counts_are_geometrically_verified",
      ordered_five_shells == expected_five_shells)

central_symmetric_roots = [
    root for root, parallel, perpendicular in zip(
        roots, five_vectors, five_perp_vectors
    )
    if (parallel * parallel) / conformal_five
       == (perpendicular * perpendicular) / conformal_five_perp
]
check("five_shell_central_symmetric_class_has_144_roots",
      len(central_symmetric_roots) == 144)

for shell_index, (radius_squared, expected_count) in enumerate(expected_five_shells):
    vectors = five_shells[radius_squared]
    expected_second_coefficient = expected_count * radius_squared / 4
    expected_fourth_coefficient = expected_count * radius_squared^2 / 24
    check(
        "five_shell_%s_is_separately_second_and_fourth_isotropic"
        % (shell_index + 1),
        second_moment(vectors) == expected_second_coefficient * I4
        and isotropic_fourth(vectors, expected_fourth_coefficient),
    )

check("five_shell_tensors_sum_to_full_projected_moments",
      sum((second_moment(vectors) for vectors in five_shells.values()),
          matrix(K, 4, 4, 0)) == five_second
      and sum(
          len(vectors) * radius_squared^2 / 24
          for radius_squared, vectors in five_shells.items()
      ) == 12 * conformal_five^2)


# ---------------------------------------------------------------------------
# 4. Three spatial rows and the Euclidean fourth coordinate
# ---------------------------------------------------------------------------

spatial_vectors = [vector(K, v[:3]) for v in parallel_vectors]
spatial_I = identity_matrix(K, 3)
check("three_row_spatial_second_moment_is_isotropic",
      second_moment(spatial_vectors)
      == 60 * conformal_parallel * spatial_I)
check("three_row_spatial_fourth_moment_is_isotropic",
      isotropic_fourth(
          spatial_vectors,
          12 * conformal_parallel^2,
      ))

# The fourth projected coordinate is orthogonal at second order, but the
# fourth moment contains the isotropic mixed spatial-time contraction.
check("spatial_fourth_coordinate_second_cross_moment_vanishes",
      all(sum(v[i] * v[3] for v in parallel_vectors) == 0
          for i in range(3)))
check("spatial_fourth_coordinate_mixed_fourth_moment",
      all(
          sum(v[i] * v[j] * v[3]^2 for v in parallel_vectors)
          == 12 * conformal_parallel^2 * kronecker(i, j)
          for i in range(3)
          for j in range(3)
      ))


# ---------------------------------------------------------------------------
# 5. Complex time gives a Lorentzian bilinear moment tensor algebraically
# ---------------------------------------------------------------------------

z = polygen(K, "z")
L.<imaginary_unit> = K.extension(z^2 + 1)
W = diagonal_matrix(L, [1, 1, 1, imaginary_unit])
W_bar = diagonal_matrix(L, [1, 1, 1, -imaginary_unit])
eta = diagonal_matrix(L, [1, 1, 1, -1])
I4_L = identity_matrix(L, 4)

check("Wick_map_is_Euclidean_unitary_but_bilinearly_Lorentzian",
      W * W_bar.transpose() == I4_L
      and W * W.transpose() == eta)

wick_vectors = [W * vector(L, v) for v in parallel_vectors]
wick_second = second_moment(wick_vectors)
check("Wick_continued_second_moment_is_Lorentzian",
      wick_second / L(conformal_parallel) == 60 * eta)
check("Wick_continued_fourth_moment_is_Lorentzian_isotropic",
      isotropic_fourth(
          wick_vectors,
          12 * L(conformal_parallel)^2,
          metric=eta,
      ))


# ---------------------------------------------------------------------------
# 6. Consequence for the Receipt-195 response coefficients
# ---------------------------------------------------------------------------

# With normalized directions y=Rr/sqrt(c), the moment coefficients are again
# M2=60 and M4=12 sym(delta).  Therefore the exact combinatorial factors from
# Receipt 195 are unchanged.
normalized_cubic_remainder = -QQ(3) * 12 / (2 * 30 * factorial(3))
normalized_quartic_remainder = -QQ(36) / (30 * factorial(4))
check("projected_normalized_cubic_remainder_is_minus_one_tenth",
      normalized_cubic_remainder == -QQ(1) / 10)
check("projected_normalized_quartic_remainder_is_minus_one_twentieth",
      normalized_quartic_remainder == -QQ(1) / 20)

# If one retains the unnormalized thesis coordinates, H must instead carry
# 1/(30*c*a^2).  The first lattice artifact then scales by c, exactly as a
# step of length sqrt(c)*a requires; it is still isotropic.
check("unnormalized_coordinate_remainder_scale_is_forced",
      -(QQ(3)/2) * (12 * conformal_parallel^2)
      / (30 * conformal_parallel * factorial(3))
      == -conformal_parallel / 10
      and -(36 * conformal_parallel^2)
      / (30 * conformal_parallel * factorial(4))
      == -conformal_parallel / 20)


payload = {
    "receipt": "196_elser_sloane_projected_moment_bridge",
    "projection": {
        "source": (
            "the exact R_parallel/R_perp matrices used by thesis Receipt "
            "190 and the distinct [I|phi I] five-shell map stated in "
            "Chapter 4 section 4.5.1"
        ),
        "parallel_conformal_factor": "5+sqrt(5)",
        "perpendicular_conformal_factor": "5-sqrt(5)",
        "five_shell_conformal_factor": "(5+sqrt(5))/2",
        "five_shell_perpendicular_factor": "(5-sqrt(5))/2",
        "map_comparison": (
            "the two-shell and five-shell maps have distinct rank-four row "
            "spaces in the displayed E8 coordinates"
        ),
        "projected_shells": [
            {"count": 120, "radius_squared": "4"},
            {"count": 120, "radius_squared": "4*phi^2"},
        ],
        "five_shells": [
            {"count": count, "radius_squared": str(radius)}
            for radius, count in expected_five_shells
        ],
        "five_shell_central_symmetric_count": 144,
        "central_shell_arithmetic": {
            "outer_shell_counts": "24=2*12",
            "central_shell_count": "144=12^2=F_12",
            "fibonacci_square_scope": (
                "12 is the unique nontrivial positive index n with F_n=n^2; "
                "this uses the Cohn square-Fibonacci theorem, not this finite receipt"
            ),
            "separate_harmonic_cap": (
                "sum_{ell=0}^{11}(2*ell+1)=144 modes; the Chapter 9 "
                "O_h calculation blocks 7 and leaves 137"
            ),
            "separate_ricci_surgery": (
                "B_2(167) has 15 states and Ricci surgery gives 15=12+3; "
                "the removed count is 3, not 7"
            ),
            "unproved_bridge": (
                "equality of the central-root, harmonic-mode, and walk-count "
                "values 144 is exact, but an elementwise intertwiner is not "
                "constructed here"
            ),
        },
    },
    "normalized_parallel_moments": {
        "second": "sum y_mu y_nu=60 delta_mu_nu",
        "fourth": (
            "sum y_mu y_nu y_rho y_sigma=12(delta_mu_nu "
            "delta_rho_sigma+delta_mu_rho delta_nu_sigma+"
            "delta_mu_sigma delta_nu_rho)"
        ),
        "anisotropic_residual": "zero for the complete 240-direction multiset",
    },
    "projected_response": {
        "Euclidean_limit": (
            "E_a -> -(Delta_4 sigma+lambda |grad_4 sigma|^2)"
        ),
        "leading_remainder_coefficients": {
            "cubic_difference": "-1/10 in normalized coordinates",
            "quartic_difference": "-1/20 in normalized coordinates",
        },
        "Wick_continuation": (
            "diag(1,1,1,i) sends delta moments to eta moments under "
            "bilinear analytic continuation"
        ),
    },
    "status_boundary": {
        "theorem": (
            "exact projected full-multiset and shell moment tensors for both "
            "canonical chapter maps, their distinction, zero anisotropic "
            "residual, three-row spatial isotropy, and algebraic Wick "
            "continuation"
        ),
        "computation": (
            "all 240 canonical E8 roots, all projected second moments, and "
            "all 4^4 fourth-moment components for the full sets and each "
            "shell over exact number fields"
        ),
        "identification": (
            "the complete projected direction multiset as the local physical "
            "stencil and the fourth parallel coordinate as complex time"
        ),
        "open": (
            "acceptance-window neighbour moments, global quasicrystal action, "
            "dynamical Wick selection, map to the Brandt graph, Ricci coupling, "
            "quantum Ward identity, and Kerr-Newman solutions"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "196_elser_sloane_projected_moment_bridge.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "parallel_conformal_factor": "5+sqrt(5)",
    "five_shell_conformal_factor": "(5+sqrt(5))/2",
    "normalized_anisotropic_residual": "zero",
    "open": payload["status_boundary"]["open"],
    "output": str(output_path),
}, indent=2))
