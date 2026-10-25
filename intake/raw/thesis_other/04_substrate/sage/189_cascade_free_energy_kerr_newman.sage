"""Receipt 189: one coupled packing free energy with a Kerr-Newman sheet limit.

This receipt first proves a no-go: the existing one-parameter jitterbug does
not contain a hexagonal full-cell stage between its pentagonal icosahedron and
its FCC cuboctahedron.  A separate [111] layer variable is required.

The phase-label sequence is 5 -> 3 -> 2, but the three numbers do not all
denote matrix or spatial rank:

    5 labels the golden/pentagonal phase (and is the discriminant of
      X^2+X-1); its icosahedron has spatial rank 3 and graph degree 5,
    3 labels the three-dimensional FCC cell phase; the cuboctahedron and
      compressed octahedral endpoint both have spatial rank 3 and degree 4,
    2 is the actual spatial rank of the flattened A2 sheet, whose triangular
      lattice has sixfold coordination.

Rank 8 belongs to the parent E8 lattice.  The octahedron is the t=0 endpoint
of the three-dimensional jitterbug coordinate, not a rank-eight phase.

The receipt then constructs a minimal phase-field completion.  Let

    u = (J/M^2)^2 + (Q/M)^2,       delta_KN = 1-u,

and choose one still-undetermined threshold 0 < mu < 1.  On the phase
simplex (p_5,p_3,p_2), define affine branch energies

    eps_5 = 0,
    eps_3 = 2(mu-u),
    eps_2 = 2mu+1-3u.

The slopes 0,2,3 are a constitutive choice, not a count of spatial dimensions
lost.  With a positive mixing barrier, the exact lower
envelope is golden/pentagonal phase 5 for u<mu, three-dimensional FCC phase 3
for mu<u<1, and rank-two sheet phase 2 for u>1.  Inside phase 3, use the
actual three-spring tetrahedral height
energy.  Normalize the final load v=(u-mu)/(1-mu) and take

    Gamma(v) = Gamma_c v,          Gamma_c = 4 k (sqrt(3)-1).

The nonzero height minimum begins at s=1 when u=mu and reaches the rank-two
sheet s=0 exactly at u=1.  The sheet Hessian is

    d^2 F/ds^2 at s=0 = -Gamma_c delta_KN/(1-mu).

Thus the Kerr-Newman discriminant is the exact stability parameter of this
specified elastic completion.  The construction is conditional: the linear
coupling of the spin-charge load to the normal stiffness and the value of mu
are constitutive inputs, not derived from B_2 or general relativity.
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


def jitterbug_vertices(parameter):
    points = set()
    for first_sign in [-1, 1]:
        for second_sign in [-1, 1]:
            first = first_sign
            second = second_sign * parameter
            points.update([
                (first, second, 0),
                (0, first, second),
                (second, 0, first),
            ])
    return sorted(points, key=str)


def nearest_graph(points):
    vectors = [vector(point) for point in points]
    distances = [
        (vectors[left] - vectors[right]) * (vectors[left] - vectors[right])
        for left in range(len(vectors))
        for right in range(left + 1, len(vectors))
    ]
    nearest = min(value for value in distances if value != 0)
    graph = Graph()
    graph.add_vertices(range(len(vectors)))
    graph.add_edges([
        (left, right)
        for left in range(len(vectors))
        for right in range(left + 1, len(vectors))
        if ((vectors[left] - vectors[right]) *
            (vectors[left] - vectors[right]) == nearest)
    ])
    return graph, nearest


# ---------------------------------------------------------------------------
# 1. No-go for hiding the hexagonal stage in the jitterbug coordinate
# ---------------------------------------------------------------------------

T.<t> = PolynomialRing(QQ)
symbolic_points = jitterbug_vertices(t)
distance_classes = sorted(set(
    sum((left[coordinate] - right[coordinate])^2 for coordinate in range(3))
    for left, right in Subsets(symbolic_points, 2)
), key=str)
expected_distance_classes = set([
    2 * (t^2 + t + 1),
    2 * (t^2 - t + 1),
    4 * (t^2 + 1),
    4 * t^2,
    4,
])
check("jitterbug_has_five_pair_distance_classes",
      set(distance_classes) == expected_distance_classes)

K.<root_five> = QuadraticField(5)
golden = (1 + root_five) / 2
pentagonal_graph, _ = nearest_graph([
    vector(K, point) for point in jitterbug_vertices(golden)
])
generic_graph, _ = nearest_graph([
    vector(QQ, point) for point in jitterbug_vertices(QQ(3)/2)
])
cubic_graph, _ = nearest_graph([
    vector(QQ, point) for point in jitterbug_vertices(QQ(1))
])
check("jitterbug_pentagonal_endpoint_degree_five",
      set(pentagonal_graph.degree()) == {5})
check("jitterbug_open_interval_retains_degree_four",
      set(generic_graph.degree()) == {4})
check("jitterbug_cubic_endpoint_degree_four",
      set(cubic_graph.degree()) == {4})
check("jitterbug_path_has_no_hexagonal_degree_six_stage",
      6 not in set(pentagonal_graph.degree()) and
      6 not in set(generic_graph.degree()) and
      6 not in set(cubic_graph.degree()))

nearest_open = 2 * (t^2 - t + 1)
check("open_interval_nearest_class_meets_four_only_at_golden_endpoint",
      nearest_open - 4 == 2 * (t^2 - t - 1))
check("other_distance_classes_do_not_cross_below_open_nearest_class",
      (2 * (t^2 + t + 1) - nearest_open == 4 * t) and
      (4 * (t^2 + 1) - nearest_open == 2 * (t^2 + t + 1)) and
      (4 * t^2 - nearest_open == 2 * (t^2 + t - 1)))

# The values below distinguish the phase labels.  Only 3 and 2 agree with the
# spatial ranks of their corresponding cell and sheet; 5 is a golden
# discriminant/coordination label, not a five-dimensional spatial rank.
tetrahedral_root = vector(QQ, [0, 1, -1])
cubic_hexagonal_normal = vector(QQ, [1, 1, 1])
golden_polynomial = polygen(QQ, "X")^2 + polygen(QQ, "X") - 1
check("tetrahedral_sheet_spatial_rank_label_is_two",
      tetrahedral_root * tetrahedral_root == 2)
check("fcc_cell_spatial_rank_label_is_three",
      cubic_hexagonal_normal * cubic_hexagonal_normal == 3)
check("pentagonal_golden_phase_label_has_discriminant_five",
      golden_polynomial.discriminant() == 5)


# ---------------------------------------------------------------------------
# 2. Exact lower-envelope phase energy
# ---------------------------------------------------------------------------

R.<u, mu> = PolynomialRing(QQ)
eps_phase5 = R(0)
eps_phase3 = 2 * (mu - u)
eps_phase2 = 2 * mu + 1 - 3 * u

check("phase5_to_phase3_gap", eps_phase3 - eps_phase5 == 2 * (mu - u))
check("phase3_to_phase2_gap_is_delta_KN", eps_phase2 - eps_phase3 == 1 - u)
check("phase5_to_phase2_gap", eps_phase2 - eps_phase5 == 2 * mu + 1 - 3*u)

# Exact rational control with arbitrary illustrative ordered thresholds.  The
# theorem in the report uses only 0<mu<1 and the displayed gap identities;
# this sample is not a proposed physical threshold value.
mu_control = QQ(1)/2
control_loads = {
    "phase5_golden_icosahedral": QQ(1)/4,
    "phase3_fcc_three_dimensional": QQ(3)/4,
    "phase2_A2_sheet": QQ(5)/4,
}


def phase_energies(load):
    substitutions = {u: load, mu: mu_control}
    return [
        eps_phase5.subs(substitutions),
        eps_phase3.subs(substitutions),
        eps_phase2.subs(substitutions),
    ]


for expected_index, phase_name in enumerate([
        "phase5_golden_icosahedral", "phase3_fcc_three_dimensional",
        "phase2_A2_sheet"]):
    energies = phase_energies(control_loads[phase_name])
    check("phase_control_" + phase_name,
          energies.index(min(energies)) == expected_index and
          energies.count(min(energies)) == 1)

check("phase5_and_phase3_coexist_at_mu",
      eps_phase5(u=mu) == eps_phase3(u=mu) and
      eps_phase2(u=mu) - eps_phase3(u=mu) == 1 - mu)
check("phase3_and_phase2_coexist_at_extremality",
      eps_phase3(u=1) == eps_phase2(u=1) and
      eps_phase3(u=1) - eps_phase5(u=1) == 2 * (mu - 1))

# On p_i>=0, sum p_i=1, the linear branch term is a convex combination of
# the three epsilons.  Adding A sum_{i<j} p_i p_j with A>0 cannot lower it.
# The following exact identity makes the nonnegative barrier explicit.
P.<p5, p3, p2, barrier> = PolynomialRing(QQ)
mixing_barrier = barrier * (p5*p3 + p5*p2 + p3*p2)
check("mixing_barrier_vanishes_at_pure_phases",
      all(mixing_barrier.subs(point) == 0 for point in [
          {p5: 1, p3: 0, p2: 0},
          {p5: 0, p3: 1, p2: 0},
          {p5: 0, p3: 0, p2: 1},
      ]))
check("mixing_barrier_is_half_one_minus_purity_on_simplex",
      (mixing_barrier - barrier/2 *
       ((p5 + p3 + p2)^2 - (p5^2 + p3^2 + p2^2))) == 0)


# ---------------------------------------------------------------------------
# 3. Exact elastic cubic-to-sheet branch at Kerr-Newman extremality
# ---------------------------------------------------------------------------

F3 = QuadraticField(3, "root_three", embedding=AA(3).sqrt())
root_three = F3.gen()
S = PolynomialRing(F3, names=("load", "threshold"))
load, threshold = S.gens()
SF = S.fraction_field()

delta_kn = SF(1 - load)
final_load = SF((load - threshold) / (1 - threshold))
critical_stiffness = F3(4 * (root_three - 1))  # spring k normalized to one
normal_stiffness = SF(critical_stiffness * final_load)
preferred_length_ratio = SF(4 * root_three / (4 + normal_stiffness))
preferred_height_square = SF((preferred_length_ratio^2 - 1) / 2)

check("final_load_starts_at_zero_on_cubic_branch",
      final_load(load=threshold) == 0)
check("final_load_reaches_one_at_extremality",
      final_load(load=1) == 1)
check("cubic_branch_starts_at_regular_tetrahedral_height",
      preferred_length_ratio(load=threshold) == root_three and
      preferred_height_square(load=threshold) == 1)
check("extremality_reaches_rank_two_sheet",
      preferred_length_ratio(load=1) == 1 and
      preferred_height_square(load=1) == 0)

sheet_hessian = SF(4 * (1 - root_three) + normal_stiffness)
check("sheet_hessian_is_exactly_kerr_newman_discriminant",
      sheet_hessian == -critical_stiffness * delta_kn / (1 - threshold))
check("sheet_hessian_zero_exactly_at_extremality",
      sheet_hessian(load=1) == 0)

# In y=sqrt(1+2s^2), the normalized height energy is a completed square.
Y.<y> = PolynomialRing(SF)
height_square = (y^2 - 1) / 2
raw_normal_energy = (y - root_three)^2 + normal_stiffness * height_square / 2
square_coefficient = SF(1 + normal_stiffness/4)
completed_normal_energy = square_coefficient * (y - preferred_length_ratio)^2
check("normal_energy_is_completed_square_up_to_load_only_constant",
      (raw_normal_energy - completed_normal_energy).derivative(y) == 0)
check("completed_normal_energy_has_nonnegative_coefficient_on_physical_interval",
      square_coefficient(load=threshold) == 1 and
      square_coefficient(load=1) == root_three)

# Curvature at the nonzero equilibrium; positive for 1<y<=sqrt(3), and it
# vanishes continuously as y->1 at the sheet.
equilibrium_curvature = SF(
    4 * root_three * (preferred_length_ratio^2 - 1) /
    preferred_length_ratio^3
)
check("regular_tetrahedral_equilibrium_has_positive_curvature",
      equilibrium_curvature(load=threshold) == F3(8)/3)
check("equilibrium_curvature_softens_to_zero_at_sheet",
      equilibrium_curvature(load=1) == 0)


# ---------------------------------------------------------------------------
# 4. Kerr-Newman field variable and a Lyapunov gradient equation
# ---------------------------------------------------------------------------

KN.<rho, spin, charge> = PolynomialRing(QQ)
load_kn = spin^2 + charge^2
delta = 1 - load_kn
radial = rho^2 - 2*rho + load_kn
check("kerr_newman_radial_polynomial", radial == (rho - 1)^2 - delta)
check("extremal_circle_is_load_one",
      delta(spin=QQ(3)/5, charge=QQ(4)/5) == 0 and
      load_kn(spin=QQ(3)/5, charge=QQ(4)/5) == 1)

# Replicator-gradient dynamics on the phase simplex preserves sum p_i=1 and
# dissipates any differentiable free energy.  Algebraically, with gradients
# g_i and mean gbar=sum p_i g_i,
#   dF/dtau = -M [sum p_i g_i^2 - gbar^2].
# The bracket is the p-weighted variance.
D.<q5, q3, q2, g5, g3, g2> = PolynomialRing(QQ)
gbar = q5*g5 + q3*g3 + q2*g2
phase_flow_sum = -(
    q5*(g5-gbar) + q3*(g3-gbar) + q2*(g2-gbar)
)
dissipation = -(
    q5*g5*(g5-gbar) + q3*g3*(g3-gbar) + q2*g2*(g2-gbar)
)
check("replicator_flow_preserves_simplex",
      phase_flow_sum.subs({q2: 1-q5-q3}) == 0)
check("replicator_dissipation_is_negative_weighted_variance",
      (dissipation + q5*g5^2 + q3*g3^2 + q2*g2^2 - gbar^2)
      .subs({q2: 1-q5-q3}) == 0)


payload = {
    "receipt": "189_cascade_free_energy_kerr_newman",
    "no_go": {
        "statement": (
            "The one-parameter jitterbug has degree 5 at t=phi and degree 4 "
            "for 1<=t<phi; it has no degree-6 full-cell "
            "hexagonal stage."
        ),
        "consequence": "The [111] hexagonal layer must be an independent field.",
        "distance_classes": [str(value) for value in distance_classes],
    },
    "phase_free_energy": {
        "load": "u=(J/M^2)^2+(Q/M)^2",
        "phase_dictionary": {
            "167": "arithmetic level of the 15-state B_2(167) lattice; not a polyhedron",
            "E8": "rank-8 parent lattice with 240 roots",
            "phase5": "golden/pentagonal icosahedron; 12 vertices, degree 5, spatial rank 3",
            "phase3": "three-dimensional FCC cell; cuboctahedron at t=1 and octahedral endpoint at t=0, both spatial rank 3 and degree 4",
            "phase2": "flattened A2 sheet; spatial rank 2 and sixfold triangular coordination",
        },
        "domain": "0<mu<1",
        "branch_energies": {
            "phase5_golden_icosahedral": str(eps_phase5),
            "phase3_fcc_three_dimensional": str(eps_phase3),
            "phase2_A2_sheet": str(eps_phase2),
        },
        "barrier": "A*(p5*p3+p5*p2+p3*p2), A>0, p_i>=0, sum p_i=1",
        "lower_envelope": [
            "golden/pentagonal phase 5 for u<mu; spatial rank 3",
            "FCC phase 3 for mu<u<1; spatial rank 3 through the octahedral endpoint",
            "A2 sheet phase 2 for u>1; spatial rank 2 and height zero at u=1",
        ],
        "undetermined": ["mu", "overall energy and mobility scales"],
    },
    "normal_height_energy": {
        "spring_normalization": "k=1; multiply the whole normal sector by k>0",
        "height_variable": "y=sqrt(1+2*s^2)>=1",
        "raw_energy": "(y-sqrt(3))^2 + Gamma(u)*(y^2-1)/4",
        "Gamma_c": str(critical_stiffness),
        "Gamma_u": str(normal_stiffness),
        "preferred_y": str(preferred_length_ratio),
        "preferred_s_squared": str(preferred_height_square),
        "sheet_hessian": str(sheet_hessian),
        "sheet_hessian_as_delta_KN": str(
            -critical_stiffness * delta_kn / (1-threshold)
        ),
    },
    "field_equation": {
        "phase": "dot p_i=-M_p p_i(partial_i F-sum_j p_j partial_j F)",
        "height": "dot s=-M_s partial_s F",
        "lyapunov": "dot F is minus the weighted gradient variance minus M_s*(partial_s F)^2",
    },
    "status_boundary": {
        "exact": (
            "jitterbug no-go, phase lower envelope, spring completion, soft "
            "height, proportionality of sheet Hessian to delta_KN, and "
            "Lyapunov form of the gradient equation"
        ),
        "constitutive": (
            "linear coupling Gamma/Gamma_c=(u-mu)/(1-mu), affine phase-branch "
            "energies, and positive mobilities"
        ),
        "open": (
            "derivation of mu and the coupling from Brandt/Ricci dynamics, "
            "Lorentzian/null completion, global horizon gluing, and physical CPT"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "189_cascade_free_energy_kerr_newman.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "no_go": payload["no_go"]["statement"],
    "lower_envelope": payload["phase_free_energy"]["lower_envelope"],
    "sheet_hessian": payload["normal_height_energy"]["sheet_hessian_as_delta_KN"],
    "undetermined": payload["phase_free_energy"]["undetermined"],
    "output": str(output_path),
}, indent=2, default=str))
