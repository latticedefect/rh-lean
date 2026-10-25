"""Does the folded E8 Weyl mirror act on the existing icosian Satake orbit?

Coordinates are transported from Bourbaki simple roots to the FKN icosian
simple roots by their exact Cartan matrices.  The input golden orbit is the
60-element reduced-trace/reduced-norm class of the existing icosian receipt.
"""

from sage.all import *
from collections import Counter
from itertools import permutations
from pathlib import Path
import hashlib
import json


checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


F = QuadraticField(5, "r5")
r5 = F.gen()
phi = (1 + r5) / 2
conj_phi = 1 - phi
a_plus = phi - 1
a_minus = -phi
H = QuaternionAlgebra(F, -1, -1)
i, j, k = H.gens()
h = F(1) / 2

# FKN (5.69), copied from the existing exact icosian receipt.
basis = [
    h * (-conj_phi - phi*i - k),
    h * (-conj_phi*i - phi*j + k),
    h * (i - conj_phi*j - phi*k),
    h * (-phi*i + j + phi**2*k),
    h * (phi*i + j - phi**2*k),
    h * (i - phi**2*j + phi*k),
    h * (1 - phi**2*i - phi*k),
    h * (-i - conj_phi*j + phi*k),
]


def key(v):
    return tuple(v.coefficient_tuple())


def flat(v):
    return vector(QQ,[c for x in key(v) for c in F(x).list()])


coordinate_matrix = matrix(QQ,[flat(v) for v in basis])
coordinate_inverse = coordinate_matrix.inverse()


def coords(v):
    return flat(v)*coordinate_inverse


def e8_ip(v, w):
    c0, c1 = F((v*w.conjugate() + w*v.conjugate())[0]).list()
    return QQ(c0 - c1)


C = matrix(ZZ, 8, 8, lambda m, n: e8_ip(basis[m], basis[n]))
A = CartanMatrix(["E", 8])
check("fkn_basis_is_even_unimodular", C.det() == 1 and all(C[z,z] == 2 for z in range(8)))
matches = [p for p in permutations(range(8))
           if all(C[p[m], p[n]] == A[m,n] for m in range(8) for n in range(8))]
check("unique_bourbaki_to_fkn_simple_root_map", len(matches) == 1)
p = matches[0]


def reflect(v, fkn_index):
    b = basis[fkn_index]
    return v - e8_ip(v, b)*b


bourbaki_pairs = [(2,5), (4,6), (3,7), (1,8)]


def folded_mirror(v, pair):
    m, n = pair
    return reflect(reflect(v, p[m-1]), p[n-1])


# Rebuild the two E8 shells independently of the saved JSON.
roots = {key(v) for v in basis + [-v for v in basis]}
frontier = [H(v) for v in roots]
while frontier:
    following = []
    for v in frontier:
        for b in basis:
            image = v - e8_ip(v,b)*b
            if key(image) not in roots:
                roots.add(key(image))
                following.append(image)
    frontier = following
R = [H(v) for v in sorted(roots)]
check("root_shell_rebuilt_240", len(R) == 240 and all(e8_ip(v,v) == 2 for v in R))
check("four_mirrors_preserve_fkn_root_shell",
      all({key(folded_mirror(v,pair)) for v in R} == roots for pair in bourbaki_pairs))

shell4 = set()
for v in R:
    for w in R:
        if e8_ip(v,w) == 0:
            shell4.add(key(v+w))
S4 = [H(v) for v in sorted(shell4)]
check("second_shell_rebuilt_2160", len(S4) == 2160 and all(e8_ip(v,v) == 4 for v in S4))
check("four_mirrors_preserve_fkn_second_shell",
      all({key(folded_mirror(v,pair)) for v in S4} == shell4 for pair in bourbaki_pairs))

alpha = H([a_plus/2, F(1)/2, -phi/2, -1])
golden_plus = [v for v in S4 if v.reduced_norm() == 2 and v.reduced_trace() == a_plus]
golden_minus = [v for v in S4 if v.reduced_norm() == 2 and v.reduced_trace() == a_minus]
sets = {"plus": {key(v) for v in golden_plus}, "minus": {key(v) for v in golden_minus}}
check("existing_golden_element_and_60_60_orbits",
      key(alpha) in sets["plus"] and len(golden_plus) == len(golden_minus) == 60 and
      alpha.reduced_norm() == 2 and alpha.reduced_trace() == a_plus)

image_data = []
for pair in bourbaki_pairs:
    images = [folded_mirror(v,pair) for v in golden_plus]
    same = sum(key(v) in sets["plus"] for v in images)
    conjugate = sum(key(v) in sets["minus"] for v in images)
    image_data.append({
        "bourbaki_pair": pair,
        "alpha_image": str(folded_mirror(alpha,pair)),
        "alpha_image_e8_norm": str(e8_ip(folded_mirror(alpha,pair),folded_mirror(alpha,pair))),
        "alpha_image_reduced_trace": str(folded_mirror(alpha,pair).reduced_trace()),
        "alpha_image_reduced_norm": str(folded_mirror(alpha,pair).reduced_norm()),
        "plus_orbit_size": len(images),
        "images_in_same_trace_norm_class": same,
        "images_in_conjugate_trace_norm_class": conjugate,
        "reduced_trace_distribution": {str(t): n for t,n in Counter(v.reduced_trace() for v in images).items()},
        "reduced_norm_distribution": {str(t): n for t,n in Counter(v.reduced_norm() for v in images).items()},
    })
check("all_golden_orbit_images_retain_e8_squared_norm_four",
      all(row["plus_orbit_size"] == 60 for row in image_data) and
      all(e8_ip(folded_mirror(v,pair),folded_mirror(v,pair)) == 4
          for pair in bourbaki_pairs for v in golden_plus))
check("first_three_folded_mirrors_fix_golden_local_phase",
      all(row["images_in_same_trace_norm_class"] == 60 and
          row["images_in_conjugate_trace_norm_class"] == 0 for row in image_data[:3]))
check("fourth_mirror_does_not_exchange_golden_places",
      image_data[3]["images_in_same_trace_norm_class"] == 5 and
      image_data[3]["images_in_conjugate_trace_norm_class"] == 0)
quat_basis = [H(1), i, j, k]
mirror_algebra_status = []
for pair in bourbaki_pairs:
    fixes_one = folded_mirror(H(1),pair) == H(1)
    F_linear = all(folded_mirror(phi*v,pair) == phi*folded_mirror(v,pair) for v in quat_basis)
    automorphism = all(folded_mirror(v*w,pair) == folded_mirror(v,pair)*folded_mirror(w,pair)
                       for v in quat_basis for w in quat_basis)
    anti_automorphism = all(folded_mirror(v*w,pair) == folded_mirror(w,pair)*folded_mirror(v,pair)
                            for v in quat_basis for w in quat_basis)
    mirror_algebra_status.append({"pair":pair, "fixes_one":fixes_one, "F_linear":F_linear,
                                  "automorphism":automorphism, "anti_automorphism":anti_automorphism})
check("first_three_are_F_linear_quaternion_anti_automorphisms",
      all(row["fixes_one"] and row["F_linear"] and row["anti_automorphism"] and
          not row["automorphism"] for row in mirror_algebra_status[:3]))
check("fourth_is_not_quaternion_algebra_symmetry",
      mirror_algebra_status[3]["F_linear"] and not mirror_algebra_status[3]["fixes_one"] and
      not mirror_algebra_status[3]["automorphism"] and
      not mirror_algebra_status[3]["anti_automorphism"])
check("first_three_preserve_trace_norm_on_second_shell",
      all(folded_mirror(v,pair).reduced_trace() == v.reduced_trace() and
          folded_mirror(v,pair).reduced_norm() == v.reduced_norm()
          for pair in bourbaki_pairs[:3] for v in S4))


def Q_action(v):
    return folded_mirror(folded_mirror(v,bourbaki_pairs[1]),bourbaki_pairs[0])


check("fivefold_product_is_quaternion_algebra_automorphism",
      Q_action(H(1)) == H(1) and
      all(Q_action(phi*v) == phi*Q_action(v) for v in quat_basis) and
      all(Q_action(v*w) == Q_action(v)*Q_action(w) for v in quat_basis for w in quat_basis))
R5 = matrix(QQ,[coords(Q_action(v)) for v in basis])
Sgold = matrix(QQ,[coords(a_plus*v) for v in basis])
check("integral_E8_fivefold_and_golden_scalar_matrices",
      all(c in ZZ for c in R5.list()+Sgold.list()) and
      R5**5 == identity_matrix(QQ,8) and Sgold*Sgold+Sgold == identity_matrix(QQ,8))
check("fivefold_commutes_with_golden_shell_generator",
      R5*C*R5.transpose() == C and R5*Sgold == Sgold*R5)
unseen = set(sets["plus"])
Q_cycles = []
while unseen:
    start = H(min(unseen))
    cycle = []
    current = start
    while key(current) not in {key(z) for z in cycle}:
        cycle.append(current)
        unseen.discard(key(current))
        current = Q_action(current)
    check("q_cycle_closes_at_start_%s" % len(Q_cycles), key(current) == key(start))
    Q_cycles.append(cycle)
Q_cycle_lengths = Counter(len(cycle) for cycle in Q_cycles)
check("q_is_order_five_on_golden_class", sum(len(c) for c in Q_cycles) == 60 and
      set(Q_cycle_lengths).issubset({1,5}) and
      all(key(Q_action(v)) in sets["plus"] for v in golden_plus))
check("q_preserves_conjugate_golden_class", {key(Q_action(v)) for v in golden_minus} == sets["minus"])
unseen_minus = set(sets["minus"])
Q_minus_cycles = []
while unseen_minus:
    start = H(min(unseen_minus))
    cycle = []
    current = start
    while key(current) not in {key(z) for z in cycle}:
        cycle.append(current)
        unseen_minus.discard(key(current))
        current = Q_action(current)
    check("q_conjugate_cycle_closes_%s" % len(Q_minus_cycles), key(current) == key(start))
    Q_minus_cycles.append(cycle)
Q_minus_cycle_lengths = Counter(len(cycle) for cycle in Q_minus_cycles)
check("conjugate_class_has_twelve_pentagons", Q_minus_cycle_lengths == Counter({5:12}))

units = [v for v in R if v.reduced_norm() == 1]
norm2 = [v for v in S4 if v.reduced_norm() == 2]
remaining = {key(v) for v in norm2}
right_unit_orbit_index = {}
right_unit_orbits = []
while remaining:
    rep = H(min(remaining))
    orbit = {key(rep*u) for u in units}
    check("right_unit_orbit_%s_has_120" % len(right_unit_orbits), len(orbit) == 120 and orbit <= remaining)
    for v in orbit:
        right_unit_orbit_index[v] = len(right_unit_orbits)
    right_unit_orbits.append(orbit)
    remaining -= orbit
check("five_right_unit_orbits_rebuilt", len(units) == 120 and len(norm2) == 600 and
      len(right_unit_orbits) == 5 and len(right_unit_orbit_index) == 600)
unit_orbit_permutation = [right_unit_orbit_index[key(Q_action(H(min(orbit))))]
                          for orbit in right_unit_orbits]
check("q_permutes_five_local_right_unit_classes",
      sorted(unit_orbit_permutation) == list(range(5)) and
      all(right_unit_orbit_index[key(Q_action(H(v)))] == unit_orbit_permutation[index]
          for index, orbit in enumerate(right_unit_orbits) for v in orbit))
def class_cycle(start):
    out = []
    current = start
    while current not in out:
        out.append(current)
        current = unit_orbit_permutation[current]
    return out, current


check("q_is_a_five_cycle_on_local_classes",
      all(len(class_cycle(i)[0]) == 5 and class_cycle(i)[1] == i for i in range(5)))
check("q_cycles_through_all_five_local_classes",
      all(len({right_unit_orbit_index[key(v)] for v in cycle}) == 5 for cycle in Q_cycles + Q_minus_cycles))
cycle_unit_profiles = Counter(tuple(sorted(Counter(right_unit_orbit_index[key(v)] for v in cycle).values()))
                              for cycle in Q_cycles)

B = matrix(QQ, BrandtModule(167).hecke_matrix(2))
charpoly = B.charpoly().change_ring(F)
fourth_traces = sorted({v.reduced_trace() for v in
                        [folded_mirror(z, bourbaki_pairs[3]) for z in golden_plus]})
spectral_trace_hits = {str(tr): bool(charpoly(tr) == 0) for tr in fourth_traces}
check("existing_golden_trace_is_in_brandt_spectrum", charpoly(a_plus) == 0 and charpoly(a_minus) == 0)
check("fourth_mirror_has_no_full_level167_phase_action",
      len(fourth_traces) == 8 and sum(spectral_trace_hits.values()) == 1 and
      spectral_trace_hits[str(a_plus)] and
      image_data[3]["images_in_conjugate_trace_norm_class"] == 0)

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
project = source.parents[2]
inputs = [
    project / "experiments/sage/icosian_cm_chemical_bridge.sage",
    project / "04_substrate/sage/214_e8_h4_involution_mirror.sage",
    project / "E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md",
    project / "notes/Turok Correspondance/notebooks/137_chemical_potentials_and_heights.sage",
]
payload = {
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(c["passed"] for c in checks),
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "input_sha256": {str(v.relative_to(project)): hashlib.sha256(v.read_bytes()).hexdigest() for v in inputs},
    "bourbaki_to_fkn_zero_based": list(p),
    "mirror_quaternion_algebra_status": mirror_algebra_status,
    "fivefold_E8_matrix_row_basis": [[int(t) for t in row] for row in R5.rows()],
    "golden_scalar_E8_matrix_row_basis": [[int(t) for t in row] for row in Sgold.rows()],
    "golden_plus_to_mirror_images": image_data,
    "golden_q_cycle_lengths": {str(n): int(c) for n,c in Q_cycle_lengths.items()},
    "golden_conjugate_q_cycle_lengths": {str(n): int(c) for n,c in Q_minus_cycle_lengths.items()},
    "q_permutation_of_five_right_unit_classes": unit_orbit_permutation,
    "q_cycle_right_unit_profiles": {str(profile): int(c) for profile,c in cycle_unit_profiles.items()},
    "fourth_mirror_trace_in_level167_spectrum": spectral_trace_hits,
    "scope": "Tests the four folded Weyl mirrors on the existing 60-element icosian golden trace/norm class. "
             "No induced action on the level-167 Brandt graph, Hartnoll-Yang Maaß states, or Heegner points.",
}
output = source.parent / "_out" / "215_e8_mirror_on_icosian_hartnoll.json"
output.write_text(json.dumps(payload, indent=2) + "\n")
print(json.dumps({"checks": len(checks), "all_pass": payload["all_pass"], "output": str(output)}))
