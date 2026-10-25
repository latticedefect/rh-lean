"""Exact icosahedral spatial symmetry of the specified E8 Voronoi model set.

Run with sage -python elser_voronoi_spatial_symmetry_check.py.
Two explicit signed-coordinate E8 automorphisms preserve the Chapter 4
parallel/perpendicular split and generate an order-60 spatial subgroup.
Their symmetric four-tensor commutant has only spatial and selected-axis
scalar coefficients.  The script does not construct a homogenized tensor.
"""

import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from sage.all import (QuadraticField, RootSystem, identity_matrix,
                      matrix, vector, ZZ)


HERE = Path(__file__).resolve().parent
K = QuadraticField(5, "s5")
s5 = K.gen()
phi = (1+s5)/2
phi_bar = (1-s5)/2
R = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi**2, 1/phi],
])
P = matrix(K, [
    [1, phi_bar, 0, -1, phi_bar, 0, 0, 0],
    [phi_bar, 0, 1, phi_bar, 0, -1, 0, 0],
    [0, 1, phi_bar, 0, -1, phi_bar, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_bar**2, 1/phi_bar],
])
assert R*P.transpose() == 0
assert R*R.transpose() == (5+s5)*identity_matrix(K, 4)
assert P*P.transpose() == (5-s5)*identity_matrix(K, 4)

generator_data = [
    ("order5", (0, 2, 3, 5, 1, 4), (1, 1, 1, -1, 1, -1)),
    ("order3", (1, 2, 0, 4, 5, 3), (1, 1, 1, 1, 1, 1)),
]
root_set = {
    tuple(root[i] for i in range(8))
    for root in RootSystem(["E", 8]).ambient_space().roots()
}
assert len(root_set) == 240
generators = []
records = []
for name, perm, signs in generator_data:
    M = matrix(ZZ, 8, 8, 0)
    for i in range(6):
        M[perm[i], i] = signs[i]
    M[6, 6] = M[7, 7] = 1
    assert M*M.transpose() == identity_matrix(ZZ, 8)
    assert sum(x == -1 for x in signs) % 2 == 0
    assert {
        tuple((M*vector(K, root))[i] for i in range(8))
        for root in root_set
    } == root_set
    O = R*M*R.transpose()/(5+s5)
    O_perp = P*M*P.transpose()/(5-s5)
    assert R*M == O*R
    assert P*M == O_perp*P
    assert O*O.transpose() == identity_matrix(K, 4)
    assert O_perp*O_perp.transpose() == identity_matrix(K, 4)
    assert all(O[3, i] == O[i, 3] == 0 for i in range(3))
    assert O[3, 3] == 1
    order = next(n for n in range(1, 61)
                 if M**n == identity_matrix(ZZ, 8))
    assert order == (5 if name == "order5" else 3)
    generators.append((M, O))
    records.append({
        "name": name,
        "coordinate_permutation": list(perm),
        "coordinate_signs": list(signs),
        "order": order,
        "induced_physical_matrix": str(O),
        "root_set_preserved": True,
        "voronoi_window_preserved": True,
    })

I8 = identity_matrix(ZZ, 8)
seen = {tuple(I8.list()): I8}
frontier = [I8]
while frontier:
    current = frontier.pop()
    for generator, _ in generators:
        for candidate in (current*generator, current*generator.transpose()):
            key = tuple(candidate.list())
            if key not in seen:
                seen[key] = candidate
                frontier.append(candidate)
assert len(seen) == 60
orders = Counter()
for M in seen.values():
    power = I8
    for n in range(1, 61):
        power = power*M
        if power == I8:
            orders[n] += 1
            break
assert orders == Counter({1: 1, 2: 15, 3: 20, 5: 24})

# Compare the same subgroup with the rotated D4/FCC witness used by the
# conditional photon action.  It is a selected 24-root subset, not the
# full unit-root graph whose symmetry was just certified.
axes = [
    vector(K, [1, K(1)/2, -(s5+1)/4, (s5-1)/4]),
    vector(K, [1, -K(1)/2, (s5+1)/4, (1-s5)/4]),
    vector(K, [0, -K(1)/2, (3-s5)/4, (s5+3)/4]),
    vector(K, [0, -s5/2, -(s5+1)/4, (1-s5)/4]),
]
assert matrix(K, [[x.dot_product(y) for y in axes] for x in axes]) \
       == 2*identity_matrix(K, 4)


def star(basis_axes):
    return frozenset(
        tuple(si*x+sj*y)
        for x, y in combinations(basis_axes, 2)
        for si, sj in product((-1, 1), repeat=2)
    )


d4_star = star(axes)
fcc_star = star(axes[:3])
assert len(d4_star) == 24 and len(fcc_star) == 12
inner_shell = {
    tuple(y) for root in root_set
    for y in [R*vector(K, root)]
    if y.dot_product(y) == 4
}
assert len(inner_shell) == 120
assert d4_star <= inner_shell and fcc_star <= inner_shell
d4_orbit = set()
fcc_orbit = set()
selected_axis_orbit = set()
for M in seen.values():
    O = R*M*R.transpose()/(5+s5)
    d4_orbit.add(frozenset(
        tuple(O*vector(K, v)) for v in d4_star
    ))
    fcc_orbit.add(frozenset(
        tuple(O*vector(K, v)) for v in fcc_star
    ))
    selected_axis_orbit.add(frozenset((
        tuple(O*axes[3]), tuple(-O*axes[3])
    )))
assert len(d4_orbit) == 20
assert len(fcc_orbit) == 60
assert len(selected_axis_orbit) == 60
assert len(seen)//len(d4_orbit) == 3
assert len(seen)//len(fcc_orbit) == 1
assert len(seen)//len(selected_axis_orbit) == 1
generator_star_intersections = []
for (M, O), record in zip(generators, records):
    d4_image = {tuple(O*vector(K, v)) for v in d4_star}
    fcc_image = {tuple(O*vector(K, v)) for v in fcc_star}
    generator_star_intersections.append({
        "name": record["name"],
        "D4_intersection": len(d4_star & d4_image),
        "FCC_intersection": len(fcc_star & fcc_image),
    })
assert generator_star_intersections == [
    {"name": "order5", "D4_intersection": 6, "FCC_intersection": 0},
    {"name": "order3", "D4_intersection": 0, "FCC_intersection": 0},
]

# The quadratic energy Hessian is symmetric.  Solve all invariance
# equations O^T A O = A over Q(sqrt(5)) for the two generators.
indices = [(i, j) for i in range(4) for j in range(i, 4)]
basis = []
for i, j in indices:
    E = matrix(K, 4, 4, 0)
    E[i, j] = E[j, i] = 1
    basis.append(E)
constraints = matrix(K, [
    [(O.transpose()*E*O-E)[i, j] for E in basis]
    for _, O in generators
    for i, j in indices
])
assert constraints.rank() == 8
assert constraints.right_kernel().dimension() == 2
spatial = matrix(K, 4, 4, 0)
for i in range(3):
    spatial[i, i] = 1
selected_axis = matrix(K, 4, 4, 0)
selected_axis[3, 3] = 1
assert all(O.transpose()*spatial*O == spatial and
           O.transpose()*selected_axis*O == selected_axis
           for _, O in generators)

report = {
    "scope": "exact spatial symmetry of the E8 Voronoi unit-root graph",
    "generators": records,
    "generated_group_order": len(seen),
    "element_order_census": {str(k): v for k, v in sorted(orders.items())},
    "selected_D4_star_orbit_size": len(d4_orbit),
    "selected_D4_star_stabilizer_size": len(seen)//len(d4_orbit),
    "selected_FCC_star_orbit_size": len(fcc_orbit),
    "selected_FCC_star_stabilizer_size": len(seen)//len(fcc_orbit),
    "rotated_candidate_time_axis_orbit_size_up_to_sign":
        len(selected_axis_orbit),
    "rotated_candidate_time_axis_stabilizer_size_up_to_sign":
        len(seen)//len(selected_axis_orbit),
    "generator_star_intersections": generator_star_intersections,
    "symmetric_tensor_constraint_rank": constraints.rank(),
    "symmetric_tensor_commutant_dimension": 2,
    "commutant_basis": ["diag(1,1,1,0)", "diag(0,0,0,1)"],
    "homogenized_tensor_existence_proved": False,
    "all_checks_pass": True,
}
(HERE / "elser_voronoi_spatial_symmetry.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: two E8 automorphisms preserve the Voronoi window and generate 60 elements")
print("PASS: any invariant symmetric four-tensor is diag(c_s,c_s,c_s,c_t)")
print("PASS: selected D4/FCC stars have distinct 20/60-element orbits")
