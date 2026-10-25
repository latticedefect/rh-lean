"""Exact FCC-star witnesses for the displayed Elser--Sloane four-plane map.

Run with ``sage -python elser_fcc_star_slice_check.py``.  The test concerns
the first three displayed rows of R and one explicitly rotated D4 time axis.
"""

import json
import hashlib
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

from sage.all import QuadraticField, RootSystem, identity_matrix, matrix, polygen, vector


K = QuadraticField(5, "s5")
s5 = K.gen()
phi = (1 + s5) / 2
R = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi**2, 1/phi],
])
roots = [vector(K, root.to_vector())
         for root in RootSystem(["E", 8]).ambient_space().roots()]
assert len(roots) == 240


def antipodal_representatives(vectors):
    reps = []
    for v in vectors:
        if not any(v == u or v == -u for u in reps):
            reps.append(v)
    assert all(-v in vectors for v in reps)
    return reps


def maximum_allowed_clique(vectors, norm_squared):
    """Largest set of antipodal pairs with FCC-compatible cross products."""
    reps = antipodal_representatives(vectors)
    allowed = {K(0), norm_squared/2, -norm_squared/2}
    adjacent = {
        i: {j for j in range(len(reps)) if i != j
            and reps[i].dot_product(reps[j]) in allowed}
        for i in range(len(reps))
    }
    best = 0

    def visit(chosen, available):
        nonlocal best
        best = max(best, len(chosen))
        if len(chosen) + len(available) <= best:
            return
        for offset, i in enumerate(available):
            visit(chosen + (i,), [j for j in available[offset+1:]
                                  if j in adjacent[i]])

    visit((), list(range(len(reps))))
    return len(reps), best


fcc = []
for zero_axis in range(3):
    axes = [i for i in range(3) if i != zero_axis]
    for signs in product((-1, 1), repeat=2):
        v = [0, 0, 0]
        for axis, sign in zip(axes, signs):
            v[axis] = sign
        fcc.append(vector(K, v))
assert len(fcc) == 12
assert maximum_allowed_clique(fcc, K(2)) == (6, 6)
assert sum((v.column()*v.row() for v in fcc), matrix(K, 3, 3)) \
       == 8*identity_matrix(K, 3)

projected = [R * root for root in roots]
time_zero = [y for y in projected if y[3] == 0]
assert len(time_zero) == 60

# A four-axis D4 subsystem of the norm-four projected H4 shell.  Each axis has
# squared norm two, so the sums +/-axis_i +/-axis_j are norm-four D4 roots.
axes = [
    vector(K, [1, K(1)/2, -(s5+1)/4, (s5-1)/4]),
    vector(K, [1, -K(1)/2, (s5+1)/4, (1-s5)/4]),
    vector(K, [0, -K(1)/2, (3-s5)/4, (s5+3)/4]),
    vector(K, [0, -s5/2, -(s5+1)/4, (1-s5)/4]),
]
assert matrix(K, [[u.dot_product(v) for v in axes] for u in axes]) \
       == 2*identity_matrix(K, 4)

def pair_roots(basis):
    return {
        tuple(si*u+sj*v)
        for u, v in combinations(basis, 2)
        for si, sj in product((-1, 1), repeat=2)
    }

d4 = pair_roots(axes)
h4_inner = {tuple(y) for y in projected if y.dot_product(y) == 4}
assert len(h4_inner) == 120 and len(d4) == 24 and d4 <= h4_inner

def reflection_closure(simple_roots):
    closed = {tuple(v) for v in simple_roots}
    while True:
        reflected = {
            tuple(vector(K, v)-vector(K, v).dot_product(a)*a/2)
            for v in closed for a in simple_roots
        }
        if reflected <= closed:
            return frozenset(closed)
        closed |= reflected

central = next(y for y in projected if y.dot_product(y) == 4)
outer_candidates = [vector(K, v) for v in h4_inner
                    if central.dot_product(vector(K, v)) == -2]
d4_through_central = set()
for triple in combinations(outer_candidates, 3):
    if all(u.dot_product(v) == 0 for u, v in combinations(triple, 2)):
        subsystem = reflection_closure((central, *triple))
        if len(subsystem) == 24 and subsystem <= h4_inner:
            d4_through_central.add(subsystem)
assert len(d4_through_central) == 5

time_axis = axes[3]
fcc_witness = [vector(K, v) for v in pair_roots(axes[:3])]
assert len(fcc_witness) == 12
assert all(v.dot_product(time_axis) == 0 for v in fcc_witness)
assert maximum_allowed_clique(fcc_witness, K(4)) == (6, 6)
assert all(sum(v.dot_product(w) == 2 for w in fcc_witness) == 4
           for v in fcc_witness)
time_projector = time_axis.column()*time_axis.row()/2
spatial_projector = identity_matrix(K, 4)-time_projector
fcc_second = sum((v.column()*v.row() for v in fcc_witness), matrix(K, 4, 4))
assert fcc_second == 16*spatial_projector

# Wick continuation aligned with the D4/FCC time axis.  The full projected
# H4 shell moments are isotropic, so this changes their bilinear metric by
# conjugation while preserving the Hermitian norm.
z = polygen(K, "z")
L = K.extension(z*z+1, "ii")
ii = L.gen()
Pt = time_projector.change_ring(L)
I4 = identity_matrix(L, 4)
wick_aligned = I4+(ii-1)*Pt
wick_bar = I4+(-ii-1)*Pt
eta_aligned = I4-2*Pt
assert wick_aligned*wick_bar.transpose() == I4
assert wick_aligned*wick_aligned.transpose() == eta_aligned
assert eta_aligned*time_axis.change_ring(L) == -time_axis.change_ring(L)
assert all(eta_aligned*v.change_ring(L) == v.change_ring(L)
           for v in fcc_witness)

# The source-defined Voronoi window accepts the outer golden shell at the
# origin.  Read the independently exact-certified membership decisions, with
# their root-order hash, to test the witness at two accepted vertices.
support_path = Path(__file__).with_name("elser_voronoi_window_supports.json")
saved = json.loads(support_path.read_text())
root_text = json.dumps([[str(x) for x in root] for root in roots],
                       separators=(",", ":"))
assert saved["schema"] == "elser-voronoi-window-support-v1"
assert saved["root_order_sha256"] == hashlib.sha256(root_text.encode()).hexdigest()
outer_d4 = {tuple(phi*vector(K, v)) for v in d4}
outer_fcc = {tuple(phi*v) for v in fcc_witness}
assert outer_d4 <= {tuple(y) for y in projected}
window_overlap = {}
for name, expected_fcc in (("origin", 12), ("offcenter", 5)):
    accepted = {
        tuple(y) for y, record in zip(projected,
                                      saved["vertices"][name]["neighbors"])
        if record["inside"]
    }
    window_overlap[name] = {
        "D4": len(outer_d4 & accepted),
        "FCC": len(outer_fcc & accepted),
    }
    assert window_overlap[name]["FCC"] == expected_fcc
assert window_overlap["origin"]["D4"] == 24


def shell_report(images):
    groups = defaultdict(list)
    for y in images:
        v = vector(K, y[:3])
        norm_squared = v.dot_product(v)
        if norm_squared == 0:
            continue
        if v not in groups[norm_squared]:
            groups[norm_squared].append(v)
    report = []
    for norm_squared, vectors in groups.items():
        pairs, clique = maximum_allowed_clique(vectors, norm_squared)
        report.append({
            "spatial_norm_squared": str(norm_squared),
            "distinct_vectors": len(vectors),
            "antipodal_pairs": pairs,
            "largest_fcc_compatible_pair_set": clique,
        })
    assert all(row["largest_fcc_compatible_pair_set"] < 6
               for row in report)
    return sorted(report, key=lambda row: row["spatial_norm_squared"])


result = {
    "E8_roots": len(roots),
    "time_zero_roots": len(time_zero),
    "distinct_full_spatial_vectors": len({tuple(y[:3]) for y in projected}),
    "reference_FCC_pairs": 6,
    "time_zero_slice": shell_report(time_zero),
    "full_spatial_shadow": shell_report(projected),
    "rotated_D4_witness": {
        "axes": [[str(x) for x in axis] for axis in axes],
        "D4_root_count": len(d4),
        "D4_subsystems_through_one_root": len(d4_through_central),
        "FCC_spatial_root_count": len(fcc_witness),
        "FCC_neighbor_degree": 4,
        "FCC_second_moment": "16 * (I - time_axis*time_axis^T/2)",
        "aligned_Wick_metric": "I - time_axis*time_axis^T",
        "golden_scaled_Voronoi_window_overlap": window_overlap,
    },
}
print(json.dumps(result, indent=2))
