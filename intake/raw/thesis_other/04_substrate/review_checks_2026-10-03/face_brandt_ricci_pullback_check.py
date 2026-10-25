"""Exact Ricci and involution-source pullbacks through receipt-187 face map.

Rebuild the eight cuboctahedron triangular faces and their antipode,
read the source-hashed 15x8 face-to-Brandt intertwiner, and use the
same level-167 Ollivier-Ricci / golden-load tangents as the canonical
gravity check. Distinguish raw adjacency from the degree-tracking
Laplacian, then restrict to the rational B-invariant photon+golden
core. This is a conditional face-space operator test, not a Maxwell
cochain or physical graviton/QED derivation.
Run with sage -python face_brandt_ricci_pullback_check.py.
"""

import hashlib
import importlib.util
import json
from pathlib import Path

from sage.all import (
    AA, QQ, diagonal_matrix, identity_matrix, matrix,
    vector, zero_matrix,
)


HERE = Path(__file__).resolve().parent
THESIS = HERE.parents[1]
source = HERE.parent / "sage/187_turok_face_brandt_intertwiner.sage"
receipt = HERE.parent / "sage/_out/187_turok_face_brandt_intertwiner.json"
data = json.loads(receipt.read_text())
assert data["all_pass"]
assert data["source_sha256"] == hashlib.sha256(source.read_bytes()).hexdigest()
I = matrix(QQ, data["witness"]["matrix"])
assert I.dimensions() == (15, 8) and I.rank() == 6

ricci_path = (
    THESIS / "12_cosmology_gravity/review_checks_2026-10-02"
    / "involution_ricci_matter_source_check.py"
)
spec = importlib.util.spec_from_file_location("source_ricci", ricci_path)
ricci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ricci)
B, W, G = ricci.B, ricci.W, ricci.G
T = ricci.ricci_Bdot
ones15 = vector(QQ, [1]*15)
ones8 = vector(QQ, [1]*8)
assert I*ones8 == ones15

# Rebuild receipt 187's face ordering independently from the 12
# cuboctahedron vertices and equilateral triangle criterion.
vertices = set()
for a in (1, -1):
    for b in (1, -1):
        for vertex in ((a, b, 0), (0, a, b), (b, 0, a)):
            vertices.add(vertex)
vertices = sorted(vertices)
vectors = [vector(QQ, vertex) for vertex in vertices]
faces = []
for first in range(12):
    for second in range(first+1, 12):
        for third in range(second+1, 12):
            pairs = ((first, second), (first, third), (second, third))
            if all(
                (vectors[i]-vectors[j])*(vectors[i]-vectors[j]) == 2
                for i, j in pairs
            ):
                faces.append(tuple(sorted(
                    (vertices[first], vertices[second], vertices[third])
                )))
faces = sorted(faces)
assert len(faces) == 8
index = {face: i for i, face in enumerate(faces)}
A = zero_matrix(QQ, 8)
for i, face in enumerate(faces):
    antipode = tuple(sorted(
        tuple(-x for x in vertex) for vertex in face
    ))
    A[index[antipode], i] = 1
assert A*A == identity_matrix(QQ, 8)
assert W*I == I*A

# The raw adjacency tangent loses the constant Ward mode.
# Its contemporaneous degree correction restores it.
degree_dot = diagonal_matrix(QQ, list(T*ones15))
Ldot = degree_dot-T
assert Ldot*ones15 == 0*ones15
assert G*T == T.transpose()*G
assert G*Ldot == Ldot.transpose()*G
M_adj = I.transpose()*G*T*I
M_lap = I.transpose()*G*Ldot*I
for operator in (M_adj, M_lap):
    assert operator == operator.transpose()
    assert A.transpose()*operator*A == operator
assert M_adj*ones8 != 0*ones8
assert M_lap*ones8 == 0*ones8
assert (I.rank(), M_adj.rank(), M_lap.rank()) == (6, 6, 5)


def inertia(operator):
    roots = operator.charpoly().roots(ring=AA)
    return [
        sum(mult for value, mult in roots if value > 0),
        sum(mult for value, mult in roots if value < 0),
        sum(mult for value, mult in roots if value == 0),
    ]


assert inertia(M_adj) == [3, 3, 2]
assert inertia(M_lap) == [2, 3, 3]
P_even = (identity_matrix(QQ, 8)+A)/2
P_odd = (identity_matrix(QQ, 8)-A)/2
assert (P_even*M_lap*P_even).rank() == 3
assert (P_odd*M_lap*P_odd).rank() == 2
assert P_even*M_lap*P_odd == zero_matrix(QQ, 8)

# The earlier rational B-invariant face core is exactly photon plus the
# two-dimensional W-odd golden sector. The degree-tracking tangent kills
# its uniform photon and acts on its two odd modes.
x = B.charpoly().parent().gen()
golden = x*x+x-1
wild = B.charpoly() // ((x-3)*golden)
P_core = (wild.inverse_mod((x-3)*golden)*wild)(B)
assert P_core*P_core == P_core
I_core = P_core*I
assert I_core.rank() == 3 and I_core*ones8 == ones15
M_core = I_core.transpose()*G*Ldot*I_core
assert M_core.rank() == 2 and M_core*ones8 == 0*ones8
assert inertia(M_core) == [0, 2, 6]
core_variable = M_core.charpoly().parent().gen()
assert M_core.charpoly() == (
    core_variable**6*(
        core_variable*core_variable
        +QQ(83)/60*core_variable+QQ(137)/1200
    )
)

# The sourced golden-mode conductance tangent is not a scalar Ricci
# clock multiplier, even after projection to this two-mode core.
K = ricci.K
gold_T = ricci.golden_Bdot
onesK = vector(K, [1]*15)
gold_Ldot = diagonal_matrix(K, list(gold_T*onesK))-gold_T
P_core_K = P_core.change_ring(K)
I_core_K = P_core_K*I.change_ring(K)
G_K = G.change_ring(K)
M_gold = I_core_K.transpose()*G_K*gold_Ldot*I_core_K
assert M_gold.rank() == 2
gold_poly = M_gold.charpoly().factor()
assert M_gold*ones8.change_ring(K) == 0*ones8.change_ring(K)
commutator = (
    M_gold*M_core.change_ring(K)
    -M_core.change_ring(K)*M_gold
)
assert commutator.rank() == 2
gold_variable = M_gold.charpoly().parent().gen()
assert M_gold.charpoly() == (
    gold_variable**6*(
        gold_variable*gold_variable
        +(K(101)/40+K(23)/40*K.gen())*gold_variable
        +K(627)/800+K(159)/800*K.gen()
    )
)

# Negative control: a parity-preserving rescaling of all face-odd
# inputs remains a valid intertwiner and fixes the face constant, yet
# scales the two-mode form by four. Its precise coefficients therefore
# depend on receipt 187's unselected odd-channel normalization.
S = (3*identity_matrix(QQ, 8)-A)/2
assert S*A == A*S and S*ones8 == ones8
I_rescaled = I*S
assert W*I_rescaled == I_rescaled*A
M_core_rescaled = S.transpose()*M_core*S
assert M_core_rescaled == 4*M_core
assert M_core_rescaled.charpoly() != M_core.charpoly()

report = {
    "scope": "source-derived level-167 Ricci/golden-load pullback through receipt-187 face map",
    "intertwiner_rank": I.rank(),
    "raw_adjacency_face_rank_inertia": [M_adj.rank(), inertia(M_adj)],
    "raw_adjacency_face_constant_null": False,
    "degree_tracking_face_rank_inertia": [M_lap.rank(), inertia(M_lap)],
    "degree_tracking_face_constant_null": True,
    "degree_tracking_even_odd_ranks": [3, 2],
    "rational_B_invariant_core_rank": I_core.rank(),
    "core_Ricci_rank_inertia": [M_core.rank(), inertia(M_core)],
    "core_Ricci_characteristic_polynomial":
        str(M_core.charpoly().factor()),
    "core_golden_source_rank": M_gold.rank(),
    "core_golden_source_characteristic_polynomial":
        str(gold_poly),
    "core_Ricci_golden_source_commutator_rank": commutator.rank(),
    "odd_channel_rescaling_preserves_intertwiner_and_Ward": True,
    "odd_channel_rescaling_changes_core_coefficients": True,
    "Maxwell_cochain_or_level197_electron_map_derived": False,
    "all_checks_pass": True,
}
(HERE / "face_brandt_ricci_pullback.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: degree-tracking Ricci pullback restores face constant")
print("PASS: invariant core has two negative Ricci modes")
print("PASS: golden-load source changes their operator beyond a rate")
print("PASS: exact normalization control keeps physical status conditional")
