"""Retain the odd E8 direction lost by the golden Fricke quotient.

Reconstruct the exact eight-coordinate three-pair exchange U8 and rank-two
hexagon map Q8 from the saved Chapter 4 Fano receipt. U8 has determinant -1,
but Q8 U8=-Q8 has determinant +1 on its two-dimensional image. The sum of
the three odd pair differences is in ker Q8; appending its dual row gives a
rank-three odd carrier on which U8 has determinant -1. The volume sign is
available as an orientation-pseudoscalar clock carrier, conditionally.
The projected W_gold=-I cannot conjugate a nontrivial SO(2) rotation to its
inverse; a golden reflection can, but is not the quotient of U8. The physical
clock/Maxwell map is not supplied by these finite identities.
Run with sage -python this file.
"""

import json
from pathlib import Path

from sage.all import (BrandtModule, PolynomialRing, QQ, QuadraticField,
                      identity_matrix, matrix, vector, zero_matrix)


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "sage/_out/fricke_two_fano_hexagon_2026_09_12.json"
LIFT = HERE.parent / "sage/_out/fricke_chiral_lift_2026_09_12.json"
data = json.loads(SOURCE.read_text())
lift = json.loads(LIFT.read_text())
assert data["all_pass"] and lift["coordinate_determinant"] == -1
points = [(0, 0, 0)]+[tuple(row) for row in data["point_order"]]
indices = {point: i for i, point in enumerate(points)}
assert len(points) == 8
axis = (0, 0, 1)


def flip(point):
    if point in ((0, 0, 0), axis):
        return point
    return tuple(a ^ b for a, b in zip(point, axis))


U8 = matrix(QQ, 8, 8, lambda i, j:
            1 if i == indices[flip(points[j])] else 0)
I8 = identity_matrix(QQ, 8)
assert U8*U8 == I8 and U8.transpose()*U8 == I8 and U8.det() == -1
Q7 = matrix(QQ, [[QQ(value) for value in row] for row in data["Q"]])
Q8 = zero_matrix(QQ, 2, 1).augment(Q7)
assert Q8.rank() == 2 and Q8*U8 == -Q8

pair_starts = ((1, 0, 0), (0, 1, 0), (1, 1, 0))
N = zero_matrix(QQ, 8, 3)
for column, point in enumerate(pair_starts):
    N[indices[point], column] = 1
    N[indices[flip(point)], column] = -1
assert N.transpose()*N == 2*identity_matrix(QQ, 3)
assert U8*N == -N
lost = N*vector(QQ, [1, 1, 1])
assert lost*lost == 6 and Q8*lost == 0*vector(QQ, [1, 1])
assert Q8*N != zero_matrix(QQ, 2, 3) and (Q8*N).rank() == 2

# Append the normalized dual of the one removed odd direction.
Q3 = Q8.stack(lost.row()/6)
assert Q3.rank() == 3 and Q3*U8 == -Q3
assert (Q3*N).det() != 0
assert (Q3*U8*N).det() == -(Q3*N).det()
assert (-identity_matrix(QQ, 2)).det() == 1
assert (-identity_matrix(QQ, 3)).det() == -1

B167 = matrix(QQ, BrandtModule(167).hecke_matrix(2))
W167 = matrix(QQ, BrandtModule(167).hecke_matrix(167))
Vgold = zero_matrix(QQ, 15, 2)
Vgold[4, 0] = 1
Vgold[6, 0] = -1
Vgold[7, 1] = 1
Vgold[8, 1] = -1
assert W167*Vgold == -Vgold
assert (Vgold*Q8).rank() == 2
assert W167*(Vgold*Q8) == (Vgold*Q8)*U8
assert B167*Vgold == Vgold*matrix(QQ, [[0, -1], [-1, -1]])

K = QuadraticField(5, "s5")
s5 = K.gen()
Ig = identity_matrix(K, 2)
A = matrix(K, [[0, -1], [-1, -1]])
Zg = (2*A+Ig)/s5
Jg = matrix(K, [[0, -1], [1, 0]])
Xg = Jg*Zg
assert Zg*Zg == Xg*Xg == Ig
assert Zg.det() == Xg.det() == -1
assert Zg*Jg*Zg == -Jg
assert (-Ig)*Jg*(-Ig) == Jg
assert Zg*Q8.change_ring(K) != Q8.change_ring(K)*U8.change_ring(K)

R = PolynomialRing(K, names=("c", "s"))
c, s = R.gens()
Rtheta = c*identity_matrix(R, 2)+s*matrix(R, Jg)
reflect = matrix(R, Zg)
Wgold = -identity_matrix(R, 2)
assert reflect*Rtheta*reflect == c*identity_matrix(R, 2)-s*matrix(R, Jg)
assert Wgold*Rtheta*Wgold == Rtheta

report = {
    "scope": "exact full-eight versus rank-two/rank-three Fricke orientation carriers for the conditional clock",
    "full_E8_exchange_determinant": int(U8.det()),
    "full_E8_exchange_odd_dimension": (U8+I8).right_nullity(),
    "rank_two_hexagon_map": Q8.rank(),
    "rank_two_quotient_determinant": int((-identity_matrix(QQ, 2)).det()),
    "lost_odd_vector": [str(value) for value in lost],
    "lost_odd_vector_norm_squared": str(lost*lost),
    "augmented_rank_three_carrier": Q3.rank(),
    "augmented_rank_three_determinant": int((-identity_matrix(QQ, 3)).det()),
    "augmented_volume_on_pair_differences": str((Q3*N).det()),
    "actual_Brandt_golden_Fricke_action": "-I_2",
    "projected_Fricke_inverts_SO2_clock_rotation": False,
    "independent_golden_reflection_inverts_SO2_clock_rotation": True,
    "golden_reflection_descends_from_U8_through_Q8": False,
    "clock_angle_identified_with_retained_orientation_pseudoscalar": False,
    "physical_Elser_Sloane_Maxwell_electron_orientation_map_derived": False,
    "all_checks_pass": True,
}
(HERE / "fricke_full_orientation_clock_carrier.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: full E8 Fricke exchange reverses orientation; golden pair does not")
print("PASS: the discarded odd line restores a rank-three orientation carrier")
print("PASS: projected Fricke cannot invert clock rotation without extra structure")
