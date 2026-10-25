# =============================================================================
# 175_jitterbug_channel_tangent_audit.sage
#
# Exact local audit of the two physical branch labels attached to
#
#     v(t) = {(+-1, +-t, 0) and cyclic permutations}.
#
# The thesis identifies t -> golden ratio with shear/EM and t -> 0 with
# compression/gravity.  This receipt asks a narrower mathematical question:
# are those two branches independent tangent directions at the t=1 saddle?
#
# Result: no.  The displayed jitterbug family is affine in one scalar t, so
# both endpoint displacements are collinear.  Its second moment is isotropic
# for every t; the first shape-sensitive discriminator occurs at fourth order.
# This does not negate the thesis's branch identification.  It says that a
# two-dimensional linear channel space needs the additional complex closure
# phase chi (or another explicitly defined lift), not t alone.
# =============================================================================

from sage.all import *
import json
from pathlib import Path

Rt.<t> = PolynomialRing(QQ)
K.<sqrt5> = QuadraticField(5)
golden = (1 + sqrt5) / 2


def jitterbug_vertices(parameter, ring):
    vertices = []
    for first, second, unused in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        for sign_first in [1, -1]:
            for sign_second in [1, -1]:
                vertex = [ring(0)] * 3
                vertex[first] = ring(sign_first)
                vertex[second] = ring(sign_second) * parameter
                vertices.append(vector(ring, vertex))
    return vertices


vertices = jitterbug_vertices(t, Rt)
vertices_at_one = [vector(Rt, [entry(t=1) for entry in vertex]) for vertex in vertices]
tangent = [vector(Rt, [entry.derivative(t) for entry in vertex]) for vertex in vertices]

# The family is exactly affine, not merely affine to first order.
for vertex, base, velocity in zip(vertices, vertices_at_one, tangent):
    assert vertex == base + (t - 1) * velocity

# Both named endpoint displacements lie on the same tangent line.
vertices_K = [vector(K, [K(entry) for entry in vertex(t=golden)]) for vertex in vertices]
base_K = [vector(K, [K(entry) for entry in base]) for base in vertices_at_one]
tangent_K = [vector(K, [K(entry) for entry in velocity]) for velocity in tangent]
compression_displacement = [-velocity for velocity in tangent_K]
shear_displacement = [(golden - 1) * velocity for velocity in tangent_K]
assert all(shear == -(golden - 1) * compression
           for shear, compression in zip(shear_displacement, compression_displacement))

# Exact second moment of the twelve vertices.
M2 = sum((vertex.column() * vertex.row() for vertex in vertices),
         matrix(Rt, 3, 3, 0))
assert M2 == 4 * (1 + t^2) * identity_matrix(Rt, 3)
trace_M2 = M2.trace()
normalized_M2 = M2 / trace_M2
assert normalized_M2 == identity_matrix(Rt, 3) / 3

# Consequently the traceless quadrupole/shear tensor vanishes identically.
quadrupole = M2 - (trace_M2 / 3) * identity_matrix(Rt, 3)
assert quadrupole == 0

# The fourth moment sees the change of shape.  Cubic symmetry makes every
# diagonal x_i^4 moment equal and every x_i^2 x_j^2 moment equal.
D4 = sum(vertex[0]^4 for vertex in vertices)
C22 = sum(vertex[0]^2 * vertex[1]^2 for vertex in vertices)
assert D4 == 4 * (1 + t^4)
assert C22 == 4 * t^2
A4 = D4 - 3 * C22
assert A4 == 4 * (t^4 - 3 * t^2 + 1)
assert A4(t=0) == 4
assert A4(t=1) == -4
assert K(A4(t=golden)) == 0
assert A4.derivative(t)(t=1) == -8

# The scalar size/breathing moment separates inward and outward motion, but
# together with A4 it still has differential rank one because both depend on t.
assert trace_M2 == 12 * (1 + t^2)
assert trace_M2.derivative(t)(t=1) == 24
observable_tangent = vector(QQ, [
    QQ(trace_M2.derivative(t)(t=1)),
    QQ(A4.derivative(t)(t=1)),
])
assert observable_tangent == vector(QQ, [24, -8])

output_path = Path(__file__).resolve().parent / "_out" / "175_jitterbug_channel_tangent_audit.json"
output_path.parent.mkdir(parents=True, exist_ok=True)
payload = {
    "receipt": "175_jitterbug_channel_tangent_audit",
    "checks": "exact",
    "jitterbug_parameter_dimension": int(1),
    "endpoint_displacements_collinear": True,
    "shear_over_compression_displacement_factor": str(-(golden - 1)),
    "second_moment": "4*(1+t^2)*I_3",
    "normalized_second_moment": "I_3/3",
    "traceless_quadrupole": "0",
    "fourth_order_anisotropy": "4*(t^4-3*t^2+1)",
    "A4_at_compression_t0": str(A4(t=0)),
    "A4_at_saddle_t1": str(A4(t=1)),
    "A4_at_shear_tgolden": str(K(A4(t=golden))),
    "observable_tangent_at_t1": [str(entry) for entry in observable_tangent],
    "interpretation_boundary": (
        "The named shear and compression endpoints are opposite branches of one "
        "t-coordinate.  A two-dimensional linear channel map requires the complex "
        "closure phase chi or another explicit lift."
    ),
}
output_path.write_text(json.dumps(payload, indent=2) + "\n")

print("175_jitterbug_channel_tangent_audit: exact checks passed")
print("jitterbug parameter dimension: 1")
print("endpoint displacements collinear: True")
print("second moment: 4*(1+t^2)*I_3")
print("normalized quadrupole: 0")
print("fourth-order anisotropy:", A4)
print("A4 at t=0,1,golden:", A4(t=0), A4(t=1), K(A4(t=golden)))
print("observable tangent (size, fourth anisotropy) at t=1:", observable_tangent)
print("Interpretation boundary: t alone does not furnish two independent")
print("linear channels; the complex closure phase chi must supply the lift.")
print("JSON:", output_path)
