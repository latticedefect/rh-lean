"""Exact real packet split of the multiplicity-two golden space at P=251.

Selected prime-power tests run on the four-dimensional rational golden restriction.
The algebraic-real calculation only separates its four joint T2/T3 eigenlines.
Commutation with both simple joint-spectrum operators proves that each
tested Hecke tooth preserves every eigenline, and hence either paired 2-plane.
The sorted pairing below is not asserted to be canonical or Galois-equivariant.
This finite check is not an all-level packet supplier or an RH proof.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json
import time


started = time.monotonic()
source_path = Path(__file__).resolve()
if source_path.name.endswith(".sage.py"):
    source_path = source_path.with_suffix("")
checks = []


def check(label, condition):
    passed = bool(condition)
    checks.append({"label": label, "passed": passed})
    if not passed:
        raise AssertionError(label)


P = 251
Bm = BrandtModule(P)
height = Bm.dimension()
B2 = matrix(QQ, Bm.hecke_matrix(2))
B3 = matrix(QQ, Bm.hecke_matrix(3))
metric = diagonal_matrix(QQ, [QQ(1) / w for w in Bm.monodromy_weights()])
Ih = identity_matrix(QQ, height)
golden = (B2 * B2 + B2 - Ih).right_kernel()
check("Brandt height 22", height == 22)
check("golden multiplicity two", golden.dimension() == 4)
K = matrix(QQ, golden.basis()).transpose()
metric4 = K.transpose() * metric * K


def restrict(operator, label):
    result = matrix(QQ, [golden.coordinate_vector(operator * v)
                         for v in golden.basis()]).transpose()
    check(label + " preserves golden 4-space", operator * K == K * result)
    return result


T2 = restrict(B2, "T2")
T3 = restrict(B3, "T3")
check("restricted golden polynomial", T2 * T2 + T2 == identity_matrix(QQ, 4))
check("restricted T2 T3 commute", T2 * T3 == T3 * T2)
check("restricted T2 metric self-adjoint", T2.transpose() * metric4 == metric4 * T2)
check("restricted T3 metric self-adjoint", T3.transpose() * metric4 == metric4 * T3)
char3 = T3.charpoly()
check("T3 has four distinct eigenlines", gcd(char3, char3.derivative()) == 1)

sqrt3 = AA(3).sqrt()
sqrt5 = AA(5).sqrt()
A2 = matrix(AA, [[2, -1], [-1, 2]])
I2 = identity_matrix(AA, 2)
I4 = identity_matrix(AA, 4)
source = matrix(AA, [
    [-sqrt3 / 3, -AA(1) / 2 - sqrt3 / 3],
    [-2 * sqrt3 / 3, sqrt3 / 3 - 1],
])
check("source golden polynomial", source * source + source == I2)
check("source A2 self-adjoint", source.transpose() * A2 == A2 * source)
M4 = matrix(AA, metric4)
T2a = matrix(AA, T2)
T3a = matrix(AA, T3)
lam = [(-1 - sqrt5) / 2, (-1 + sqrt5) / 2]


def normalized(v, M):
    v = vector(AA, v)
    norm = (v.row() * M * v.column())[0, 0]
    check("positive eigenline norm", norm > 0)
    return v / norm.sqrt()


source_lines = []
target_lines = []
t3_eigenvalues = []
for ell in lam:
    source_kernel = (source - ell * I2).right_kernel()
    check("source eigenline simple", source_kernel.dimension() == 1)
    source_lines.append(normalized(source_kernel.basis()[0], A2))

    space = (T2a - ell * I4).right_kernel()
    check("T2 eigenvalue multiplicity two", space.dimension() == 2)
    U = matrix(AA, space.basis()).transpose()
    gram = U.transpose() * M4 * U
    R3 = gram.inverse() * U.transpose() * M4 * T3a * U
    check("T3 preserves T2 eigenspace", T3a * U == U * R3)
    disc = R3.trace() ** 2 - 4 * R3.det()
    check("T3 separates two real lines", disc > 0)
    roots = [(R3.trace() - disc.sqrt()) / 2,
             (R3.trace() + disc.sqrt()) / 2]
    lines = []
    for t in roots:
        kernel = (R3 - t * I2).right_kernel()
        check("joint eigenline simple", kernel.dimension() == 1)
        v = normalized(U * vector(AA, kernel.basis()[0]), M4)
        check("joint T2 eigenline", T2a * v == ell * v)
        check("joint T3 eigenline", T3a * v == t * v)
        lines.append(v)
    target_lines.append(lines)
    t3_eigenvalues.append([float(t) for t in roots])

source_frame = matrix(AA, source_lines).transpose()
check("source frame A2 orthonormal", source_frame.transpose() * A2 * source_frame == I2)
embeds = []
for index in range(2):
    frame = matrix(AA, [target_lines[0][index], target_lines[1][index]]).transpose()
    check("target frame orthonormal", frame.transpose() * M4 * frame == I2)
    E = frame * source_frame.inverse()
    embeds.append(E)
    check("packet A2 isometry", E.transpose() * M4 * E == A2)
    check("packet T2 intertwiner", T2a * E == E * source)
    check("packet T3 invariant", T3a * E == E * (A2.inverse() * E.transpose() * M4 * T3a * E))
# Distinct eigenlines of the metric-self-adjoint T3 are automatically
# mutually orthogonal and span the four-space; the squarefree characteristic
# polynomial is the exact certificate, avoiding costly AA cross-products.

support = [n for n in range(2, P + 1) if len(factor(n)) == 1]
selected = [2, 3, 5, 7, 11, P]
check("same 69 prime-power teeth as sweep 216", len(support) == 69)
check("selected teeth lie in sweep support", all(n in support for n in selected))
for n in selected:
    Tn = restrict(matrix(QQ, Bm.hecke_matrix(n)), "T%s" % n)
    check("T%s commutes with golden generator" % n, Tn * T2 == T2 * Tn)
    check("T%s commutes with separating T3" % n, Tn * T3 == T3 * Tn)
    check("T%s metric self-adjoint" % n, Tn.transpose() * metric4 == metric4 * Tn)
    if n == P:
        check("Fricke minus on full golden four-space", Tn == -identity_matrix(QQ, 4))
print("P=251: both real packets invariant under %s selected teeth" % len(selected), flush=True)

payload = {
    "experiment": "354_p251_real_golden_packet_split",
    "P": P,
    "height": height,
    "golden_dimension": 4,
    "T2_eigenvalues": [str(x) for x in lam],
    "T3_characteristic_polynomial": str(char3),
    "T3_eigenvalues_within_T2_spaces_approx": t3_eigenvalues,
    "prime_power_support_count": len(support),
    "selected_teeth_checked": selected,
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(x["passed"] for x in checks),
    "source_sha256": hashlib.sha256(source_path.read_bytes()).hexdigest(),
    "seconds": time.monotonic() - started,
    "scope": "Finite P=251 exact AA split plus rational selected-tooth commutators. Each selected 2D packet invariance and affine AA action follows from simple joint spectrum. All 69 teeth would additionally use the standard Hecke-commutativity theorem, not certified here. Pairing is not canonical. No all-level tower, E8-shell-to-Brandt correspondence, or RH proof.",
}
out = source_path.parent / "_out" / "354_p251_real_golden_packet_split.json"
out.write_text(json.dumps(payload, indent=2,
                          default=lambda v: int(v) if isinstance(v, Integer) else str(v)) + "\n")
print(json.dumps({"all_pass": payload["all_pass"], "check_count": len(checks),
                  "seconds": payload["seconds"], "output": str(out)}), flush=True)
