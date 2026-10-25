"""Exact E8-face to measured Brandt-golden checks at levels 23 and 67.

Reuses the spectral normalization of receipt 348, but tests the new Lean
`E8GoldenOrbitModel` composition against actual Sage Brandt matrices.
This is finite AA arithmetic, not a Lean all-level tower certificate.
"""

from pathlib import Path
import json
import re

SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
receipt = json.loads((SOURCE.parent / "_out" /
    "163_golden_termini_corpus_bases.json").read_text())["data"]


def lean_matrix(key):
    entries = [ZZ(x) for x in re.findall(r"-?\d+", receipt[key])]
    assert len(entries) == 64
    return matrix(AA, 8, 8, entries)


G8 = lean_matrix("lean_G_E8")
theta8 = lean_matrix("lean_theta_E8").transpose()
clock8 = lean_matrix("lean_A_E8").transpose()
sqrt3, sqrt5 = AA(3).sqrt(), AA(5).sqrt()
A2 = matrix(AA, [[2, -1], [-1, 2]])
source = matrix(AA, [
    [-sqrt3 / 3, -AA(1) / 2 - sqrt3 / 3],
    [-2 * sqrt3 / 3, sqrt3 / 3 - 1],
])
frame = matrix(AA, [[1, -AA(1) / 2], [0, sqrt3 / 2]])
E8basis = matrix(AA, 8, 2, lambda i, j:
    AA(1) / 2 if ((i == 1 and j == 0) or (i == 5 and j == 1)) else 0)
Eface = E8basis * frame
I2, I8 = identity_matrix(AA, 2), identity_matrix(AA, 8)
left = A2.inverse() * Eface.transpose() * G8
assert Eface.transpose() * G8 * Eface == A2
assert left * Eface == I2
assert theta8 * Eface == Eface * source
assert clock8 * theta8 == theta8 * clock8


def unit_eigenvector(operator, eigenvalue, metric):
    kernel = (operator - eigenvalue * identity_matrix(AA, operator.nrows())).right_kernel()
    assert kernel.dimension() == 1
    v = vector(AA, kernel.basis()[0])
    norm_sq = (v.row() * metric * v.column())[0, 0]
    assert norm_sq > 0
    return v / norm_sq.sqrt()


for P in [23, 67]:
    module = BrandtModule(P)
    H = module.dimension()
    B2 = matrix(AA, module.hecke_matrix(2))
    endpoint = matrix(AA, module.hecke_matrix(P))
    metric = diagonal_matrix(AA, [AA(1) / w for w in module.monodromy_weights()])
    B2_QQ = module.hecke_matrix(2).change_ring(QQ)
    W_QQ = module.hecke_matrix(P).change_ring(QQ)
    I_QQ = identity_matrix(QQ, H)
    strict_kernel = (B2_QQ**2 + B2_QQ - I_QQ).right_kernel()
    print("P=%d B2=%s W=%s weights=%s strict-kernel=%s" %
          (P, B2_QQ.rows(), W_QQ.rows(), list(module.monodromy_weights()),
           strict_kernel.basis_matrix().rows()))
    if P == 67:
        shifted_kernel = (B2_QQ**2 + 3 * B2_QQ + I_QQ).right_kernel()
        print("P=67 shifted-kernel=%s" % shifted_kernel.basis_matrix().rows())
        strict_cols = strict_kernel.basis_matrix().transpose()
        shifted_cols = shifted_kernel.basis_matrix().transpose()
        metric_QQ = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
        print("P=67 strict/shifted metric cross Gram:",
              strict_cols.transpose() * metric_QQ * shifted_cols)
        for wild_index in range(H):
            wild = vector(QQ, [1 if j == wild_index else 0 for j in range(H)])
            full_basis = matrix(QQ, [vector(QQ, [1] * H)] +
                                strict_kernel.basis() + shifted_kernel.basis() +
                                [wild]).transpose()
            if full_basis.det() != 0:
                print("P=67 full 1+2+2+1 basis wild-index=%d det=%s" %
                      (wild_index, full_basis.det()))
                break
    else:
        full_basis = matrix(QQ, [vector(QQ, [1] * H)] +
                            strict_kernel.basis()).transpose()
        print("P=23 full 1+2 basis det:", full_basis.det())
    eigenvalues = [(-1 - sqrt5) / 2, (-1 + sqrt5) / 2]
    source_frame = matrix(AA, [unit_eigenvector(source, lam, A2)
                               for lam in eigenvalues]).transpose()
    target_frame = matrix(AA, [unit_eigenvector(B2, lam, metric)
                               for lam in eigenvalues]).transpose()
    golden_map = target_frame * source_frame.inverse()
    U = golden_map * left
    assert golden_map.transpose() * metric * golden_map == A2
    assert B2 * golden_map == golden_map * source
    assert U * Eface == golden_map

    teeth = [n for n in range(2, P + 1) if len(factor(n)) == 1]
    span = matrix(AA, [I2.list(), source.list()]).transpose()
    for n in teeth:
        Tn = matrix(AA, module.hecke_matrix(n))
        action = A2.inverse() * golden_map.transpose() * metric * Tn * golden_map
        assert Tn * golden_map == golden_map * action
        coeff = span.solve_right(vector(AA, action.list()))
        a, b = coeff[0], coeff[1]
        assert action == a * I2 + b * source
        e8_shell = a * I8 + b * theta8
        assert e8_shell * Eface == Eface * action
        assert clock8 * e8_shell == e8_shell * clock8
        assert Tn * (U * Eface) == U * (e8_shell * Eface)

    endpoint_action = A2.inverse() * golden_map.transpose() * metric * endpoint * golden_map
    print("P=%d H=%d modes=1+2+%d endpoint=%s V/prime-power teeth=%d all E8/Brandt checks exact" %
          (P, H, H - 3, "+1" if endpoint_action == I2 else "-1", len(teeth)))

# The additional P=67 quadratic is x²+3x+1. On the same E8 golden plane it
# is the affine clock action theta-I, not a new irrational field or metric.
P = 67
module = BrandtModule(P)
B2 = matrix(AA, module.hecke_matrix(2))
metric = diagonal_matrix(AA, [AA(1) / w for w in module.monodromy_weights()])
source2 = source - I2
theta2 = theta8 - I8
assert theta2 * Eface == Eface * source2
assert clock8 * theta2 == theta2 * clock8
eigenvalues2 = [(-3 - sqrt5) / 2, (-3 + sqrt5) / 2]
source_frame2 = matrix(AA, [unit_eigenvector(source2, lam, A2)
                            for lam in eigenvalues2]).transpose()
target_frame2 = matrix(AA, [unit_eigenvector(B2, lam, metric)
                            for lam in eigenvalues2]).transpose()
golden_map2 = target_frame2 * source_frame2.inverse()
U2 = golden_map2 * left
assert golden_map2.transpose() * metric * golden_map2 == A2
assert B2 * golden_map2 == golden_map2 * source2
assert U2 * Eface == golden_map2
span2 = matrix(AA, [I2.list(), source2.list()]).transpose()
for n in [m for m in range(2, P + 1) if len(factor(m)) == 1]:
    Tn = matrix(AA, module.hecke_matrix(n))
    action2 = A2.inverse() * golden_map2.transpose() * metric * Tn * golden_map2
    assert Tn * golden_map2 == golden_map2 * action2
    coeff2 = span2.solve_right(vector(AA, action2.list()))
    a2, b2 = coeff2[0], coeff2[1]
    assert action2 == a2 * I2 + b2 * source2
    e8_shell2 = a2 * I8 + b2 * theta2
    assert e8_shell2 * Eface == Eface * action2
    assert clock8 * e8_shell2 == e8_shell2 * clock8
    assert Tn * (U2 * Eface) == U2 * (e8_shell2 * Eface)
endpoint2 = matrix(AA, module.hecke_matrix(P))
endpoint_action2 = A2.inverse() * golden_map2.transpose() * metric * endpoint2 * golden_map2
assert endpoint_action2 == -I2
assert golden_map.transpose() * metric * golden_map2 == 0
print("P=67 second golden pair: x^2+3x+1, source=theta-I, endpoint=-1, 28 teeth exact")
print("P=67 full mode ledger: 1 photon + 2 strict golden + 2 shifted golden + 1 other")
