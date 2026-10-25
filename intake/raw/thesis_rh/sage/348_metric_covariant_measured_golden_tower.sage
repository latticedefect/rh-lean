"""Exact metric-covariant normalization on every measured strict-golden rung.

Receipt 347 constructs the normalized photon-plus-golden octant map at
P=167 in a particularly simple rational basis.  This receipt asks whether the
same source metric and the same signed two-dimensional golden generator work
at all six strict-golden levels measured by receipts 344--345.

The target map is built spectrally in exact real-algebraic arithmetic.  At
each level it matches normalized eigenvectors of the signed A2-self-adjoint
source generator to normalized Brandt T2 eigenvectors.  It then tests every
prime-power Hecke shell through the ramified endpoint.

This is still a finite census.  It does not prove that strict-golden levels
are cofinal, construct a Kerr/window lift, or prove a Polya limit.
"""

from sage.all import *
from pathlib import Path
import json
import sys


SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUT = SOURCE.parent / "_out"
OUT.mkdir(exist_ok=True)

DEFAULT_LEVELS = [23, 67, 107, 167, 313, 383]
# Optional positional levels make the affordable prefix independently
# reproducible without weakening the six-level default census.
LEVELS = [int(P) for P in sys.argv[1:]] if len(sys.argv) > 1 else DEFAULT_LEVELS
TRACE = {23: -1, 67: -1, 107: -1, 167: -1, 313: 1, 383: -1}

sqrt3 = AA(3).sqrt()
sqrt5 = AA(5).sqrt()
A2 = matrix(AA, [[2, -1], [-1, 2]])
Aminus = matrix(AA, [
    [-sqrt3 / 3, -AA(1) / 2 - sqrt3 / 3],
    [-2 * sqrt3 / 3, sqrt3 / 3 - 1],
])

checks = 0
rows = []


def check(label, condition):
    global checks
    checks += 1
    if not condition:
        raise AssertionError(label)


def normalized_kernel_vector(operator, eigenvalue, metric):
    kernel = (operator - eigenvalue * identity_matrix(AA, operator.nrows())).right_kernel()
    check("simple eigenvalue", kernel.dimension() == 1)
    vector0 = vector(AA, kernel.basis()[0])
    norm = (vector0.row() * metric * vector0.column())[0, 0]
    check("positive eigenvector norm", norm > 0)
    return vector0 / norm.sqrt()


for P in LEVELS:
    trace = AA(TRACE[P])
    module = BrandtModule(P)
    dimension = module.dimension()
    B2 = matrix(AA, module.hecke_matrix(2))
    endpoint = matrix(AA, module.hecke_matrix(P))
    metric = diagonal_matrix(AA, [AA(1) / w for w in module.monodromy_weights()])
    source = -trace * Aminus

    check("source signed polynomial",
          source^2 - trace * source - identity_matrix(AA, 2) == 0)
    check("source A2 self-adjoint", source.transpose() * A2 == A2 * source)

    eigenvalues = [(trace - sqrt5) / 2, (trace + sqrt5) / 2]
    source_eigenvectors = [
        normalized_kernel_vector(source, eigenvalue, A2)
        for eigenvalue in eigenvalues
    ]
    target_eigenvectors = [
        normalized_kernel_vector(B2, eigenvalue, metric)
        for eigenvalue in eigenvalues
    ]
    source_frame = matrix(AA, source_eigenvectors).transpose()
    target_frame = matrix(AA, target_eigenvectors).transpose()
    golden_map = target_frame * source_frame.inverse()

    check("golden map rank two", golden_map.rank() == 2)
    check("golden map isometric",
          golden_map.transpose() * metric * golden_map == A2)
    check("golden map intertwines T2", B2 * golden_map == golden_map * source)

    photon = vector(AA, [1] * dimension)
    photon_norm = (photon.row() * metric * photon.column())[0, 0]
    check("photon norm positive", photon_norm > 0)
    photon_map = (photon / photon_norm.sqrt()).column()
    full_map = block_matrix(AA, [[photon_map, golden_map]])
    source_metric = block_diagonal_matrix([matrix(AA, [[1]]), A2])
    check("full map isometric", full_map.transpose() * metric * full_map == source_metric)

    support = [n for n in range(2, P + 1) if len(factor(n)) == 1]
    shell_coefficients = {}
    shell_actions = {}
    endpoint_sign = None

    span = matrix(AA, [identity_matrix(AA, 2).list(), source.list()]).transpose()
    for n in support:
        Tn = matrix(AA, module.hecke_matrix(n))
        action = A2.inverse() * golden_map.transpose() * metric * Tn * golden_map
        check("shell invariant", Tn * golden_map == golden_map * action)
        coefficients = span.solve_right(vector(AA, action.list()))
        affine = coefficients[0] * identity_matrix(AA, 2) + coefficients[1] * source
        check("shell affine in signed generator", action == affine)
        check("shell A2 self-adjoint", action.transpose() * A2 == A2 * action)
        shell_coefficients[n] = [str(coefficients[0]), str(coefficients[1])]
        shell_actions[n] = action

        photon_eigenvalue = AA(1) if n == P else AA(sigma(n, 1))
        full_action = block_diagonal_matrix([
            matrix(AA, [[photon_eigenvalue]]), action
        ])
        check("full shell intertwines", Tn * full_map == full_map * full_action)
        check("full shell metric self-adjoint",
              full_action.transpose() * source_metric == source_metric * full_action)

        if n == P:
            if action == identity_matrix(AA, 2):
                endpoint_sign = 1
            elif action == -identity_matrix(AA, 2):
                endpoint_sign = -1

    # Each action was checked above to be affine in this one source generator.
    # Pairwise commutation is therefore the polynomial identity formalized for
    # arbitrary coefficients in SignedMetricCovariantGolden.lean; do not spend
    # quadratic AA time rechecking every pair here.
    check("all shell actions certified affine in one generator",
          len(shell_actions) == len(support))
    check("endpoint scalar sign", endpoint_sign in (-1, 1))

    rows.append({
        "level": int(P),
        "dimension": int(dimension),
        "trace_T2": int(TRACE[P]),
        "endpoint_sign": int(endpoint_sign),
        "prime_power_teeth": int(len(support)),
        "photon_norm": str(photon_norm),
        "shell_coefficients": {str(n): c for n, c in shell_coefficients.items()},
    })
    print("P=%3d H=%2d trace=%+d endpoint=%+d teeth=%2d passed" %
          (P, dimension, TRACE[P], endpoint_sign, len(support)), flush=True)


payload = {
    "experiment": "348_metric_covariant_measured_golden_tower",
    "levels": rows,
    "checks_passed": int(checks),
    "exact_domain": "AA exact real-algebraic arithmetic",
    "conclusion": (
        "The same A2 source metric and signed golden generator admit an exact "
        "isometric all-prime-power intertwiner at every measured strict-golden rung."
    ),
    "not_proved": [
        "infinitely many or cofinal strict-golden levels",
        "Kerr derivation of the target actions",
        "cofinal window/photon-load to Polya-variance convergence",
        "Riemann hypothesis",
    ],
}

output = OUT / "348_metric_covariant_measured_golden_tower.json"
output.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
print("checks passed:", checks)
print("wrote", output)
