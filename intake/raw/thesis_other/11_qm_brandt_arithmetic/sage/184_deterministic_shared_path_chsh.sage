# =============================================================================
# 184_deterministic_shared_path_chsh.sage
#
# Minimal exact audit of the proposal
#
#   quantum circuit = weighted lattice hops,
#   measurement     = selection of a terminal vertex,
#   entanglement    = a shared path,
#   determinism     = a global two-boundary path rule.
#
# The receipt has two logically separate halves.
#
# (A) An exact two-qubit Bell experiment over Q(sqrt(2)):
#     |00> --(H on A)--(CNOT)--> |Phi+>, followed by the standard optimal
#     CHSH measurements.  It verifies Born joint weights, no-signalling,
#     repeatable projection, and S_CHSH = 2 sqrt(2).
#
# (B) A Bell audit of determinism:
#     every setting-independent LOCAL deterministic response table has
#     |S_CHSH| = 2.  The quantum weights nevertheless admit a deterministic
#     GLOBAL sampler: a shared xi in [0,1), with the terminal-vertex partition
#     conditioned on the complete setting pair (x,y).  Thus determinism is
#     compatible with the table only by giving up Bell-local factorization.
#     In the uniform-xi representation below, xi itself remains independent of
#     the settings; it is the deterministic response map that depends jointly
#     on (x,y).  Operational no-signalling is retained exactly.
#
# This is a finite candidate for a two-time/shared-boundary ontology.  It does
# NOT derive the Born measure, the setting-conditioned partition, or this
# two-qubit tensor factorization from B_2(167).
#
# Date: 2026-09-08
# =============================================================================

from sage.all import *
import json
import os

K = QuadraticField(2, 's2')
s2 = K.gen()

checks = []


def check(name, condition):
    ok = bool(condition)
    checks.append((name, ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        raise AssertionError(name)


def expect(state, operator):
    """Exact real expectation value for the states used in this receipt."""
    return (state.column().transpose() * operator * state.column())[0, 0]


print("=" * 78)
print(" RECEIPT 184: DETERMINISTIC SHARED PATH AND THE EXACT CHSH BOUNDARY")
print("=" * 78)

# -----------------------------------------------------------------------------
# 1. Bell preparation is a two-layer weighted path sum
# -----------------------------------------------------------------------------
I2 = identity_matrix(K, 2)
X = matrix(K, [[0, 1], [1, 0]])
Z = matrix(K, [[1, 0], [0, -1]])
H = (1 / s2) * matrix(K, [[1, 1], [1, -1]])

H_A = H.tensor_product(I2)
CNOT = matrix(K, [
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 0, 1],
    [0, 0, 1, 0],
])
U = CNOT * H_A

e00 = vector(K, [1, 0, 0, 0])
phi = U * e00
phi_target = vector(K, [1 / s2, 0, 0, 1 / s2])

print("\n1. TWO-LAYER PATH PREPARATION")
check("Hadamard layer is unitary", H_A.transpose() * H_A == identity_matrix(K, 4))
check("CNOT layer is a unitary permutation", CNOT.transpose() * CNOT == identity_matrix(K, 4))
check("complete hop operator is unitary", U.transpose() * U == identity_matrix(K, 4))
check("H_A then CNOT prepares |Phi+>", phi == phi_target)
check("Bell state has unit norm", phi * phi == 1)

# The state is not a product state: tracing out either qubit gives I/2.
rho = phi.column() * phi.column().transpose()
rho_A = matrix(K, 2, 2,
               lambda i, j: sum(rho[2 * i + k, 2 * j + k] for k in range(2)))
rho_B = matrix(K, 2, 2,
               lambda i, j: sum(rho[2 * k + i, 2 * k + j] for k in range(2)))
check("Alice reduced state is maximally mixed", rho_A == I2 / 2)
check("Bob reduced state is maximally mixed", rho_B == I2 / 2)
check("Bell state is not a product state", rho_A.determinant() == K(1) / 4)

# Matrix multiplication is the exact sum over intermediate path vertices.
path_amplitudes = {}
for final_vertex in range(4):
    contributions = [CNOT[final_vertex, middle] * H_A[middle, 0]
                     for middle in range(4)]
    path_amplitudes[final_vertex] = contributions
    check("path sum gives U[%d,00]" % final_vertex,
          sum(contributions) == U[final_vertex, 0])

check("only terminal vertices 00 and 11 are occupied",
      [i for i, amplitude in enumerate(phi) if amplitude != 0] == [0, 3])

# -----------------------------------------------------------------------------
# 2. Exact optimal CHSH measurements
# -----------------------------------------------------------------------------
A = {0: Z, 1: X}
B = {0: (Z + X) / s2, 1: (Z - X) / s2}

print("\n2. EXACT CHSH OBSERVABLES")
for x in [0, 1]:
    check("A_%d squares to identity" % x, A[x] * A[x] == I2)
for y in [0, 1]:
    check("B_%d squares to identity" % y, B[y] * B[y] == I2)

E = {}
for x in [0, 1]:
    for y in [0, 1]:
        E[x, y] = expect(phi, A[x].tensor_product(B[y]))

expected_E = {
    (0, 0): 1 / s2,
    (0, 1): 1 / s2,
    (1, 0): 1 / s2,
    (1, 1): -1 / s2,
}
check("all four Bell correlators are exact", E == expected_E)
S = E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1]
check("CHSH value is exactly 2*sqrt(2)", S == 2 * s2)
check("CHSH violates the local bound", S > 2)

# -----------------------------------------------------------------------------
# 3. Projector-derived Born weights and no-signalling
# -----------------------------------------------------------------------------
outcomes = [-1, 1]
joint = {}
projectors = {}

print("\n3. BORN JOINT WEIGHTS, COMPLETENESS, AND REPEATABILITY")
for x in [0, 1]:
    for y in [0, 1]:
        completeness = zero_matrix(K, 4)
        for a in outcomes:
            PA = (I2 + a * A[x]) / 2
            check("Alice projector idempotent x=%d a=%+d" % (x, a), PA * PA == PA)
            for b in outcomes:
                PB = (I2 + b * B[y]) / 2
                check("Bob projector idempotent y=%d b=%+d" % (y, b), PB * PB == PB)
                M = PA.tensor_product(PB)
                projectors[a, b, x, y] = M
                completeness += M
                check("joint terminal operator is a projector", M * M == M)
                p = expect(phi, M)
                joint[a, b, x, y] = p
                check("Born formula a=%+d b=%+d x=%d y=%d" % (a, b, x, y),
                      p == (1 + a * b * E[x, y]) / 4)
                check("joint weight is nonnegative", p >= 0)
                collapsed = M * phi
                check("selected terminal ray is repeatable", M * collapsed == collapsed)
                check("projected norm equals Born weight", collapsed * collapsed == p)
        check("four joint projectors complete x=%d y=%d" % (x, y),
              completeness == identity_matrix(K, 4))
        setting_projectors = [projectors[a, b, x, y]
                              for a in outcomes for b in outcomes]
        check("distinct terminal projectors are orthogonal x=%d y=%d" % (x, y),
              all(setting_projectors[i] * setting_projectors[j] == zero_matrix(K, 4)
                  for i in range(4) for j in range(4) if i != j))
        check("joint weights normalize x=%d y=%d" % (x, y),
              sum(joint[a, b, x, y] for a in outcomes for b in outcomes) == 1)
        check("joint weights reconstruct E_%d%d" % (x, y),
              sum(a * b * joint[a, b, x, y]
                  for a in outcomes for b in outcomes) == E[x, y])

for x in [0, 1]:
    for a in outcomes:
        marginals = [sum(joint[a, b, x, y] for b in outcomes) for y in [0, 1]]
        check("Alice no-signalling x=%d a=%+d" % (x, a),
              marginals == [K(1) / 2, K(1) / 2])
for y in [0, 1]:
    for b in outcomes:
        marginals = [sum(joint[a, b, x, y] for a in outcomes) for x in [0, 1]]
        check("Bob no-signalling y=%d b=%+d" % (y, b),
              marginals == [K(1) / 2, K(1) / 2])

# -----------------------------------------------------------------------------
# 4. A deterministic GLOBAL shared-path sampler
# -----------------------------------------------------------------------------
# A common xi in [0,1) is the shared path coordinate.  For each complete boundary
# choice (x,y), the four terminal vertices partition [0,1) with the Born lengths.
# Once xi,x,y are fixed, the terminal outcome is deterministic.  Because the
# partition depends on both x and y, this is not a local Bell hidden variable.
print("\n4. DETERMINISTIC GLOBAL SHARED-PATH PARTITION")
terminal_order = [(-1, -1), (-1, 1), (1, -1), (1, 1)]
partitions = {}
for x in [0, 1]:
    for y in [0, 1]:
        endpoint = K(0)
        intervals = []
        for a, b in terminal_order:
            start = endpoint
            endpoint += joint[a, b, x, y]
            intervals.append((start, endpoint, a, b))
        partitions[x, y] = intervals
        check("partition starts at zero x=%d y=%d" % (x, y), intervals[0][0] == 0)
        check("partition ends at one x=%d y=%d" % (x, y), endpoint == 1)
        check("partition is contiguous x=%d y=%d" % (x, y),
              all(intervals[i][1] == intervals[i + 1][0]
                  for i in range(len(intervals) - 1)))
        for start, end, a, b in intervals:
            check("interval measure equals Born weight", end - start == joint[a, b, x, y])
            midpoint = (start + end) / 2
            selected = [(aa, bb) for left, right, aa, bb in intervals
                        if left <= midpoint and midpoint < right]
            check("each interval midpoint selects exactly its terminal vertex",
                  selected == [(a, b)])

# Prove that the boundary-conditioned partitions genuinely change.
check("global terminal partition depends on the setting pair",
      len(set(tuple(interval[1] for interval in partitions[x, y])
              for x in [0, 1] for y in [0, 1])) > 1)

# -----------------------------------------------------------------------------
# 5. Exhaustive local deterministic no-go
# -----------------------------------------------------------------------------
print("\n5. EXHAUSTIVE LOCAL DETERMINISTIC BELL AUDIT")
local_values = []
for a0 in outcomes:
    for a1 in outcomes:
        for b0 in outcomes:
            for b1 in outcomes:
                s_local = a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
                local_values.append(s_local)

check("all 16 local deterministic response tables were enumerated", len(local_values) == 16)
check("every local deterministic table has |S|=2",
      all(abs(value) == 2 for value in local_values))
check("local deterministic maximum is 2", max(local_values) == 2)
check("quantum/global value exceeds every local deterministic value", S > max(local_values))

# Convex combinations cannot exceed the largest vertex value.  This exact finite
# enumeration therefore covers every stochastic local hidden-variable model too.
print("\nEXACT RESULT")
print("  E00=E01=E10= 1/sqrt(2), E11=-1/sqrt(2)")
print("  S_CHSH = 2*sqrt(2)")
print("  observed marginals = 1/2 exactly; no-signalling holds")
print("  local setting-independent deterministic maximum = 2")
print("  deterministic reproduction exists only as a global/contextual partition")
print("  whose path-to-terminal map depends on the complete boundary choice (x,y)")

# -----------------------------------------------------------------------------
# 6. Machine-readable summary
# -----------------------------------------------------------------------------
out_dir = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "184_deterministic_shared_path_chsh.json")

def kstr(value):
    return str(value)

payload = {
    "receipt": int(184),
    "field": "Q(sqrt(2))",
    "bell_state": [kstr(value) for value in phi],
    "correlators": {"E%d%d" % key: kstr(value) for key, value in E.items()},
    "S_CHSH": kstr(S),
    "local_deterministic_values": [int(value) for value in local_values],
    "local_deterministic_max": int(max(local_values)),
    "born_joint_weights": {
        "a=%+d,b=%+d,x=%d,y=%d" % key: kstr(value)
        for key, value in joint.items()
    },
    "no_signalling_marginals": "1/2",
    "global_sampler": "xi in [0,1), terminal partition conditioned on (x,y)",
    "boundary": [
        "Born weights are used, not derived from B_2(167)",
        "the successful deterministic sampler is Bell-nonlocal/contextual",
        "the two-qubit tensor factorization is not yet derived from B_2(167)",
    ],
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}
with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))
payload["checks_passed"] = int(sum(1 for _, ok in checks if ok))
payload["checks_total"] = int(len(checks))
with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 78)
