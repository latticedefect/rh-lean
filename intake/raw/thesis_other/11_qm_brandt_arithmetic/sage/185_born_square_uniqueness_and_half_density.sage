# =============================================================================
# 185_born_square_uniqueness_and_half_density.sage
#
# Exact finite audit of the missing step behind receipt 184:
# why should a terminal probability be amplitude times conjugate?
#
# Three layers are kept distinct.
#
#   I. PATH ALGEBRA (exact): reversal sends A to conjugate(A), so a closed
#      forward/reverse path has weight A*conjugate(A); unitary transport makes
#      the terminal closed-path weights sum to one.
#
#  II. UNIQUENESS (theorem invoked with assumptions stated): on the complex
#      four-dimensional Bell space, a normalized nonnegative noncontextual
#      additive measure on orthogonal projectors has the Gleason form
#      mu(P)=Tr(rho P).  Pure preparation certainty fixes rho=|psi><psi|, hence
#      mu(P)=||P psi||^2.  The script verifies every finite consequence used.
#
# III. HALF-DENSITY GEOMETRY (exact): on the golden Mobius branch, the
#      weight-one automorphy factor gives amplitude u=1/j and the coordinate
#      Jacobian/density is u^2.  M^2 has trace 3 and discriminant 5, so the
#      exact arithmetic spine here is exponent 2, trace 3, discriminant 5.
#
# The receipt does NOT prove that B_2(167) supplies Gleason noncontextuality,
# the Bell tensor factorization, or the identification of every physical path
# amplitude with a half-density.  Those are the remaining substrate bridges.
#
# Date: 2026-09-08
# =============================================================================

from sage.all import *
import json
import os

checks = []


def check(name, condition):
    ok = bool(condition)
    checks.append((name, ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        raise AssertionError(name)


def norm2(v):
    return sum(value.conjugate() * value for value in v)


def expectation(state, operator):
    return sum(state[i].conjugate() * operator[i, j] * state[j]
               for i in range(len(state)) for j in range(len(state)))


def rank_one_projector(v):
    n = len(v)
    return matrix(v.base_ring(), n, n,
                  lambda i, j: v[i] * v[j].conjugate())


print("=" * 80)
print(" RECEIPT 185: BORN SQUARE — ROUND TRIP, UNIQUENESS, AND HALF-DENSITY")
print("=" * 80)

# -----------------------------------------------------------------------------
# 1. Exact complex path field and Bell path transport
# -----------------------------------------------------------------------------
C8 = CyclotomicField(8)
z8 = C8.gen()
ii = z8 ** 2
rt2 = z8 + z8 ** (-1)

check("cyclotomic phase i squares to -1", ii ** 2 == -1)
check("zeta_8 + zeta_8^-1 is sqrt(2)", rt2 ** 2 == 2)
check("sqrt(2) is fixed by conjugation", rt2.conjugate() == rt2)

I2 = identity_matrix(C8, 2)
X = matrix(C8, [[0, 1], [1, 0]])
Z = matrix(C8, [[1, 0], [0, -1]])
H = matrix(C8, [[1, 1], [1, -1]]) / rt2
H_A = H.tensor_product(I2)
CNOT = matrix(C8, [
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 0, 1],
    [0, 0, 1, 0],
])
U = CNOT * H_A
e00 = vector(C8, [1, 0, 0, 0])
psi = U * e00

print("\n1. FORWARD PATH TIMES REVERSED PATH")
check("Bell path operator is exactly unitary",
      U.conjugate_transpose() * U == identity_matrix(C8, 4))
check("path output is normalized", norm2(psi) == 1)
check("path output is |Phi+>", psi == vector(C8, [1 / rt2, 0, 0, 1 / rt2]))

for initial in range(4):
    column = U.column(initial)
    weights = []
    for terminal in range(4):
        forward = U[terminal, initial]
        reverse = U.conjugate_transpose()[initial, terminal]
        closed = reverse * forward
        weights.append(closed)
        check("reverse path is conjugate of forward (%d,%d)" % (terminal, initial),
              reverse == forward.conjugate())
        check("closed path equals amplitude norm-square (%d,%d)" % (terminal, initial),
              closed == forward.conjugate() * forward)
        check("closed path weight is nonnegative (%d,%d)" % (terminal, initial),
              closed >= 0)
    check("unitarity normalizes all terminal round trips from input %d" % initial,
          sum(weights) == 1)

# Phase blindness is not assumed numerically: check the full eighth-root orbit.
for k in range(8):
    amplitude = z8 ** k / rt2
    check("phase orbit k=%d has the same closed weight 1/2" % k,
          amplitude.conjugate() * amplitude == C8(1) / 2)

# Sequential independent legs compose multiplicatively before and after closure.
for k in range(8):
    for ell in range(8):
        first = z8 ** k / rt2
        second = z8 ** ell / rt2
        composite = second * first
        check("sequential closed weights multiply k=%d ell=%d" % (k, ell),
              composite.conjugate() * composite
              == (first.conjugate() * first) * (second.conjugate() * second))

# -----------------------------------------------------------------------------
# 2. Why the exponent is two for a multiplicative radial weight
# -----------------------------------------------------------------------------
print("\n2. EQUAL BINARY SPLIT FIXES THE RADIAL EXPONENT")
r = C8(1) / rt2
check("binary hop amplitude has norm-square 1/2", r.conjugate() * r == C8(1) / 2)
check("two equal closed-path weights normalize", 2 * (r.conjugate() * r) == 1)

# Analytic lemma used in the report:
# If w(z)=f(|z|), f(rs)=f(r)f(s), f is positive and continuous, then
# f(r)=r^alpha.  For r=1/sqrt(2), binary normalization gives
# 2*r^alpha=1=r^(-2)*r^alpha, hence r^alpha=r^2.  Since 0<r<1,
# alpha -> r^alpha is injective, so alpha=2.
# The exact identities at the forcing point are checked here.
check("the required single-branch weight equals r^2", C8(1) / 2 == r ** 2)
integer_power_solutions = [alpha for alpha in range(-8, 13)
                           if 2 * r ** alpha == 1]
check("alpha=2 is the unique integer exponent in the audited range",
      integer_power_solutions == [2])

# -----------------------------------------------------------------------------
# 3. Gleason package on the complex four-dimensional Bell space
# -----------------------------------------------------------------------------
print("\n3. PROJECTOR MEASURE ON C^4: FINITE CONSEQUENCES OF GLEASON")

# Although every entry lies in the exact subfield Q(zeta_8), the Hilbert space
# to which Gleason applies is its completion/embedding C^4, dimension 4 >= 3.
rho = rank_one_projector(psi)
check("prepared density matrix is Hermitian", rho.conjugate_transpose() == rho)
check("prepared density matrix is a projector", rho * rho == rho)
check("prepared density matrix has trace one", rho.trace() == 1)
check("pure preparation has certainty", (rho * rho).trace() == 1)

# Verify normalized finite frame measures on several exact orthonormal bases.
I4 = identity_matrix(C8, 4)
H_B = I2.tensor_product(H)
SWAP = matrix(C8, [
    [1, 0, 0, 0],
    [0, 0, 1, 0],
    [0, 1, 0, 0],
    [0, 0, 0, 1],
])
phase_A = diagonal_matrix(C8, [1, 1, ii, ii])
basis_changes = {
    "computational": I4,
    "Hadamard-A": H_A,
    "Hadamard-B": H_B,
    "Bell-preparation": U,
    "swap-then-Hadamard": SWAP * H_A,
    "phase-then-Bell": CNOT * phase_A * H_A,
}

for label, V in basis_changes.items():
    check("basis change %s is unitary" % label,
          V.conjugate_transpose() * V == I4)
    projectors = [rank_one_projector(V.column(j)) for j in range(4)]
    check("basis projectors %s resolve identity" % label,
          sum(projectors, zero_matrix(C8, 4)) == I4)
    weights = [(rho * P).trace() for P in projectors]
    check("Gleason/Born weights %s are nonnegative" % label,
          all(weight >= 0 for weight in weights))
    check("Gleason/Born weights %s sum to one" % label,
          sum(weights) == 1)
    for j, P in enumerate(projectors):
        check("trace weight equals projected norm %s,%d" % (label, j),
              (rho * P).trace() == norm2(P * psi))

# Reconstruct every CHSH terminal probability as a closed projected path.
A = {0: Z, 1: X}
B = {0: (Z + X) / rt2, 1: (Z - X) / rt2}
outcomes = [-1, 1]
joint = {}
for x in [0, 1]:
    for y in [0, 1]:
        context_sum = C8(0)
        context_projector_sum = zero_matrix(C8, 4)
        for a in outcomes:
            PA = (I2 + a * A[x]) / 2
            for b in outcomes:
                PB = (I2 + b * B[y]) / 2
                P = PA.tensor_product(PB)
                projected = P * psi
                trace_weight = (rho * P).trace()
                roundtrip_weight = norm2(projected)
                joint[a, b, x, y] = trace_weight
                context_sum += trace_weight
                context_projector_sum += P
                check("CHSH event projector rank one", P.rank() == 1)
                check("CHSH trace measure equals closed projected path", trace_weight == roundtrip_weight)
                check("CHSH terminal weight is nonnegative", trace_weight >= 0)
        check("CHSH context projectors resolve identity x=%d y=%d" % (x, y),
              context_projector_sum == I4)
        check("CHSH context weights normalize x=%d y=%d" % (x, y), context_sum == 1)

E = {}
for x in [0, 1]:
    for y in [0, 1]:
        E[x, y] = sum(a * b * joint[a, b, x, y]
                      for a in outcomes for b in outcomes)

check("closed-path weights give E00=E01=E10=1/sqrt(2)",
      E[0, 0] == 1 / rt2 and E[0, 1] == 1 / rt2 and E[1, 0] == 1 / rt2)
check("closed-path weights give E11=-1/sqrt(2)", E[1, 1] == -1 / rt2)
S = E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1]
check("closed-path projector measure gives S_CHSH=2*sqrt(2)", S == 2 * rt2)

for x in [0, 1]:
    for a in outcomes:
        check("closed-path Alice marginal is 1/2 x=%d a=%+d" % (x, a),
              all(sum(joint[a, b, x, y] for b in outcomes) == C8(1) / 2
                  for y in [0, 1]))
for y in [0, 1]:
    for b in outcomes:
        check("closed-path Bob marginal is 1/2 y=%d b=%+d" % (y, b),
              all(sum(joint[a, b, x, y] for a in outcomes) == C8(1) / 2
                  for x in [0, 1]))

# -----------------------------------------------------------------------------
# 4. Golden half-density: weight one squared is the Jacobian
# -----------------------------------------------------------------------------
print("\n4. GOLDEN AUTOMORPHY: HALF-DENSITY SQUARED IS THE MEASURE")
Rt = PolynomialRing(QQ, 't')
t = Rt.gen()
K5 = NumberField(t ** 2 - t - 1, 'ph', embedding=1.618)
ph = K5.gen()
Mfib = matrix(K5, [[0, 1], [1, 1]])
M2 = Mfib ** 2

check("Fibonacci square has determinant one", M2.determinant() == 1)
check("Fibonacci square has trace three", M2.trace() == 3)
check("Fibonacci square has discriminant five",
      M2.trace() ** 2 - 4 * M2.determinant() == 5)

z0 = 1 / ph
for n in range(1, 31):
    G = Mfib ** n
    c = G[1, 0]
    d = G[1, 1]
    automorphy = c * z0 + d
    amplitude = 1 / automorphy
    density = amplitude ** 2
    check("golden automorphy j(M^%d,1/phi)=phi^n" % n,
          automorphy == ph ** n)
    check("weight-one amplitude is phi^-n at n=%d" % n,
          amplitude == ph ** (-n))
    check("half-density square is Jacobian phi^-2n at n=%d" % n,
          density == ph ** (-2 * n))
    check("sequential golden amplitudes compose at n=%d" % n,
          (1 / ((Mfib ** (n + 1))[1, 0] * z0 + (Mfib ** (n + 1))[1, 1]))
          == amplitude / ph)

# -----------------------------------------------------------------------------
# 5. What the actual B_2(167) operator supplies exactly
# -----------------------------------------------------------------------------
print("\n5. ACTUAL B_2(167): WARD NORMALIZATION AND THE WEIGHT ADJOINT")
B167 = BrandtModule(167).hecke_matrix(2)
N = B167.nrows()
ones = vector(QQ, [1] * N)
P167 = B167 / 3
brandt_weights = vector(QQ, list(BrandtModule(167).monodromy_weights()))
D = diagonal_matrix(QQ, brandt_weights)

check("B_2(167) has fifteen states", N == 15)
check("Ward identity B*1=3*1 is exact", B167 * ones == 3 * ones)
check("normalized flip matrix has nonnegative entries",
      all(P167[i, j] >= 0 for i in range(N) for j in range(N)))
check("normalized flip matrix has exact row sum one",
      all(sum(P167[i, j] for j in range(N)) == 1 for i in range(N)))
check("Brandt operator obeys exact weighted-adjoint relation B D = D B^T",
      B167 * D == D * B167.transpose())

print("\nDERIVATION STATUS")
print("  EXACT: reversed path gives conjugate amplitude; closed weight is |A|^2")
print("  EXACT: unitarity normalizes the closed terminal weights")
print("  THEOREM (Gleason, dim C^4): additive noncontextual projector measures are Tr(rho P)")
print("  EXACT: pure-state Tr(rho P) equals the closed projected-path norm")
print("  EXACT: the golden weight-one amplitude squares to the weight-two Jacobian")
print("  EXACT: the generator M^2 has trace 3 and discriminant 5 (the 2,3,5 spine)")
print("  OPEN: derive projector noncontextuality and half-density status from B_2(167)")
print("  OPEN: derive the Bell tensor factors and measurement axes from B_2(167)")

# -----------------------------------------------------------------------------
# 6. Machine-readable output
# -----------------------------------------------------------------------------
out_dir = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "185_born_square_uniqueness_and_half_density.json")

payload = {
    "receipt": int(185),
    "exact_fields": ["Q(zeta_8) embedded in C", "Q(sqrt(5))", "Q for B_2(167)"],
    "born_rule": "mu(P)=Tr(rho P)=||P psi||^2=closed projected path",
    "born_rule_status": "conditional on the stated half-density or Gleason hypotheses",
    "external_theorem": "Gleason 1957; invoked, not proved by the Sage assertions",
    "CHSH": "2*sqrt(2)",
    "binary_amplitude": "1/sqrt(2)",
    "binary_weight": "1/2",
    "golden_generator": {
        "M2": [[int(M2[i, j]) for j in range(2)] for i in range(2)],
        "trace": int(M2.trace()),
        "determinant": int(M2.determinant()),
        "discriminant": int(M2.trace() ** 2 - 4 * M2.determinant()),
    },
    "B2_167": {
        "dimension": int(N),
        "ward_eigenvalue": int(3),
        "row_stochastic": True,
        "weighted_adjoint_exact": True,
    },
    "assumptions_not_derived": [
        "complex Hilbert/projector event structure for the physical lattice",
        "noncontextual finite additivity of the observable projector measure",
        "physical path amplitudes transform as half-densities",
        "Bell tensor factors and measurement axes arise from B_2(167)",
    ],
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))
payload["checks_passed"] = int(sum(1 for _, ok in checks if ok))
payload["checks_total"] = int(len(checks))
with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 80)
