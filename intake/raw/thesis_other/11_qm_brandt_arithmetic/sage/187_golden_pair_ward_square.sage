# =============================================================================
# 187_golden_pair_ward_square.sage
#
# Does a local positive perfect-square gluing law select receipt 186's golden
# Bell state without postulating the pair-Casimir Hamiltonian?
#
# Dependency boundary:
#   Receipt 186 extracted A=B_2(167)|_G exactly from the actual Brandt matrix.
#   This receipt reads that machine output, verifies its completed status and
#   its exact 2x2 restriction, and performs only 2x2 and 4x4 algebra.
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


def delta(operator, identity):
    """Diagonal-gluing Ward residual O tensor I - I tensor O^T."""
    return (operator.tensor_product(identity)
            - identity.tensor_product(operator.transpose()))


print("=" * 82)
print(" RECEIPT 187: GOLDEN PAIR WARD SQUARE AND UNIQUE COEVALUATION GROUND STATE")
print("=" * 82)

# -----------------------------------------------------------------------------
# 1. Import only the proved 2x2 Brandt restriction from receipt 186
# -----------------------------------------------------------------------------
here = os.path.dirname(__file__)
source_path = os.path.join(here, "_out", "186_brandt_golden_sector_bell_derivation.json")
with open(source_path) as handle:
    source = json.load(handle)

check("dependency is receipt 186", source["receipt"] == 186)
check("receipt 186 recorded a complete exact run",
      source["checks_passed"] == source["checks_total"] == 166)
check("receipt 186 golden kernel dimension is two",
      source["golden_kernel_dimension"] == 2)

A_Q = matrix(QQ, source["restricted_operator"])
A_expected = matrix(QQ, [[0, -1], [-1, -1]])
check("imported restriction is A=[[0,-1],[-1,-1]]", A_Q == A_expected)
check("imported restriction obeys A^2+A-I=0",
      A_Q ** 2 + A_Q - identity_matrix(QQ, 2) == 0)

K = QuadraticField(5, 's5')
s5 = K.gen()
A = matrix(K, A_Q)
I2 = identity_matrix(K, 2)
I4 = identity_matrix(K, 4)
Zg = (2 * A + I2) / s5
J = matrix(K, [[0, -1], [1, 0]])
Xg = J * Zg

check("Z_g is a symmetric involution", Zg.transpose() == Zg and Zg ** 2 == I2)
check("X_g is a symmetric involution", Xg.transpose() == Xg and Xg ** 2 == I2)
check("golden generators anticommute", Zg * Xg + Xg * Zg == 0)

# -----------------------------------------------------------------------------
# 2. The coevaluation vector satisfies the diagonal Ward identity
# -----------------------------------------------------------------------------
omega = vector(K, [1, 0, 0, 1])          # unnormalized vec(I)
rho = omega.column() * omega.row() / 2    # normalized rank-one projector

DZ = delta(Zg, I2)
DX = delta(Xg, I2)

check("Z_g diagonal Ward residual kills coevaluation", DZ * omega == 0)
check("X_g diagonal Ward residual kills coevaluation", DX * omega == 0)

# This is not special to the chosen matrices: vec(I) obeys the identity for
# an arbitrary two-by-two operator.  Verify it as a polynomial identity.
Pg = PolynomialRing(QQ, names=('a', 'b', 'c', 'd'))
a, b, c, d = Pg.gens()
Og = matrix(Pg, [[a, b], [c, d]])
Ig = identity_matrix(Pg, 2)
omega_g = vector(Pg, [1, 0, 0, 1])
check("coevaluation Ward identity holds for an arbitrary 2x2 operator",
      delta(Og, Ig) * omega_g == 0)

# -----------------------------------------------------------------------------
# 3. Square the residuals: a positive local gluing Hamiltonian
# -----------------------------------------------------------------------------
KZ = DZ.transpose() * DZ / 2
KX = DX.transpose() * DX / 2
Hsync = KZ + KX

ZZ = Zg.tensor_product(Zg)
XX = Xg.tensor_product(Xg)
JJ = J.tensor_product(J)

check("first Ward square is I-Z tensor Z", KZ == I4 - ZZ)
check("second Ward square is I-X tensor X", KX == I4 - XX)
check("isotropic synchronization Hamiltonian is 2I-ZZ-XX",
      Hsync == 2 * I4 - ZZ - XX)
check("the two Ward squares commute", KZ * KX == KX * KZ)
check("coevaluation has exactly zero mismatch energy", Hsync * omega == 0)
check("common zero-mode space is one-dimensional", Hsync.right_kernel().dimension() == 1)

hpoly = Hsync.charpoly()
u = hpoly.parent().gen()
check("Ward-square spectrum is 0,2,2,4",
      hpoly == u * (u - 2) ** 2 * (u - 4))

# The energy is manifestly nonnegative over the real Brandt metric because
# it is a sum of adjoint squares.  The exact spectrum independently verifies
# the four finite eigenvalues.

# -----------------------------------------------------------------------------
# 4. No equal-coupling fine tuning is needed
# -----------------------------------------------------------------------------
Pw = PolynomialRing(K, names=('alpha', 'beta'))
alpha, beta = Pw.gens()
KZ_w = matrix(Pw, KZ)
KX_w = matrix(Pw, KX)
Hweighted = alpha * KZ_w + beta * KX_w
wpoly = Hweighted.charpoly()
v = wpoly.parent().gen()
expected_wpoly = v * (v - 2 * alpha) * (v - 2 * beta) * (v - 2 * (alpha + beta))
check("weighted Ward-square spectrum is exact",
      wpoly == expected_wpoly)

# Hence alpha>0 and beta>0 give a unique zero mode.  This inference uses the
# displayed exact factorization; no numerical positivity test is substituted.

# -----------------------------------------------------------------------------
# 5. The pair-Casimir projector is the joint Ward-kernel projector
# -----------------------------------------------------------------------------
PZ_match = (I4 + ZZ) / 2
PX_match = (I4 + XX) / 2
Pzero = PZ_match * PX_match
Casimir_pair = ZZ + XX + JJ

check("matching projectors commute", PZ_match * PX_match == PX_match * PZ_match)
check("product of matching projectors is the coevaluation projector", Pzero == rho)
check("oriented product gives JJ", ZZ * XX == JJ)
check("joint-kernel projector equals the pair-Casimir formula",
      Pzero == (I4 + Casimir_pair) / 4)
check("pair Casimir is spectral flattening of the Ward projector",
      Casimir_pair == 4 * Pzero - I4)

# One generator alone leaves a two-dimensional matched sector; both independent
# golden generators are required to isolate one ray.
check("Z matching alone has a two-dimensional zero space", KZ.right_kernel().dimension() == 2)
check("X matching alone has a two-dimensional zero space", KX.right_kernel().dimension() == 2)
check("both golden Ward constraints isolate one ray", Hsync.right_kernel().dimension() == 1)

# -----------------------------------------------------------------------------
# 6. The equal-weight square is independent of rotations of the two axes
# -----------------------------------------------------------------------------
Pr = PolynomialRing(K, names=('q', 'r'))
q, r = Pr.gens()
Zr = q * matrix(Pr, Zg) + r * matrix(Pr, Xg)
Xr = -r * matrix(Pr, Zg) + q * matrix(Pr, Xg)
Ir = identity_matrix(Pr, 2)
DZr = delta(Zr, Ir)
DXr = delta(Xr, Ir)
lhs_rotation = DZr.transpose() * DZr + DXr.transpose() * DXr
rhs_rotation = (q ** 2 + r ** 2) * matrix(Pr, DZ.transpose() * DZ + DX.transpose() * DX)
check("sum of Ward squares is covariant under axis rotations",
      lhs_rotation == rhs_rotation)

# -----------------------------------------------------------------------------
# 7. Boundary and machine output
# -----------------------------------------------------------------------------
print("\nDERIVATION STATUS")
print("  EXACT FROM RECEIPT 186: A, Z_g, X_g are the actual golden Brandt restriction")
print("  EXACT WARD IDENTITY: (O tensor I-I tensor O^T) vec(I)=0")
print("  EXACT PERFECT SQUARE: H_sync=K_Z+K_X, spectrum {0,2,2,4}")
print("  EXACT ROBUSTNESS: positive weights alpha,beta keep the same unique ground ray")
print("  EXACT: the joint Ward-kernel projector is (I+C_pair)/4")
print("  ASSUMED PHYSICALLY: adjacent golden cells are glued by both Ward residuals")
print("  ASSUMED PHYSICALLY: the tensor product represents two separated cells")

out_dir = os.path.join(here, "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "187_golden_pair_ward_square.json")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))

payload = {
    "receipt": int(187),
    "dependency": "186_brandt_golden_sector_bell_derivation.json",
    "dependency_checks": "166/166",
    "ward_residual": "Delta_O=O tensor I-I tensor O^T",
    "perfect_square_hamiltonian": "H_sync=(Delta_Z^T Delta_Z+Delta_X^T Delta_X)/2",
    "equivalent_form": "H_sync=2I-Z_g tensor Z_g-X_g tensor X_g",
    "spectrum": [int(0), int(2), int(2), int(4)],
    "weighted_spectrum": ["0", "2 alpha", "2 beta", "2(alpha+beta)"],
    "unique_ground_for": "alpha>0 and beta>0",
    "ground_projector": "P_0=(I+Zg tensor Zg)(I+Xg tensor Xg)/4=(I+C_pair)/4",
    "physical_assumptions_not_derived": [
        "two physical golden cells compose by the displayed tensor product",
        "their gluing action contains both golden Ward mismatch squares with positive weights",
        "the tensor factors realize separated laboratory parties",
    ],
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 82)
