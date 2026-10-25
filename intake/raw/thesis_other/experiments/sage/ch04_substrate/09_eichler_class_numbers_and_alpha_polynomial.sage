# =============================================================================
# 09_eichler_class_numbers_and_alpha_polynomial.sage
#
# THE COMPUTATION:
#   1. Eichler mass formula: type class count H(p) at each framework prime
#      H(p) = (p-1)/12 + (1 - (-4/p))/4 + (1 - (-3/p))/3
#      giving H = {15, 17, 23, 29} at p = {167, 197, 263, 349}
#
#   2. α⁻¹ backbone as polynomial in isogeny prime q:
#      α⁻¹ = 16q² + 28q + 17 = σ₁²·q² + dim(SO(8))·q + H(197)
#      At q = 2: 64 + 56 + 17 = 137
#
#   3. Imaginary-quadratic class numbers h(Q(√-p)) at framework primes
#      h = {11, 10, 13, 14}, summing to 48 = |Φ(F₄)|
#
#   4. E₈ Coxeter exponent match: lepton H values {17, 23, 29} = {m₅, m₇, m₈}
#
# TIER: computation-grade (Eichler formula is theorem; readings are identification)
# =============================================================================

from sage.all import *

print("=" * 72)
print(" EICHLER CLASS NUMBERS AND α⁻¹ POLYNOMIAL")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. EICHLER MASS FORMULA — type class count H(p)
# ═══════════════════════════════════════════════════════════════════════
# The Eichler mass formula gives the number of isomorphism classes of
# supersingular elliptic curves over F_{p²} (= type classes of left
# ideal classes in the maximal order of B_{p,∞}).

print("\n§1 EICHLER MASS FORMULA: H(p) = (p-1)/12 + (1-(-4/p))/4 + (1-(-3/p))/3")
print(f"  {'p':>5}  {'(p-1)/12':>10}  {'(-4/p)':>7}  {'(-3/p)':>7}  {'H(p)':>6}  {'floor(p/12)':>12}  {'ε':>3}")

framework_primes = [167, 197, 263, 349]
H_values = []

for p in framework_primes:
    kr4 = kronecker_symbol(-4, p)
    kr3 = kronecker_symbol(-3, p)
    H = QQ((p - 1)) / 12 + QQ(1 - kr4) / 4 + QQ(1 - kr3) / 3
    H_int = ZZ(H)
    H_values.append(H_int)
    fl = p // 12
    eps = H_int - fl
    print(f"  {p:5d}  {str(QQ(p-1)/12):>10}  {kr4:>7d}  {kr3:>7d}  {H_int:>6d}  {fl:>12d}  {eps:>3d}")

print(f"\n  H values: {H_values}")
assert H_values == [15, 17, 23, 29], f"Expected [15,17,23,29], got {H_values}"
print("  H(167)=15, H(197)=17, H(263)=23, H(349)=29 ✓")

# ═══════════════════════════════════════════════════════════════════════
# 2. E₈ COXETER EXPONENT MATCH
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 E₈ COXETER EXPONENTS:")
e8_exponents = [1, 7, 11, 13, 17, 19, 23, 29]
lepton_H = H_values[1:]  # [17, 23, 29] at electron, muon, tau levels
print(f"  E₈ exponents: {e8_exponents}")
print(f"  Lepton H values: {lepton_H}")
print(f"  Match: {lepton_H} = {{m₅, m₇, m₈}} of E₈")
for h in lepton_H:
    assert h in e8_exponents, f"{h} not an E₈ exponent"
print("  All three lepton class numbers are E₈ Coxeter exponents ✓")

# ═══════════════════════════════════════════════════════════════════════
# 3. IMAGINARY-QUADRATIC CLASS NUMBERS h(Q(√-p))
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 IMAGINARY-QUADRATIC CLASS NUMBERS h(Q(√-p)):")
h_values = []
for p in framework_primes:
    K = QuadraticField(-p)
    h = K.class_number()
    h_values.append(h)
    print(f"  h(Q(√-{p})) = {h}")

h_sum = sum(h_values)
print(f"\n  Sum: {' + '.join(str(h) for h in h_values)} = {h_sum}")
assert h_sum == 48, f"Expected 48, got {h_sum}"
print(f"  = |Φ(F₄)| = |2O| (binary octahedral order) ✓")

# ═══════════════════════════════════════════════════════════════════════
# 4. α⁻¹ BACKBONE AS POLYNOMIAL IN q
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 α⁻¹ BACKBONE AS POLYNOMIAL IN q:")
print("  Framework: Z_A = 4(q+1), b = |1 - 4q| = 4q-1 (for q ≥ 1)")
print("  α⁻¹ = Z_A² - b = 16(q+1)² - (4q-1)")

R.<q> = QQ['q']
ZA_poly = 4*(q + 1)
b_poly = 4*q - 1
alpha_inv_poly = ZA_poly^2 - b_poly
print(f"\n  α⁻¹(q) = {alpha_inv_poly}")
print(f"         = 16q² + 28q + 17")

# Verify coefficients
coeffs = alpha_inv_poly.coefficients(sparse=False)
print(f"\n  Coefficients: {coeffs}")
print(f"    constant = {coeffs[0]} = H(197) (electron class number)")
print(f"    linear   = {coeffs[1]} = dim SO(8) = σ₁·b")
print(f"    quadratic = {coeffs[2]} = σ₁² = 4²")

assert coeffs[0] == 17
assert coeffs[1] == 28
assert coeffs[2] == 16

# Evaluate at q = 2
val = alpha_inv_poly(q=2)
print(f"\n  At q = 2: α⁻¹ = 16·4 + 28·2 + 17 = 64 + 56 + 17 = {val}")
assert val == 137
print("  = 137 ✓")

# Also at other primes for comparison
print("\n  At other small primes:")
for qq in [2, 3, 5, 7]:
    print(f"    q = {qq}: α⁻¹(q) = {alpha_inv_poly(q=qq)}")

# ═══════════════════════════════════════════════════════════════════════
# 5. CROSS-CHECK: coefficient identities
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 COEFFICIENT IDENTITIES:")
sigma1 = 4
b = 7
n_c = 3
Z_A = 12
Z_B = 6

print(f"  17 = H(197) = σ₁² + 1 = {sigma1**2 + 1}")
print(f"  28 = dim SO(8) = σ₁·b = {sigma1 * b}")
print(f"  28 = Z_A + σ₁·σ₁ = {Z_A + sigma1**2}")
assert 28 == sigma1 * b == Z_A + sigma1**2
print(f"  16 = σ₁² = 2·rank(E₈) = {sigma1**2}")
print(f"  det A = -768 = -48·σ₁² = -|Φ(F₄)|·σ₁² = {-48 * sigma1**2}")

print(f"\n  Full factorization of α⁻¹ = 137:")
print(f"    137 is PRIME")
assert is_prime(137)
print(f"    137 = 144 - 7 = Z_A² - b")
print(f"    137 = 16·4 + 28·2 + 17 = σ₁²·q² + dim(SO(8))·q + H(197)")

print("\n" + "=" * 72)
print(" RECEIPT: H(p) = {15,17,23,29}; h-sum = 48 = |Φ(F₄)|;")
print("   α⁻¹ = 16q² + 28q + 17 with framework-integer coefficients")
print("=" * 72)
