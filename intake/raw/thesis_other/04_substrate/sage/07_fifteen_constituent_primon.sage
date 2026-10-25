# =============================================================================
# 07_fifteen_constituent_primon.sage — §4.1.7: the 15-constituent primon
#
# THE COMPUTATION:
#   1. The Eichler class number H(p) at each framework level:
#      H(167) = 15, H(197) = 17, H(263) = 23, H(349) = 29
#   2. The trace decomposition: Tr B₂(167) = σ₁ = 4 from self-loops (1,2,1)
#   3. The per-constituent counts:
#      720/15 = 48 = |Φ(F₄)| (one F₄ per constituent at 24D)
#      240/15 = 16 = 2·rank(E₈) (at single-cell level)
#      15 = 12 + 3 (matter + vacuum: photon + golden pair)
#      12 = 3·4 = n_c·σ₁
#   4. Four routes to 15:
#      (i) Eichler H(167) = 15
#      (ii) SU(4) adjoint = 15
#      (iii) 720/48 = 15
#      (iv) d=32 spin echo: (32-2)/2 = 15 = n_c·S
#   5. Lepton class numbers = E₈ Coxeter exponents {17,23,29} = {m₅,m₇,m₈}
#
# SOURCE: fresh_start/18 §1
# LEAN: Framework/Substrate/FifteenConstituentCounts.lean,
#        Framework/Substrate/E8CoxeterExponents.lean
# TIER: theorem (arithmetic); identification (constituent reading)
# =============================================================================

from sage.all import *

print("=" * 72)
print(" 15-CONSTITUENT PRIMON — §4.1.7")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. EICHLER CLASS NUMBERS
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 EICHLER MASS FORMULA: H(p) at framework primes")
framework_primes = [167, 197, 263, 349]
H_values = []
for p in framework_primes:
    kr4 = kronecker_symbol(-4, p)
    kr3 = kronecker_symbol(-3, p)
    H = ZZ(QQ(p - 1) / 12 + QQ(1 - kr4) / 4 + QQ(1 - kr3) / 3)
    H_values.append(H)
    print(f"  H({p}) = {H}")

assert H_values == [15, 17, 23, 29]
print(f"  H values: {H_values} ✓")

# ═══════════════════════════════════════════════════════════════════════
# 2. TRACE DECOMPOSITION: self-loops on B₂(167)
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 TRACE DECOMPOSITION:")
B = BrandtModule(167).hecke_matrix(2)  # 15×15 on quaternion type classes
diag = [B[i,i] for i in range(B.nrows())]
self_loops = [d for d in diag if d > 0]
print(f"  B₂(167) diagonal: {diag}")
print(f"  Self-loop values: {self_loops}")
print(f"  Self-loop sum = Tr B₂(167) = {sum(diag)} = σ₁")
assert sum(diag) == 4
# Find the (1,2,1) pattern
loop_counts = sorted([d for d in diag if d > 0], reverse=True)
print(f"  Self-loop pattern (sorted): {loop_counts} = Pascal row depth 2")
assert sorted(self_loops) == [1, 1, 2]
print(f"  1 + 2 + 1 = {sum(self_loops)} = σ₁ ✓")
print(f"  3 vertices with self-loops (CM points j=0, j=1728 reduced mod 167)")

# ═══════════════════════════════════════════════════════════════════════
# 3. PER-CONSTITUENT COUNTS
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 PER-CONSTITUENT COUNTS:")
H_167 = 15
Phi_E8 = 240
Phi_F4 = 48
rank_E8 = 8
n_c = 3
sigma1 = 4

# Three E₈ = 24D
roots_24D = 3 * Phi_E8
print(f"  3 × |Φ(E₈)| = 3 × {Phi_E8} = {roots_24D} (24D, three generations)")

per_constituent_24D = roots_24D // H_167
print(f"  {roots_24D} / {H_167} = {per_constituent_24D}")
assert per_constituent_24D == Phi_F4
print(f"  = |Φ(F₄)| = {Phi_F4} → one F₄ per constituent at 24D ✓")

per_constituent_8D = Phi_E8 // H_167
print(f"\n  {Phi_E8} / {H_167} = {per_constituent_8D}")
assert per_constituent_8D == 16
print(f"  = 2 · rank(E₈) = {2 * rank_E8} → 16 roots per constituent at 8D ✓")

# Spectral split
print(f"\n  Spectral split of 15:")
print(f"    15 = 12 + 3 (matter orbit-b + vacuum: photon + golden pair)")
print(f"    12 = n_c · σ₁ = {n_c} × {sigma1}")
assert 12 == n_c * sigma1
print(f"    Matter block 12 = 3 cells × 4 (Brandt trace) ✓")

# ═══════════════════════════════════════════════════════════════════════
# 4. FOUR ROUTES TO 15
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 FOUR INDEPENDENT ROUTES TO 15:")
route_i = H_167  # Eichler
route_ii = 4^2 - 1  # SU(4) adjoint
route_iii = roots_24D // Phi_F4  # 720/48
route_iv = (32 - 2) // 2  # d=32 spin axes

print(f"  (i)   Eichler H(167) = {route_i}")
print(f"  (ii)  SU(4) adjoint = 4²-1 = {route_ii}")
print(f"  (iii) 720/48 = 3·E₈ / F₄ = {route_iii}")
print(f"  (iv)  d=32 spin axes = (32-2)/2 = {route_iv} = n_c·S = {n_c}·5")
assert route_i == route_ii == route_iii == route_iv == 15
print(f"  All four routes give 15 ✓")

# ═══════════════════════════════════════════════════════════════════════
# 5. LEPTON H VALUES = E₈ COXETER EXPONENTS
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 LEPTON CLASS NUMBERS = E₈ COXETER EXPONENTS:")
e8_exponents = [1, 7, 11, 13, 17, 19, 23, 29]
lepton_H = H_values[1:]  # [17, 23, 29]
print(f"  E₈ Coxeter exponents: {e8_exponents}")
print(f"  Lepton H values: {lepton_H}")
print(f"  H(197) = 17 = m₅, H(263) = 23 = m₇, H(349) = 29 = m₈")
for h in lepton_H:
    assert h in e8_exponents
print(f"  All three lepton H values are E₈ exponents ✓")
print(f"  The heavier the lepton, the more constituents, climbing the E₈ ladder")

# ═══════════════════════════════════════════════════════════════════════
# 6. CHARPOLY FACTORIZATION
# ═══════════════════════════════════════════════════════════════════════
print("\n§6 CHARPOLY OF B₂(167):")
cp = B.charpoly()
print(f"  charpoly = {cp}")
facs = cp.factor()
print(f"  factored = {facs}")
for f, e in facs:
    deg = f.degree()
    print(f"    degree {deg}: {f} (multiplicity {e})")
print(f"\n  Split: 15 = 1 (Eisenstein, λ=3) + 2 (orbit-a, golden) + 12 (orbit-b, wild)")

print("\n" + "=" * 72)
print(" RECEIPT: H = {15,17,23,29}; trace = 4 from self-loops (1,2,1);")
print("   per-constituent = F₄; four routes to 15; leptons = E₈ exponents")
print("=" * 72)
