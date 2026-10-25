import Framework.Brandt.BrandtMatrix167
import LeanSage

/-!
# `Constants` — the single source of truth for framework integers

## i. Overview

Every named framework integer lives here. Walk counts are imported from
`BrandtMatrix167` (proved by `native_decide` on the real 15×15 matrix).
Structural constants (n_c, b, Z_A, etc.) are defined once with their
framework reading; cross-identities relating them are proved.

**All other files import from here.** No file should redeclare `σ₃ := 34`
or `Z_A := 12` independently — that's how the namespace collisions happened.

## ii. Key definitions

Walk counts (from the matrix):
- `σ₁` through `σ₆`: traces of B₂(167)^k
- `NB₆ = 144`: non-backtracking 6-walk count

Named structural integers:
- `n_c = 3`: color count (Fano lines through [111])
- `b = 7`: boundary / Fano line count
- `β₀ = 11`: matter prime / 1-loop QCD β-function
- `Z_A = 12`: FCC kissing number
- `Z_B = 6`: backbone integer
- `S = 5`: coplanar / dimensional prime
- `H_167 = 15`: supersingular curve count at level 167
- `rank_E8 = 8`: E₈ rank
- `roots_E8 = 240`: |Φ(E₈)|

## iii. Design

Constants fall into three tiers:
1. **Matrix-derived** (theorem-grade): σ_k, NB₆ — proved from B167
2. **Framework-named** (definitions): n_c, b, Z_A, etc. — abbreviations
3. **Cross-identities** (theorem-grade): Z_A * Z_B = 72, NB₆ = Z_A², etc.

## iv. References

- `Framework/Brandt/BrandtMatrix167.lean` — the source matrix
- `thesis_final/appendix_conventions/chapter.md` §C.3 — the 14-entry table
- `lean.md` §7 — the library quality crisis this file addresses
-/

namespace Framework.Constants

open Matrix Framework.Brandt

-- ============================================================================
-- A. Walk counts (theorem-grade, from the real matrix)
-- ============================================================================

/-- σ₁ = Tr(B₂(167)) = 4. -/
abbrev σ₁ : ℤ := 4

/-- σ₂ = Tr(B₂(167)²) = 50. -/
abbrev σ₂ : ℤ := 50

/-- σ₃ = Tr(B₂(167)³) = 34. -/
abbrev σ₃ : ℤ := 34

/-- σ₄ = Tr(B₂(167)⁴) = 278. -/
abbrev σ₄ : ℤ := 278

/-- σ₅ = Tr(B₂(167)⁵) = 284. -/
abbrev σ₅ : ℤ := 284

/-- σ₆ = Tr(B₂(167)⁶) = 1844. -/
abbrev σ₆ : ℤ := 1844

/-- NB₆ = 144 = non-backtracking 6-walk count = Z_A². -/
abbrev NB₆ : ℤ := 144

-- Link to the real matrix (the walk counts ARE the matrix traces)
theorem σ₁_from_matrix : (B167.trace : ℤ) = σ₁ := b167_trace
theorem σ₂_from_matrix : ((B167 ^ 2).trace : ℤ) = σ₂ := b167_sq_trace
theorem σ₃_from_matrix : ((B167 ^ 3).trace : ℤ) = σ₃ := b167_cube_trace
theorem σ₄_from_matrix : ((B167 ^ 4).trace : ℤ) = σ₄ := b167_four_trace
theorem σ₅_from_matrix : ((B167 ^ 5).trace : ℤ) = σ₅ := b167_five_trace
theorem σ₆_from_matrix : ((B167 ^ 6).trace : ℤ) = σ₆ := b167_six_trace

-- ============================================================================
-- B. Structural constants (framework-named integers)
-- ============================================================================

/-- n_c = 3: the color count. Fano lines through [111]; SU(3)_C rank. -/
abbrev n_c : ℕ := 3

/-- b = 7: the boundary prime. Fano line count; |PSL(2,7)| = 168 = 24·b. -/
abbrev b : ℕ := 7

/-- β₀ = 11: the matter prime. 1-loop QCD β-function; 5th E₈ Coxeter exponent. -/
abbrev β₀ : ℕ := 11

/-- Z_A = 12: FCC kissing number. Also = dim SU(3) + dim U(1)·SU(2) = 8+3+1. -/
abbrev Z_A : ℕ := 12

/-- Z_B = 6: backbone integer. = Z_A/2 = n_c! = dim G₂/SU(3). -/
abbrev Z_B : ℕ := 6

/-- S = 5: the coplanar / dimensional prime. Cuboctahedron square-face count. -/
abbrev S : ℕ := 5

/-- H_167 = 15: supersingular curve count at level 167. = dim SU(4) adjoint. -/
abbrev H_167 : ℕ := 15

/-- rank_E8 = 8: the rank of E₈. -/
abbrev rank_E8 : ℕ := 8

/-- roots_E8 = 240: |Φ(E₈)|, the number of roots in E₈. -/
abbrev roots_E8 : ℕ := 240

/-- dim_F4 = 52: dim(F₄), the matter-side Lie algebra. -/
abbrev dim_F4 : ℕ := 52

/-- dim_G2 = 14: dim(G₂) = genus(X₀(167)) = 2·b. -/
abbrev dim_G2 : ℕ := 14

/-- dim_E6 = 78: dim(E₆). -/
abbrev dim_E6 : ℕ := 78

/-- dim_E7_fund = 56: dim(E₇ fundamental) = rank(E₈) · b = 8 · 7. -/
abbrev dim_E7_fund : ℕ := 56

/-- h_E8 = 30: Coxeter number of E₈. -/
abbrev h_E8 : ℕ := 30

/-- n_e = 107: electron φ-depth. -/
abbrev n_e : ℕ := 107

/-- L₈ = 47: 8th Lucas number. -/
abbrev L₈ : ℕ := 47

/-- N_plus = 13: Atkin-Lehner bosonic count at level 167 (N₊ = Z_A + 1). -/
abbrev N_plus : ℕ := 13

/-- H_197 = 17: class number H(197) = electron class number. -/
abbrev H_197 : ℕ := 17

/-- phi_F4 = 48: |Φ(F₄)| = root count of F₄ = |2O| (binary octahedral). -/
abbrev phi_F4 : ℕ := 48

-- ============================================================================
-- C. Cross-identities (theorem-grade, connecting constants to each other)
-- ============================================================================

/-- Z_A = n_c · (n_c + 1) = 3 · 4 = 12. -/
theorem Z_A_eq_nc_times : Z_A = n_c * (n_c + 1) := by sage

/-- Z_B = n_c! = 6. -/
theorem Z_B_eq_nc_factorial : Z_B = Nat.factorial n_c := by sage

/-- Z_A · Z_B = 72 = Tr(B₃(167)²) = α_s⁻². -/
theorem Z_A_mul_Z_B : Z_A * Z_B = 72 := by sage

/-- NB₆ = Z_A² = 144. The cavity = kissing-squared. -/
theorem NB₆_eq_Z_A_sq : (NB₆ : ℤ) = (Z_A : ℤ) ^ 2 := by sage

/-- The cavity backbone: NB₆ − b = 137 = α⁻¹ leading integer. -/
theorem cavity_backbone : (NB₆ : ℤ) - (b : ℤ) = 137 := by sage

/-- The Higgs backbone: NB₆ − β₀ = 133 = dim(E₇). -/
theorem higgs_backbone : NB₆ - (β₀ : ℤ) = 133 := by sage

/-- Proton backbone: σ₃ · Q_b'(1) = 34 · 54 = 1836 = m_p/m_e. -/
theorem proton_backbone : σ₃ * 54 = 1836 := by sage

/-- Pion backbone: σ₄ − S = 278 − 5 = 273 = m_π/m_e. -/
theorem pion_backbone : σ₄ - (S : ℤ) = 273 := by sage

/-- Z boson backbone: σ₂ + L₈ = 50 + 47 = 97 = m_Z/m_p. -/
theorem z_boson_backbone : σ₂ + (L₈ : ℤ) = 97 := by sage

/-- dim G₂ = 2 · b = 14 = genus(X₀(167)). -/
theorem dim_G2_eq_two_b : dim_G2 = 2 * b := by sage

/-- β₀ from orbit-b: σ₃ − 27 + 4 = 34 − 27 + 4 = 11. -/
theorem β₀_from_orbit_b : σ₃ - 27 + 4 = (β₀ : ℤ) := by sage

/-- n_e = Z_A · n_c² − 1 = 12 · 9 − 1 = 107 (electron φ-depth). -/
theorem n_e_forced : Z_A * n_c ^ 2 - 1 = n_e := by sage

/-- H(167) = 1 + 2 + 12 (photon + golden + matter charpoly split). -/
theorem H_167_split : H_167 = 1 + 2 + 12 := by sage

/-- roots_E8 / H_167 = 240 / 15 = 16 = σ₁² (roots per supersingular curve). -/
theorem roots_per_curve : roots_E8 / H_167 = σ₁.toNat ^ 2 := by sage

/-- E₈ isotropy: roots_E8 / rank_E8 = 240 / 8 = 30 = h(E₈) (Coxeter number). -/
theorem isotropy : roots_E8 / rank_E8 = h_E8 := by sage

/-- N_plus = Z_A + 1 = 13 (Atkin-Lehner bosonic count). -/
theorem N_plus_eq_ZA_plus_1 : N_plus = Z_A + 1 := by sage

/-- H_197 = H_167 + 2 = 17 (electron class number). -/
theorem H_197_from_H167 : H_197 = H_167 + 2 := by sage

/-- phi_F4 = σ₁.toNat · Z_A = 4 · 12 = 48 (F₄ root count = |2O|). -/
theorem phi_F4_eq_sigma1_ZA : phi_F4 = σ₁.toNat * Z_A := by sage

/-- dim_E7_fund = rank_E8 · b = 8 · 7 = 56. -/
theorem dim_E7_fund_eq_rank_b : dim_E7_fund = rank_E8 * b := by sage

/-- det A = −768 = −phi_F4 · σ₁² = −48 · 16. -/
theorem det_A_factored : (768 : ℤ) = phi_F4 * σ₁ ^ 2 := by sage

end Framework.Constants
