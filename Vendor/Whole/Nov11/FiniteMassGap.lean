-- VENDORED from intake/raw/plans_2026-11-11/ym_dictionary/FiniteMassGap.lean@e564bc91 (whole file, sealed as it is; source sha256 becae1b7bde755f981143023d4c9124a53f67227a4f18ccd89ecda57885f3a9b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_KreinLanger_ham_selfAdjoint_ip
import Theorems.Thm_RH_KreinLanger_ham_photon
import Theorems.Thm_RH_KreinLanger_ham_cusp_bounds
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_conj
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_ip_self_re_eq
import Theorems.Thm_RH_BrandtTower_ip_self_im
import Theorems.Thm_RH_BrandtTower_fromE_toE
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_mass_pos

/-!
# The mass gap of the Brandt Hamiltonian, in the Jaffe–Witten form

Jaffe–Witten's fourth requirement for Yang–Mills is a Hamiltonian `H ≥ 0` with `σ(H) ⊂ {0} ∪ [Δ, ∞)`, `Δ > 0`, and a
unique vacuum. On a Brandt level, with `H_ℓ = (ℓ + 1)·1 − T_ℓ` (`RH.KreinLanger.ham`), the sealed statements
`ham_selfAdjoint_ip`, `ham_photon` and `ham_cusp_bounds` give exactly that, with the vacuum the photon, `Δ = (√ℓ − 1)²`,
and `σ(H_ℓ) ⊂ {0} ∪ [(√ℓ − 1)², (√ℓ + 1)²]`. The theorems below assemble them in that form.
-/

set_option autoImplicit false
noncomputable section

namespace RH.YMDictionary

open Complex Matrix RH.BrandtTower RH.KreinLanger

variable {p : ℕ} (B : RH.BrandtTower p)

/-- `⟨0, v⟩ = 0`. Proof path: bookkeeping for the gap. -/
theorem ip_zero_left (v : Fin B.H → ℂ) : B.ip 0 v = 0 := by
  simpa using B.ip_smul_left 0 0 v

/-- `⟨u, 0⟩ = 0`. Proof path: bookkeeping for the gap. -/
theorem ip_zero_right (u : Fin B.H → ℂ) : B.ip u 0 = 0 := by
  simpa using B.ip_smul_right 0 u 0

/-- `⟨u + v, w⟩ = ⟨u, w⟩ + ⟨v, w⟩`. Proof path: bookkeeping for the gap. -/
theorem ip_add_left (u v w : Fin B.H → ℂ) : B.ip (u + v) w = B.ip u w + B.ip v w := by
  rw [← B.ip_conj w (u + v), B.ip_add_right, map_add, B.ip_conj, B.ip_conj]

/-- A nonzero vector has `Re ⟨w, w⟩ > 0`. Proof path: the eigenvalue bounds divide by it. -/
theorem ip_self_re_pos {w : Fin B.H → ℂ} (hw : w ≠ 0) : 0 < (B.ip w w).re := by
  rw [B.ip_self_re_eq]
  have h : B.toE w ≠ 0 := by
    intro h0
    apply hw
    rw [← B.fromE_toE w, h0, map_zero]
  exact pow_pos (norm_pos_iff.mpr h) 2

/-- Every vector is a multiple of the photon plus a vector orthogonal to it. Proof path: the vacuum and the cusp
space split every state. -/
theorem photon_decomp (hH : 0 < B.H) (w : Fin B.H → ℂ) :
    ∃ (c : ℂ) (w' : Fin B.H → ℂ), w = c • photon B.H + w' ∧ B.ip (photon B.H) w' = 0 := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  refine ⟨B.ip (photon B.H) w / (B.mass : ℂ),
    w - (B.ip (photon B.H) w / (B.mass : ℂ)) • photon B.H, by abel, ?_⟩
  rw [B.ip_sub_right, B.ip_smul_right, B.ip_photon_photon, div_mul_cancel₀ _ hm, sub_self]

/-- `Δ(ℓ) = (√ℓ − 1)² > 0` at every prime `ℓ`. Proof path: the gap is positive. -/
theorem gap_pos {ℓ : ℕ} (hℓ : ℓ.Prime) : 0 < (Real.sqrt ℓ - 1) ^ 2 := by
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have h1 : 1 < Real.sqrt ℓ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h0 : 0 < Real.sqrt ℓ - 1 := by linarith
  positivity

/-- The eigenvalues of `H_ℓ` are real. Proof path: self-adjointness, the first Jaffe–Witten property. -/
theorem ham_eigenvalue_im {ℓ : ℕ} {w : Fin B.H → ℂ} (hw : w ≠ 0) {E : ℂ}
    (h : ham B ℓ *ᵥ w = E • w) : E.im = 0 := by
  have h1 : B.ip (ham B ℓ *ᵥ w) w = B.ip w (ham B ℓ *ᵥ w) := ham_selfAdjoint_ip B ℓ w w
  rw [h, B.ip_smul_left, B.ip_smul_right] at h1
  have hne : B.ip w w ≠ 0 := by
    intro h0
    have hpos := ip_self_re_pos B hw
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hne h1)

/-- An eigenvector of `H_ℓ` with a nonzero eigenvalue is orthogonal to the photon. Proof path: the vacuum is
separated from every massive state. -/
theorem ham_eigen_perp {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) {w : Fin B.H → ℂ} {E : ℂ}
    (hE : E ≠ 0) (h : ham B ℓ *ᵥ w = E • w) : B.ip (photon B.H) w = 0 := by
  have h1 : B.ip (ham B ℓ *ᵥ photon B.H) w = B.ip (photon B.H) (ham B ℓ *ᵥ w) :=
    ham_selfAdjoint_ip B ℓ _ w
  rw [ham_photon B ℓ hℓ hℓp, h, B.ip_smul_right, ip_zero_left B] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hE

/-- **The spectrum of `H_ℓ`.** Every eigenvalue is `0` or real in `[(√ℓ − 1)², (√ℓ + 1)²]`. Proof path: the
Jaffe–Witten gap `σ(H) ⊂ {0} ∪ [Δ, ∞)` with `Δ = (√ℓ − 1)²`. -/
theorem ham_spectrum {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) {w : Fin B.H → ℂ} (hw : w ≠ 0)
    {E : ℂ} (h : ham B ℓ *ᵥ w = E • w) :
    E = 0 ∨ (E.im = 0 ∧ (Real.sqrt ℓ - 1) ^ 2 ≤ E.re ∧ E.re ≤ (Real.sqrt ℓ + 1) ^ 2) := by
  by_cases hE : E = 0
  · exact Or.inl hE
  right
  have him := ham_eigenvalue_im B hw h
  obtain ⟨hlo, hhi⟩ := ham_cusp_bounds B ℓ hℓ hℓp w (ham_eigen_perp B hℓ hℓp hE h)
  have hval : (B.ip w (ham B ℓ *ᵥ w)).re = E.re * ‖B.toE w‖ ^ 2 := by
    rw [h, B.ip_smul_right, Complex.mul_re, B.ip_self_im, B.ip_self_re_eq]
    ring
  rw [hval] at hlo hhi
  have hn : 0 < ‖B.toE w‖ ^ 2 := by
    rw [← B.ip_self_re_eq]
    exact ip_self_re_pos B hw
  exact ⟨him, le_of_mul_le_mul_right hlo hn, le_of_mul_le_mul_right hhi hn⟩

/-- **The vacuum is unique.** The kernel of `H_ℓ` is the line of the photon. Proof path: the Jaffe–Witten vacuum. -/
theorem ham_kernel {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ) :
    ham B ℓ *ᵥ w = 0 ↔ ∃ c : ℂ, w = c • photon B.H := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos B.H with hH | hH
    · exact ⟨0, funext fun i => absurd i.isLt (by omega)⟩
    obtain ⟨c, w', rfl, hperp⟩ := photon_decomp B hH w
    have hH0 : ham B ℓ *ᵥ w' = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, ham_photon B ℓ hℓ hℓp, smul_zero, zero_add] at h
      exact h
    obtain ⟨hlo, -⟩ := ham_cusp_bounds B ℓ hℓ hℓp w' hperp
    rw [hH0, ip_zero_right B, Complex.zero_re] at hlo
    have hg := gap_pos hℓ
    have hn : ‖B.toE w'‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖B.toE w'‖]
    have hE0 : B.toE w' = 0 := by
      have h0 : ‖B.toE w'‖ ^ 2 = 0 := le_antisymm hn (sq_nonneg _)
      simpa using h0
    have hw0 : w' = 0 := by rw [← B.fromE_toE w', hE0, map_zero]
    exact ⟨c, by rw [hw0, add_zero]⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, ham_photon B ℓ hℓ hℓp, smul_zero]

/-- **`H_ℓ ≥ 0`.** Proof path: the positivity of the Hamiltonian, the reflection-positive half of Jaffe–Witten. -/
theorem ham_nonneg {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ) :
    0 ≤ (B.ip w (ham B ℓ *ᵥ w)).re := by
  rcases Nat.eq_zero_or_pos B.H with hH | hH
  · have hw : w = 0 := funext fun i => absurd i.isLt (by omega)
    rw [hw, Matrix.mulVec_zero, ip_zero_right B, Complex.zero_re]
  obtain ⟨c, w', rfl, hperp⟩ := photon_decomp B hH w
  have hHw : ham B ℓ *ᵥ (c • photon B.H + w') = ham B ℓ *ᵥ w' := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ham_photon B ℓ hℓ hℓp, smul_zero, zero_add]
  have h0 : B.ip (photon B.H) (ham B ℓ *ᵥ w') = 0 := by
    rw [← ham_selfAdjoint_ip B ℓ, ham_photon B ℓ hℓ hℓp, ip_zero_left B]
  rw [hHw, ip_add_left B, B.ip_smul_left, h0, mul_zero, zero_add]
  obtain ⟨hlo, -⟩ := ham_cusp_bounds B ℓ hℓ hℓp w' hperp
  exact le_trans (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hlo

/-- **The finite Jaffe–Witten mass gap on a Brandt level.** At every Hecke prime `ℓ` away from the level,
`H_ℓ = (ℓ + 1)·1 − T_ℓ` is self-adjoint and nonnegative, its kernel is the photon line (a unique vacuum), the gap
`Δ = (√ℓ − 1)²` is positive, and every other eigenvalue is real in `[Δ, (√ℓ + 1)²]`. Proof path: the gap half of the
Yang–Mills reading of the route (`Δ(2)` for the Riemann reading, `Δ(3)` for the SU(3) one). -/
theorem finite_massGap {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    (∀ u v, B.ip (ham B ℓ *ᵥ u) v = B.ip u (ham B ℓ *ᵥ v)) ∧
    (∀ w, 0 ≤ (B.ip w (ham B ℓ *ᵥ w)).re) ∧
    (∀ w, ham B ℓ *ᵥ w = 0 ↔ ∃ c : ℂ, w = c • photon B.H) ∧
    0 < (Real.sqrt ℓ - 1) ^ 2 ∧
    (∀ w, w ≠ 0 → ∀ E : ℂ, ham B ℓ *ᵥ w = E • w →
      E = 0 ∨ (E.im = 0 ∧ (Real.sqrt ℓ - 1) ^ 2 ≤ E.re ∧ E.re ≤ (Real.sqrt ℓ + 1) ^ 2)) :=
  ⟨ham_selfAdjoint_ip B ℓ, ham_nonneg B hℓ hℓp, ham_kernel B hℓ hℓp, gap_pos hℓ,
    fun _ hw _ h => ham_spectrum B hℓ hℓp hw h⟩

end RH.YMDictionary

#print axioms RH.YMDictionary.ip_add_left
#print axioms RH.YMDictionary.photon_decomp
#print axioms RH.YMDictionary.gap_pos
#print axioms RH.YMDictionary.ham_eigenvalue_im
#print axioms RH.YMDictionary.ham_eigen_perp
#print axioms RH.YMDictionary.ham_spectrum
#print axioms RH.YMDictionary.ham_kernel
#print axioms RH.YMDictionary.ham_nonneg
#print axioms RH.YMDictionary.finite_massGap
