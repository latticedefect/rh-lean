import OAI.NumberTheory.DirichletL.Hecke.Euler
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.MellinInversion

/-!
# One level of the twisted CM tower, in spectral form (2026-10-20)

At a prime level `p ≡ 2 mod 3`, let `P_η` be the η-twisted CM vector. Expand it in the Hecke eigenbasis
of the weight-2 Brandt module:
`S(n) = ⟨P_η, B(n) P_η⟩ = Σ_f w_f λ_f(n)`, with `w_f = |⟨P_η, f⟩|²/‖f‖²`.

* The Eisenstein (photon) line drops out: `⟨P_η, 1⟩ = Σ_x η(x) = 0`. So only cusp forms `f` appear.
* **Positivity:** `w_f ≥ 0`. These are Gross–Waldspurger central values.
* **Mass:** `Σ_f w_f = S(1) = ‖P_η‖² = h·w = 6`.
* **Deligne (input):** `|λ_f(n)| ≤ d(n)√n`.
* **CM window (input):** `S(n) = c·a_η(n)` for `n < N ≈ p/|D|`. This is Deuring lifting, and it is
  measured exactly in `TWISTED_CM_RESULTS.md`.

Proved (standard axioms):
* `norm_coeff_le`: `|S(n)| ≤ 6·d(n)√n ≤ 6·n^{3/2}`. Positivity plus Deligne plus the photon removed
  (the photon alone would give `σ₁(n) ~ n`).
* `LSeries_ne_zero`: **a zero-free half-plane at every level.** The tower's complex-time evolution
  `𝒮(s) = Σ S(n) n^{−s}` has no zeros on `Re s ≥ 7/2`, with the same half-plane for all `p`:
  `|𝒮(s) − 6| ≤ 6(π²/6 − 1) < 6`.

Stated:
* `WindowBound`: the finite-level target. The level's own signal is `O(x^{½+c+ω})` on its window
  `X ≤ x ≤ N`. Over all levels this is the RH input of `CMTower.riemannHypothesis_of_window_bounds`.
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators
open Complex

namespace Bridge.CMWindow
open SevenEighths SevenEighths.HeckeFamily

/-- **One level of the twisted CM tower, in spectral form.** -/
structure Level where
  ι : Type
  [fin : Fintype ι]
  /-- `w_f = |⟨P_η, f⟩|²/‖f‖²` -/
  w : ι → ℝ
  w_nonneg : ∀ f, 0 ≤ w f
  /-- `Σ_f w_f = ‖P_η‖² = h·w = 6` -/
  mass : ∑ f, w f = 6
  /-- Hecke eigenvalues of the weight-2 cusp forms (arithmetic normalization) -/
  lam : ι → ℕ → ℝ
  lam_one : ∀ f, lam f 1 = 1
  /-- **Deligne (1974), input:** `|λ_f(n)| ≤ d(n)√n` -/
  deligne : ∀ f n, |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n

attribute [instance] Level.fin

namespace Level

variable (L : Level)

/-- The level's coefficients `S(n) = Σ_f w_f λ_f(n)`. -/
def coeff (n : ℕ) : ℂ := ∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)

theorem coeff_one : L.coeff 1 = 6 := by
  unfold coeff
  simp only [L.lam_one, Complex.ofReal_one, mul_one]
  exact_mod_cast L.mass

/-- **Positivity + Deligne:** `|S(n)| ≤ 6·d(n)√n`. -/
theorem norm_coeff_le_deligne (n : ℕ) :
    ‖L.coeff n‖ ≤ 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by
  unfold coeff
  calc ‖∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖
      ≤ ∑ f, ‖((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ f, L.w f * |L.lam f n| := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (L.w_nonneg f)]
    _ ≤ ∑ f, L.w f * ((n.divisors.card : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (L.deligne f n) (L.w_nonneg f))
    _ = 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by rw [← Finset.sum_mul, L.mass]

/-- `|S(n)| ≤ 6·n^{3/2}`. -/
theorem norm_coeff_le (n : ℕ) : ‖L.coeff n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine (L.norm_coeff_le_deligne n).trans ?_
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)

/-- Each term past `n = 1` is at most `6/n²` on `Re s ≥ 7/2`. -/
theorem norm_term_le (s : ℂ) (hs : 7 / 2 ≤ s.re) (n : ℕ) :
    ‖LSeries.term L.coeff s n‖ ≤ 6 * (1 / (n : ℝ) ^ 2) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · positivity
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hle : (n : ℝ) ^ ((7 : ℝ) / 2) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le h1 hs
    have h72 : (n : ℝ) ^ ((7 : ℝ) / 2) = (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
    calc ‖L.coeff n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := L.norm_coeff_le n
      _ = 6 * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ ((7 : ℝ) / 2) := by
          rw [h72]; field_simp
      _ ≤ 6 * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ s.re :=
          mul_le_mul_of_nonneg_left hle (by positivity)

theorem summable_term (s : ℂ) (hs : 7 / 2 ≤ s.re) : Summable (LSeries.term L.coeff s) :=
  Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left 6) (L.norm_term_le s hs)

/-- **Zero-free half-plane at every level:** `|𝒮(s) − 6| ≤ 6(π²/6 − 1) < 6` on `Re s ≥ 7/2`. -/
theorem norm_LSeries_sub_six_lt (s : ℂ) (hs : 7 / 2 ≤ s.re) :
    ‖LSeries L.coeff s - 6‖ < 6 := by
  have hsum := L.summable_term s hs
  have hsplit := hsum.tsum_eq_add_tsum_ite 1
  have h1 : LSeries.term L.coeff s 1 = 6 := by
    rw [LSeries.term_def]; simp [L.coeff_one]
  have hrest : LSeries L.coeff s - 6 =
      ∑' n, (if n = 1 then 0 else LSeries.term L.coeff s n) := by
    unfold LSeries; rw [hsplit, h1]; ring
  -- the comparison series `Σ_{n ≠ 1} 6/n² = 6(π²/6 − 1)`
  have hz : HasSum (Function.update (fun n : ℕ => 1 / (n : ℝ) ^ 2) 1 0) (0 - 1 + Real.pi ^ 2 / 6) := by
    have := hasSum_zeta_two.update 1 0
    simpa using this
  have hcmp : ∀ n, ‖(if n = 1 then 0 else LSeries.term L.coeff s n)‖ ≤
      6 * Function.update (fun n : ℕ => 1 / (n : ℝ) ^ 2) 1 0 n := by
    intro n
    by_cases hn : n = 1
    · subst hn; simp
    · rw [Function.update_of_ne hn]
      simp only [hn, ↓reduceIte]
      exact L.norm_term_le s hs n
  have hbound : ‖∑' n, (if n = 1 then 0 else LSeries.term L.coeff s n)‖ ≤
      6 * (0 - 1 + Real.pi ^ 2 / 6) :=
    tsum_of_norm_bounded (hz.mul_left 6) hcmp
  have hpi : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [hrest]
  linarith

theorem LSeries_ne_zero (s : ℂ) (hs : 7 / 2 ≤ s.re) : LSeries L.coeff s ≠ 0 := by
  intro h
  have := L.norm_LSeries_sub_six_lt s hs
  rw [h, zero_sub, norm_neg] at this
  norm_num at this

end Level

/-- **A level of the tower of `η`:** the spectral data plus the CM window `S(n) = c·a_η(n)` for `n < N`
(Deuring lifting, Gross–Zagier). -/
structure LevelOf (η : Character) extends Level where
  c : ℂ
  c_ne : c ≠ 0
  N : ℕ
  cm_window : ∀ n, n < N → toLevel.coeff n = c * ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n

/-- The level's own signal on the line `Re w = σ₀`: OpenAI's `signal` with `1/L(η, ·)` replaced by the
level's complex-time inverse. -/
def levelSignal {η : Character} (L : LevelOf η) (σ₀ c x : ℝ) : ℂ :=
  (x : ℂ) ^ (c : ℂ) * mellinInv (-σ₀)
    (fun s => Complex.exp ((-s - 5 / 6) ^ 2) * (L.c⁻¹ * LSeries L.coeff (-s))⁻¹) x

/-- **The finite-level target.** The level's own signal is `O(x^{½+c+ω})` on its window `X ≤ x ≤ N`. -/
def WindowBound {η : Character} (L : LevelOf η) (σ₀ c ω B X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → x ≤ L.N → ‖levelSignal L σ₀ c x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω)

end Bridge.CMWindow

end

end OAI

#print axioms OAI.Bridge.CMWindow.Level.norm_coeff_le
#print axioms OAI.Bridge.CMWindow.Level.norm_LSeries_sub_six_lt
#print axioms OAI.Bridge.CMWindow.Level.LSeries_ne_zero
