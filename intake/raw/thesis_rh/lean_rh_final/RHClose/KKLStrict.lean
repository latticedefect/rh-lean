import RHClose.StripZeros

/-!
# RHClose.KKLStrict — `Λ < ⅛` from Ki–Kim–Lee's two theorems

H. Ki, Y.-O. Kim, J. Lee, *On the de Bruijn–Newman constant*, Adv. Math. 222 (2009) 281–306
(`Refs/papers/kikimlee2009.pdf`, read whole 2026-09-23). Their `Ξ_λ` is our `H t` (`λ = t`; `Λ_theirs = 4λ^{(0)}`), so
their `Λ < ½` is our **`Λ < ⅛`**, the first improvement below de Bruijn's bound. Their proof has three parts:

1. **Theorem 1.3** (§3–4, saddle point): for `t > 0` all but finitely many zeros of `H_t` are real.
   `KKLFiniteNonreal` states the finite part.
2. **Theorem 2.7** (§2): with finitely many non-real zeros, de Bruijn's strip `√(Δ₀² − 2μ)` is attained by no zero
   (peel the real zeros by Lemma 2.1, `e^{−μD²}((z−a)g) = (z−a)h − 2μh'`; a zero on the boundary forces a Jensen chain
   and a zero of `e^{−μD²}g` of multiplicity `> N`). `KKLStrictShrink` states it for the heat family.
3. **The assembly**: this file, `lambda_lt_eighth_of_kkl`, pure trio. De Bruijn's strip on actual zeros
   (`zeros_in_strip_of_le_eighth`, from `DeBruijnStrip.deBruijn_strip` and `StripZeros.abs_im_le_of_stripApprox`),
   Theorem 2.7 at `t₀ = μ = 1/32`, and `LambdaWeld.mem_realRootedTimes_of_zeros_in_strip`.

The two inputs are named propositions, not axioms and not `sorry`. What each needs is recorded in PROOF-PATH
(2026-09-23, route 3: KKL decomposition). Corpus: no Jensen theorem for entire functions with non-real zeros, no
`e^{−μD²}` operator, no saddle-point method in any tree (searched `Jensen`, `im_logDeriv`, `saddle`, `Wiman`,
`heatOp`, `expDSq`); the polynomial sign lemma `NewmanMonotone.im_logDeriv_mul_im_neg` is the real-root case of
Jensen's theorem.
-/

namespace RHClose.KKLStrict

open Complex
open RHClose.DeBruijnNewman RHClose.DeBruijnStrip RHClose.TransformGrowth RHClose.LambdaWeld
open RHClose.StripZeros RHClose.WaveDoor RHClose.HadamardGeneral

noncomputable section

/-- **Ki–Kim–Lee, Theorem 1.3** (the finite part): at every positive time `H_t` has only finitely many
non-real zeros. -/
def KKLFiniteNonreal : Prop :=
  ∀ t : ℝ, 0 < t → {z : ℂ | H t z = 0 ∧ z.im ≠ 0}.Finite

/-- **Ki–Kim–Lee, Theorem 2.7**, for the heat family: with finitely many non-real zeros, de Bruijn's
strip bound `√(Δ₀² − 2μ)` is attained by no zero, so a strictly smaller strip holds. -/
def KKLStrictShrink : Prop :=
  ∀ t₀ μ Δ₀ : ℝ, 0 < t₀ → 0 < μ → 0 < Δ₀ → 2 * μ < Δ₀ ^ 2 →
    (∀ z : ℂ, H t₀ z = 0 → |z.im| ≤ Δ₀) → {z : ℂ | H t₀ z = 0 ∧ z.im ≠ 0}.Finite →
      ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < Real.sqrt (Δ₀ ^ 2 - 2 * μ) ∧ ∀ z : ℂ, H (t₀ + μ) z = 0 → |z.im| ≤ Δ

theorem H_ne_zero (t : ℝ) : H t ≠ 0 := by
  intro h
  exact (growthH t).ne_zero (by change H t 0 = 0; rw [h]; rfl)

/-- **de Bruijn on actual zeros, from `t = 0`.** Every zero of `H_t`, `0 < t ≤ ⅛`, has
`|Im z| ≤ √(¼ − 2t)`. -/
theorem zeros_in_strip_of_le_eighth {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ∀ z : ℂ, H t z = 0 → |z.im| ≤ Real.sqrt (1 / 4 - 2 * t) := by
  set lam : ℝ := Real.sqrt (2 * t) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlamsq : lam ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hlamle : lam ≤ 1 / 2 := by
    rw [hlam, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs := deBruijn_strip 0 lam hlam0 hlamle stripApprox_half_H_zero
  rw [hlamsq, zero_add, show 2 * t / 2 = t by ring,
    show (1 / 2 : ℝ) ^ 2 - 2 * t = 1 / 4 - 2 * t by ring] at hs
  intro z hz
  exact abs_im_le_of_stripApprox (growthH t).differentiable (H_ne_zero t) hs hz

/-- **`Λ < ⅛` from Ki–Kim–Lee's two theorems.** The assembly: de Bruijn gives the strip `√(3/16)` at
`t = 1/32`; Theorem 1.3 makes the non-real zeros finite there; Theorem 2.7 gives a strip
`Δ < √(1/8)` at `t = 1/16`; `LambdaWeld` turns it into the real-rooted time `1/16 + Δ²/2 < ⅛`. -/
theorem lambda_lt_eighth_of_kkl (h13 : KKLFiniteNonreal) (h27 : KKLStrictShrink) :
    Lambda < 1 / 8 := by
  have hstrip := zeros_in_strip_of_le_eighth (t := 1 / 32) (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ) - 2 * (1 / 32) = 3 / 16 by norm_num] at hstrip
  have hΔ₀ : 0 < Real.sqrt (3 / 16) := Real.sqrt_pos.mpr (by norm_num)
  have hΔ₀sq : Real.sqrt (3 / 16) ^ 2 = 3 / 16 := Real.sq_sqrt (by norm_num)
  obtain ⟨Δ, hΔ0, hΔlt, hz⟩ := h27 (1 / 32) (1 / 32) (Real.sqrt (3 / 16)) (by norm_num)
    (by norm_num) hΔ₀ (by rw [hΔ₀sq]; norm_num) hstrip (h13 (1 / 32) (by norm_num))
  rw [hΔ₀sq, show (3 / 16 : ℝ) - 2 * (1 / 32) = 1 / 8 by norm_num,
    show (1 / 32 : ℝ) + 1 / 32 = 1 / 16 by norm_num] at *
  have hmem := mem_realRootedTimes_of_zeros_in_strip hΔ0 hz
  have hΔsq : Δ ^ 2 < 1 / 8 := by
    have h8 : Real.sqrt (1 / 8) ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (1 / 8)]
  have hle := lambda_le_of_mem hmem (by positivity)
  linarith

end

end RHClose.KKLStrict
