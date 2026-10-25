import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional

/-!
# OpenAI's 7/8 as a zero strip, for the thesis's de Bruijn–Newman ladder (2026-10-20)

OpenAI's `zeta_nonzero` (ζ(s) ≠ 0 for `7/8 < Re s`) together with the functional equation puts every
nontrivial zero in `|Re ρ − ½| ≤ 3/8`, unconditionally. That is exactly the input of the thesis's
`RHClose.LambdaWeld.lambda_le_of_zeros_near_line` (Lean 4.28 tree), which gives `Λ ≤ Δ²/2` in the
thesis normalization (Ki–Kim–Lee's `Ξ_λ`; Rodgers–Tao's constant is `4Λ`). The two trees use
different Lean and Mathlib versions, so the strip is proved here and consumed there.

The ladder `θ ↦ (θ − ½)²/2`: OpenAI's `7/8 ↦ 9/128`; the ceilings of `Ceiling.lean`,
`5/6 ↦ 1/18`, `3/4 ↦ 1/32`; and `½ ↦ 0`, which is RH (`LambdaWeld.rh_iff_lambda_nonpos`).
-/

namespace OAI.Bridge.DeBruijnLadder

/-- Nontrivial zero, as in the thesis's `RiemannHypothesis.IsNontrivialZero`. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- The functional equation sends nontrivial zeros to nontrivial zeros. -/
theorem zeta_one_sub_eq_zero {ρ : ℂ} (h : IsNontrivialZero ρ) : riemannZeta (1 - ρ) = 0 := by
  have hn : ∀ n : ℕ, ρ ≠ -n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp at hre
    linarith [h.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : ρ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith [h.2.2]
  rw [riemannZeta_one_sub hn h1, h.1, mul_zero]

/-- A zero-free half-plane `Re s > θ` puts every nontrivial zero within `θ − ½` of the line. -/
theorem near_line_of_zero_free {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    {ρ : ℂ} (h : IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by
  have h1 : ρ.re ≤ θ := by
    by_contra hc
    exact hzf ρ (lt_of_not_ge hc) h.1
  have h2 : (1 - ρ).re ≤ θ := by
    by_contra hc
    exact hzf (1 - ρ) (lt_of_not_ge hc) (zeta_one_sub_eq_zero h)
  simp only [Complex.sub_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **OpenAI's theorem as a zero strip.** Every nontrivial zero satisfies `|Re ρ − ½| ≤ 3/8`. -/
theorem zeros_near_line {ρ : ℂ} (h : IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ 3 / 8 := by
  have := near_line_of_zero_free
    (fun s hs => SevenEighths.ProbeFinalAssemblyUnconditional.zeta_nonzero s hs) h
  norm_num at this ⊢
  linarith

/-- The de Bruijn–Newman ladder values `(θ − ½)²/2`. -/
theorem ladder :
    ((7 / 8 - 1 / 2) ^ 2 / 2 : ℝ) = 9 / 128 ∧ ((5 / 6 - 1 / 2) ^ 2 / 2 : ℝ) = 1 / 18 ∧
      ((3 / 4 - 1 / 2) ^ 2 / 2 : ℝ) = 1 / 32 ∧ ((1 / 2 - 1 / 2) ^ 2 / 2 : ℝ) = 0 := by
  norm_num

end OAI.Bridge.DeBruijnLadder

#print axioms OAI.Bridge.DeBruijnLadder.zeta_one_sub_eq_zero
#print axioms OAI.Bridge.DeBruijnLadder.zeros_near_line
