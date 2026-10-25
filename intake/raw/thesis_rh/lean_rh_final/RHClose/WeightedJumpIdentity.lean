import RiemannHypothesis.PairGramExpansion

/-!
# WeightedJumpIdentity — the one-shift ground-state algebra

For real numbers `a,b,x,y`,

```text
(a*x-b*y)^2 - (a-b)*(a*x^2-b*y^2) = a*b*(x-y)^2.
```

This file integrates that identity at one translation.  If `phi` is a compact smooth
window and `f` is continuous, the symmetrized cross-correlation already contains the two
translated cross terms, giving

```text
2 * (crossCorr phi (phi*f^2) u - autocorr (phi*f) u)
  = integral_w phi(w) phi(w+u) (f(w)-f(w+u))^2.
```

The identities do not assume a ground-state equation, a limiting explicit formula, or any
positivity of `phi`.

Search before implementation: the vendored `SpherePacking/`, Mathlib at
`.lake/packages/mathlib/Mathlib`, and the sibling corpora `ClassicalRH/`,
`PrimeNumberTheoremAnd/`, `RiemannHypothesis/`, and `RHClose/` were searched for
`ground-state transform`, `Doob transform`, `Dirichlet form`, `weighted difference`,
`jump kernel`, `reversible measure`, and `detailed balance`.  No existing theorem has this
weighted one-shift identity.  The implementation stands on
`RiemannHypothesis/PairGramExpansion.lean` for the symmetrized `crossCorr`, compact support,
and shifted-product integrability.
-/

namespace RHClose.WeightedJumpIdentity

open MeasureTheory
open RiemannHypothesis
open RiemannHypothesis.PairGramExpansion

/-- The weighted square difference at the translation `u`. -/
noncomputable def weightedJump (phi f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w : ℝ, phi w * phi (w + u) * (f w - f (w + u)) ^ 2

/-- The scalar polynomial identity behind the weighted ground-state transform. -/
theorem weighted_jump_identity (a b x y : ℝ) :
    (a * x - b * y) ^ 2 - (a - b) * (a * x ^ 2 - b * y ^ 2)
      = a * b * (x - y) ^ 2 := by
  ring

/-- Multiplication by a smooth even function preserves the window support supplied by the
left factor.  The right factor need not itself have compact support. -/
theorem isWindow_mul_right {X : ℝ} {phi f : ℝ → ℝ} (hphi : IsWindow X phi)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfeven : ∀ w, f (-w) = f w) :
    IsWindow X (fun w => phi w * f w) where
  smooth := hphi.smooth.mul hf
  even := by
    intro w
    rw [hphi.even, hfeven]
  support := by
    intro w hw
    rw [hphi.support w hw, zero_mul]

/-- The one-shift weighted identity in the exact `crossCorr` convention used by
`LevyBilinear`.  Compact support of `phi` and continuity of `f` discharge every integral;
neither evenness nor positivity of `f` is used. -/
theorem two_mul_crossCorr_sub_autocorr_eq_weightedJump {X : ℝ} {phi f : ℝ → ℝ}
    (hphi : IsWindow X phi) (hf : Continuous f) (u : ℝ) :
    2 * (crossCorr phi (fun w => phi w * f w ^ 2) u
        - autocorr (fun w => phi w * f w) u) = weightedJump phi f u := by
  have hphic : Continuous phi := hphi.smooth.continuous
  have hphicomp : HasCompactSupport phi := isWindow_hasCompactSupport hphi
  have hgcont : Continuous (fun w => phi w * f w) := hphic.mul hf
  have ghcomp : HasCompactSupport (fun w => phi w * f w) := hphicomp.mul_right
  have hhcont : Continuous (fun w => phi w * f w ^ 2) := hphic.mul (hf.pow 2)
  have hhcomp : HasCompactSupport (fun w => phi w * f w ^ 2) := hphicomp.mul_right
  have i12 : Integrable (fun w => phi w * (phi (w + u) * f (w + u) ^ 2)) := by
    have hc : Continuous (fun w => phi w * (phi (w + u) * f (w + u) ^ 2)) := by
      fun_prop
    exact hc.integrable_of_hasCompactSupport hphicomp.mul_right
  have i21 : Integrable (fun w => (phi w * f w ^ 2) * phi (w + u)) := by
    have hc : Continuous (fun w => (phi w * f w ^ 2) * phi (w + u)) := by
      fun_prop
    exact hc.integrable_of_hasCompactSupport hhcomp.mul_right
  have icross : Integrable
      (fun w => (phi w * (phi (w + u) * f (w + u) ^ 2)
        + (phi w * f w ^ 2) * phi (w + u)) / 2) :=
    (i12.add i21).div_const 2
  have iauto : Integrable
      (fun w => (phi w * f w) * (phi (w + u) * f (w + u))) := by
    have hc : Continuous (fun w => (phi w * f w) * (phi (w + u) * f (w + u))) := by
      fun_prop
    exact hc.integrable_of_hasCompactSupport ghcomp.mul_right
  unfold crossCorr autocorr weightedJump
  rw [mul_sub, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (icross.const_mul 2) (iauto.const_mul 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  ring

/-- The same one-shift identity in mass/autocorrelation form.  This is the form that
subtracts a bilinear Lévy or prime term from the corresponding quadratic term. -/
theorem sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump
    {X : ℝ} {phi f : ℝ → ℝ} (hphi : IsWindow X phi) (hf : Continuous f) (u : ℝ) :
    ((∫ w, (phi w * f w) ^ 2) - autocorr (fun w => phi w * f w) u)
      - ((∫ w, phi w * (phi w * f w ^ 2))
          - crossCorr phi (fun w => phi w * f w ^ 2) u)
      = (1 / 2) * weightedJump phi f u := by
  have hmass : (∫ w, (phi w * f w) ^ 2) = ∫ w, phi w * (phi w * f w ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    ring
  rw [hmass]
  have h := two_mul_crossCorr_sub_autocorr_eq_weightedJump hphi hf u
  linarith

#print axioms RHClose.WeightedJumpIdentity.weightedJump
#print axioms RHClose.WeightedJumpIdentity.weighted_jump_identity
#print axioms RHClose.WeightedJumpIdentity.isWindow_mul_right
#print axioms RHClose.WeightedJumpIdentity.two_mul_crossCorr_sub_autocorr_eq_weightedJump
#print axioms RHClose.WeightedJumpIdentity.sqSubAutocorr_sub_pairSubCrossCorr_eq_half_weightedJump

end RHClose.WeightedJumpIdentity
