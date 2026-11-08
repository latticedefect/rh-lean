import ProjectedMellin
import ProjectedMultiplierIntegral
import ProjectedHolomorphicRH

/-!
V298 development composition. The literal projected two-width estimate is the
only arithmetic hypothesis. Its universal bound is not asserted here.
Full unit acceptance requires the integrated build, axiom audit and review.
-/

noncomputable section
open Complex

namespace DesertTargetAudit.V298

/-- The actual projected two-width bound implies mathlib's RH statement. -/
theorem riemannHypothesis_of_projectedTwoWidthBound
    (h : ProjectedTwoWidthBound) : RiemannHypothesis := by
  let widths := {w : ℝ // w = 2 ∨ w = 4}
  apply riemannHypothesis_of_multiplier_continuations
    (M := fun w : widths => fun s => Continuum.M w.1 (s - 1))
    (G := fun w : widths => Mellin.productContinuation w.1)
  · intro w
    exact ((Continuum.differentiable_M w.property).comp
      (differentiable_id.sub_const (1 : ℂ))).differentiableOn
  · intro w
    exact Mellin.differentiableOn_productContinuation h w.property
  · intro w s hs
    simpa only [Mellin.integralMultiplier, Continuum.M] using
      Mellin.productContinuation_eq_LSeries h w.property hs
  · intro s hs hne
    have hre : (-1 : ℝ) / 2 < (s - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    by_cases htwo : Continuum.M 2 (s - 1) = 0
    · refine ⟨⟨4, Or.inr rfl⟩, ?_⟩
      intro hfour
      have hz := Continuum.common_zero hre htwo hfour
      exact hne (sub_eq_zero.mp hz)
    · exact ⟨⟨2, Or.inl rfl⟩, htwo⟩

end DesertTargetAudit.V298
