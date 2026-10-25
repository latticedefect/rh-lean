import RHClose.SSCarrierFixedPairLimit

/-!
# RH from the sign of the finite Brandt residual on the actual supersingular tower

On `towerSeq` (the FLT supersingular tower, `SupersingularTowerInput`), the finite residual
`finiteResidual = twisted cusp energy + lower-horizon Lévy packing − (1/8)·horizon covariance` tends, level by level,
to `cutoffResidual R f` (the ζ(5)-form residual, `Zeta5WeilTransfer.cutoffResidual_eq_zeta5_radial`), and that tends
to `W_x(Φ·f)` as `R → ∞`. So eventual nonnegativity of the finite residual at every cutoff gives the Pólya gap,
hence RH. This is the sign target, stated on the actual tower.
-/

namespace RHClose.SSCarrierSign

open Filter RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.SSCarrier RHClose.TwistedHorizonResidual

noncomputable section

/-- **RH from the sign of the finite residual on the actual tower.** -/
theorem rh_of_ss_residual_nonneg (gamma : ℕ → ℝ)
    (hsign : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, ∀ hf : IsWindow x f, ∀ᶠ R in atTop,
      ∀ᶠ k in atTop, 0 ≤ finiteResidual (towerSeq k) (metricSeq k) R f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (gamma k)) :
    RiemannHypothesis.RiemannHypothesis := by
  apply RHClose.PolyaWeightedIdentity.polyaGap_iff_rh.mp
  intro x hx f hf
  have hW : 0 ≤ weilForm x (fun w => Phi w * f w) := by
    apply ge_of_tendsto (cutoffResidual_tendsto_weil hx hf)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsign x hx f hf] with R hR hk
    exact ge_of_tendsto
      (finiteResidual_tendsto_cutoff_of_ssFixedPairs gamma ss_fixedPair_limit hR hx hf) hk
  exact (RHClose.PolyaWeightedIdentity.weilForm_polya_mul_nonneg_iff_gap hx hf).1 hW

end
end RHClose.SSCarrierSign

#print axioms RHClose.SSCarrierSign.rh_of_ss_residual_nonneg
