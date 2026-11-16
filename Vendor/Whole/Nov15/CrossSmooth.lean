-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/CrossSmooth.lean@ed6b75ee (whole file, sealed as it is; source sha256 3c1b9eb3ca062885697ef36c29eb8aa21ed29c8cf88b9daea00fe008d527728b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). The cross-correlation `X(y) = ∫ u(w) v(w + y) dw` of two compactly supported
-- functions is differentiable in `y`, with derivative the cross-correlation with `v′` (`hasDerivAt_crossCorr`), hence
-- continuous, with continuous derivative when `v` is `C²`. Needed to apply the Abel bridge to the far pairing
-- `RH.CrossPairing.weilSB_of_disjoint_kernel`. Compile against `.lake/intake_build` (it imports the intake module
-- `CrossPairing`). Intake only: not built, not in the DAG.
import Vendor.Whole.Nov13.CrossPairing
import Vendor.Nov15.AbelBridge
import Theorems.Thm_RH_OneSided_abs_errP_le
import Theorems.Thm_RH_OneSided_sum_Icc_zero_eq
import Theorems.Thm_RH_OneSided_sum_vonMangoldt_sub_integral
import Theorems.Thm_RH_OneSided_sum_vonMangoldt_sub_integral_of_hasDerivAt
import Definitions.Def_PoleReader
import Vendor.Nov15.PoleReader
import Theorems.Thm_RH_OneSided_errP_eq
import Theorems.Thm_RH_OneSided_measurable_floorCast
import Theorems.Thm_RH_OneSided_measurable_errP
import Theorems.Thm_RH_OneSided_frac_nonneg
import Theorems.Thm_RH_OneSided_frac_le_one
import Theorems.Thm_RH_OneSided_intervalIntegrable_of_bound
import Theorems.Thm_RH_OneSided_abs_dilAvgP_sub_le
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvgP
import Definitions.Def_DilationDoor
import Vendor.Nov15.DilationDoor
import Theorems.Thm_RH_OneSided_exists_bound_k
import Theorems.Thm_RH_OneSided_differentiable_dilMult
import Theorems.Thm_RH_OneSided_measurable_dilAvg
import Theorems.Thm_RH_OneSided_abs_dilAvg_le
import Theorems.Thm_RH_OneSided_dilReader_rel
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_dilAvg
import Definitions.Def_MertensOneSided
import Vendor.Nov15.MertensOneSided
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_of_bound
import Theorems.Thm_RH_OneSided_measurable_mertens
import Theorems.Thm_RH_OneSided_measurable_mertensReader
import Theorems.Thm_RH_OneSided_abs_mertensReader_le
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_mertensReader
import Theorems.Thm_RH_OneSided_integrableOn_tailFun_mertensReader
import Theorems.Thm_RH_OneSided_mertensReader_rel
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_mertens_exponent
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_mertens
import Vendor.Nov15.OneSidedGeneral
import Theorems.Thm_RH_OneSided_landau_core
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided_general
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided_inverse
import Vendor.Nov15.OneSidedDoor
import Theorems.Thm_RH_OneSided_cpow_mul_rpow
import Theorems.Thm_RH_OneSided_re_pow_exp
import Theorems.Thm_RH_OneSided_integrableOn_pow
import Theorems.Thm_RH_OneSided_integral_pow
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_real
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided
import Definitions.Def_NonnegativeMellinBoundary
import Vendor.Nov15.NonnegativeMellinBoundary
import Theorems.Thm_DesertTargetAudit_V305_re_tailExp
import Theorems.Thm_DesertTargetAudit_V305_ofReal_cpow_eq_exp'
import Theorems.Thm_DesertTargetAudit_V305_ofReal_cpow_hasDerivAt
import Theorems.Thm_DesertTargetAudit_V305_norm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_dist_ofReal_ofReal
import Theorems.Thm_DesertTargetAudit_V305_aesm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_aesm_logWeight
import Theorems.Thm_DesertTargetAudit_V305_aesm_logPow
import Theorems.Thm_DesertTargetAudit_V305_logPow_zero
import Theorems.Thm_DesertTargetAudit_V305_logPow_succ
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_tailFun_mono
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_logWeight
import Theorems.Thm_DesertTargetAudit_V305_hint_logPow
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_tailFun_of_real
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_moment
import Theorems.Thm_DesertTargetAudit_V305_hasDerivAt_tailFun
import Theorems.Thm_DesertTargetAudit_V305_hasDerivAt_tailMellin
import Theorems.Thm_DesertTargetAudit_V305_differentiableOn_tailMellin_of_integrable
import Theorems.Thm_DesertTargetAudit_V305_iteratedDeriv_tailMellin
import Theorems.Thm_DesertTargetAudit_V305_iteratedDeriv_eqOn_of_eqOn
import Theorems.Thm_DesertTargetAudit_V305_hasSum_exp_real
import Theorems.Thm_DesertTargetAudit_V305_hasSum_momentTerm
import Theorems.Thm_DesertTargetAudit_V305_integral_momentTerm
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_real_of_summable_moments
import Theorems.Thm_DesertTargetAudit_V305_tailMellin_logPow_real
import Theorems.Thm_DesertTargetAudit_V305_taylor_coeff_algebra
import Theorems.Thm_DesertTargetAudit_V305_taylor_step
import Theorems.Thm_DesertTargetAudit_V305_nonnegative_mellin_integrable_of_entire_relation
import Definitions.Def_DilationAverage
import Vendor.Nov15.DilationAverage
import Theorems.Thm_RH_OneSided_err0_eq_neg_one
import Theorems.Thm_RH_OneSided_tailFun_reader_zero
import Theorems.Thm_RH_OneSided_integrableOn_gfun
import Theorems.Thm_RH_OneSided_tailMellin_reader_zero
import Theorems.Thm_RH_OneSided_dilate_transform
import Vendor.Nov15.RieszDoor
import Theorems.Thm_RH_OneSided_tailMellin_reader
import Theorems.Thm_RH_OneSided_tailMellin_reader_succ
import Theorems.Thm_RH_OneSided_reader_rel
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_riesz
import Theorems.Thm_RH_OneSided_zeta_ne_zero_of_oneSided_exponent
import Theorems.Thm_RH_OneSided_errK_one_eq
import Vendor.Nov15.TailPrimitive
import Theorems.Thm_RH_OneSided_tail_primitive
import Definitions.Def_RieszReader
import Vendor.Nov15.RieszReader
import Theorems.Thm_RH_OneSided_errK_succ
import Theorems.Thm_RH_OneSided_abs_term_le
import Theorems.Thm_RH_OneSided_abs_err0_le
import Theorems.Thm_RH_OneSided_err0_cast
import Theorems.Thm_RH_OneSided_err0_eq_re
import Theorems.Thm_RH_OneSided_measurable_err0
import Theorems.Thm_RH_OneSided_locallyIntegrable_err0
import Theorems.Thm_RH_OneSided_intervalIntegrable_of_loc
import Theorems.Thm_RH_OneSided_locallyIntegrable_errK
import Theorems.Thm_RH_OneSided_measurable_errK
import Theorems.Thm_RH_OneSided_abs_errK_le
import Theorems.Thm_RH_OneSided_abs_reader_le
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_reader
import Theorems.Thm_RH_OneSided_tailFun_reader
import Theorems.Thm_RH_OneSided_integrableOn_tailFun_reader
import Theorems.Thm_RH_OneSided_differentiable_Dk
import Theorems.Thm_RH_OneSided_Dk_real_ne_zero
import Theorems.Thm_RH_OneSided_reader_rel_zero
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_of_rel
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_sharp

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing

/-- **The derivative of a cross-correlation.** For `u` continuous and `v` of class `C¹`, both compactly supported,
`X = crossCorr u v` has derivative `crossCorr u v′` at every point.
Proof path: the far pairing's kernel `t^(-1/2) X(log t)` is `C¹`, as the Abel bridge needs. -/
theorem hasDerivAt_crossCorr {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hvs : HasCompactSupport v) (y₀ : ℝ) :
    HasDerivAt (crossCorr u v) (crossCorr u (deriv v) y₀) y₀ := by
  have hvc : Continuous v := hv.continuous
  have hdc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hdc.bounded_above_of_compact_support hvs.deriv
  have hui : Integrable u := hu.integrable_of_hasCompactSupport hus
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (fun w => u w * v (w + y)) volume :=
    Eventually.of_forall fun y => (hu.mul (hvc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun w => u w * v (w + y₀)) volume :=
    (hu.mul (hvc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hus.mul_right
  have hF'_meas : AEStronglyMeasurable (fun w => u w * deriv v (w + y₀)) volume :=
    (hu.mul (hdc.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball y₀ 1, ‖u w * deriv v (w + y)‖ ≤ |u w| * M := by
    refine Eventually.of_forall fun w y _ => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have h_diff : ∀ᵐ w ∂volume, ∀ y ∈ Metric.ball y₀ 1,
      HasDerivAt (fun y => u w * v (w + y)) (u w * deriv v (w + y)) y := by
    refine Eventually.of_forall fun w y _ => ?_
    have h1 : HasDerivAt v (deriv v (w + y)) (w + y) :=
      ((hv.differentiable one_ne_zero).differentiableAt).hasDerivAt
    exact (h1.comp_const_add w y).const_mul (u w)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y w => u w * v (w + y)) (F' := fun y w => u w * deriv v (w + y))
    (Metric.ball_mem_nhds y₀ one_pos) hF_meas hF_int hF'_meas h_bound (hui.abs.mul_const M) h_diff
  exact key.2

/-- The cross-correlation is continuous. -/
theorem continuous_crossCorr {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hvs : HasCompactSupport v) : Continuous (crossCorr u v) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_crossCorr hu hus hv hvs y).continuousAt

/-- The derivative of the cross-correlation is continuous when `v′` is `C¹`. -/
theorem continuous_crossCorr_deriv {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    (hv1 : ContDiff ℝ 1 (deriv v)) (hvs : HasCompactSupport v) : Continuous (crossCorr u (deriv v)) :=
  continuous_crossCorr hu hus hv1 hvs.deriv

/-- For a smooth function, the derivative is `C¹`. -/
theorem contDiff_one_deriv_of_smooth {v : ℝ → ℝ} (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) :
    ContDiff ℝ 1 (deriv v) :=
  ((contDiff_infty_iff_deriv.mp hv).2).of_le (by exact_mod_cast le_top)

end RH.OneSided

#print axioms RH.OneSided.hasDerivAt_crossCorr
#print axioms RH.OneSided.continuous_crossCorr_deriv
#print axioms RH.OneSided.contDiff_one_deriv_of_smooth
