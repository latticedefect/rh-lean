-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedWire.lean@187f27f76 (whole file, sealed as it is; source sha256 8a27d516f361ac5ff08329ef376b849b3f521504945b22c6011da176a1cc3225): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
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
import Definitions.Def_FoldStep
import Vendor.Nov08.FoldStep
import Theorems.Thm_RH_FoldStepChase_foldStep_iff_forall_at
import Theorems.Thm_RH_FoldStepChase_zeta_mirror_ne
import Theorems.Thm_RH_FoldStepChase_rungs_definite_iff_zeroFree
import Theorems.Thm_RH_FoldStepChase_above_iff_zeroFree
import Theorems.Thm_RH_FoldStepChase_foldStepAt_iff_abscissa
import Theorems.Thm_RH_FoldStepChase_foldStep_iff_abscissa
import Theorems.Thm_RH_FoldStepChase_rh_iff_abscissa
import Theorems.Thm_RH_FoldStepChase_foldStepAt_four_iff_quasiRH
import Theorems.Thm_RH_FoldStepChase_rungs_definite_of_sevenEighths
import Theorems.Thm_RH_FoldStepChase_foldStepAt_four_of_sevenEighths
import Theorems.Thm_RH_FoldStepChase_rungDefinite_iff_forall_upTo
import Theorems.Thm_RH_FoldStepChase_zeroBox_finite
import Theorems.Thm_RH_FoldStepChase_badUpTo_finite
import Theorems.Thm_RH_FoldStepChase_rungDefiniteUpTo_of_not_mem
import Theorems.Thm_RH_FoldStepChase_badRungsUpTo_finite
import Theorems.Thm_RH_FoldStepChase_isolated_upTo
import Theorems.Thm_RH_FoldStepChase_foldStep_upTo_iff
import Theorems.Thm_RH_FoldStepChase_foldStepAt_four_upTo
import Theorems.Thm_RH_FoldStepChase_foldStepAt_four_iff_uniform
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_sevenEighths
import Theorems.Thm_RH_Connections_Wire_widen_core_iff_rungDefinite_all
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite

/-!
# What the one-sided door feeds on the fold route

A one-sided bound, for one sign, on Riesz's error `errK k` at one exponent `e` makes `ζ` zero-free on `Re s > ½ + e`
(`zeroFreeAbove_of_oneSided`), which gives the fold route's first step (`foldStepAt_four_of_oneSided`), the rungs
`2 + 4e < D ≤ 4` (`rungs_definite_of_oneSided`) and, at `e = 3/8`, de Bruijn's real-rootedness of `H_t` for `t ≥ 9/128`
(`realRooted_of_oneSided`). At every exponent `e > 0` it makes every rung `2 < D ≤ 4` definite, so it gives the widening
step at every level (`widen_core_of_oneSided`) and the Riemann hypothesis through the rungs
(`riemannHypothesis_of_oneSided_rungs`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open RH.FoldStepChase RH.FoldOrbits

/-- A one-sided bound at exponent `e` makes `ζ` zero-free on `Re s > ½ + e` (the fold route's `ZeroFreeAbove`).
Proof path: the one-sided door as a feeder of the fold route. -/
theorem zeroFreeAbove_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ZeroFreeAbove (1 / 2 + e) :=
  fun s hs => zeta_ne_zero_of_oneSided_exponent k σ hσ e he hbound s hs

/-- **The first fold step from a one-sided bound.** Any exponent `e < ½`, one sign: `FoldStepAt 4` (the quasi-Riemann
hypothesis). Proof path: the fold route's first step down from the photon rung, fed by a reader bound. -/
theorem foldStepAt_four_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e) (he2 : e < 1 / 2)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    FoldStepAt 4 :=
  foldStepAt_four_iff_quasiRH.2 ⟨1 / 2 + e, by linarith, zeroFreeAbove_of_oneSided k σ hσ e he hbound⟩

/-- **The rungs a one-sided bound makes definite**: every rung `D` with `2 + 4e < D ≤ 4`.
Proof path: the exponent of the one-sided bound is the rung: `D = 2 + 4e`. -/
theorem rungs_definite_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ∀ D : ℝ, 2 + 4 * e < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D := fun D hD h4 =>
  (rungs_definite_iff_zeroFree (θ := 1 / 2 + e) (by linarith)).2
    (zeroFreeAbove_of_oneSided k σ hσ e he hbound) D (by linarith) h4

/-- **De Bruijn: real-rootedness from a one-sided bound.** If for one sign `σ · errK k x ≤ C · x^(k + ½ + 3/8)` for all
large `x`, then `H_t` is real-rooted for every `t ≥ 9/128` (`realRooted_of_sevenEighths`).
Proof path: the hypothesis "no zero right of 7/8" of the de Bruijn statements, supplied by the one-sided door. -/
theorem realRooted_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + 3 / 8)) :
    ∀ t : ℝ, 9 / 128 ≤ t → RH.Thesis.Polya.RealRooted t :=
  RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.realRooted_of_sevenEighths
    (fun s hs => zeta_ne_zero_of_oneSided_exponent k σ hσ (3 / 8) (by norm_num) hbound s (by linarith))

/-- **The one-sided rungs.** If for one sign `σ` and every exponent `e > 0`, `σ · errK k x ≤ C · x^(k + ½ + e)` for all
large `x`, then every rung `2 < D ≤ 4` is definite.
Proof path: rung `D` is made definite by the bound at the exponent `e = (D − 2)/8`. -/
theorem rungs_all_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D := fun D hD h4 =>
  rungs_definite_of_oneSided k σ hσ ((D - 2) / 8) (by linarith) (hbound _ (by linarith)) D (by linarith) h4

/-- **The widening step from one-sided bounds.** Under the hypothesis of `rungs_all_of_oneSided`, at every integer
`n ≥ 2`, photon-free positivity at level `n` gives `0 ≤ weilForm n g` on every window `g` of level `n + 1` with pole
moment zero.
Proof path: the widening step at every level is the live path's open statement, and by `widen_core_iff_rungDefinite_all`
it is every rung `2 < D ≤ 4`; the one-sided bounds give the rungs. -/
theorem widen_core_of_oneSided (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
        0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.Connections.Wire.widen_core_iff_rungDefinite_all.2 (rungs_all_of_oneSided k σ hσ hbound)

/-- **The one-sided door through the rungs.** Under the hypothesis of `rungs_all_of_oneSided`, Mathlib's
`RiemannHypothesis` holds.
Proof path: the fold route's door `rh_of_rungDefinite`, every rung `2 < D ≤ 4` definite, fed by the one-sided bounds. -/
theorem riemannHypothesis_of_oneSided_rungs (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + e)) :
    RiemannHypothesis :=
  rh_of_rungDefinite (rungs_all_of_oneSided k σ hσ hbound)

end RH.OneSided

#print axioms RH.OneSided.zeroFreeAbove_of_oneSided
#print axioms RH.OneSided.foldStepAt_four_of_oneSided
#print axioms RH.OneSided.rungs_definite_of_oneSided
#print axioms RH.OneSided.realRooted_of_oneSided
#print axioms RH.OneSided.rungs_all_of_oneSided
#print axioms RH.OneSided.widen_core_of_oneSided
#print axioms RH.OneSided.riemannHypothesis_of_oneSided_rungs
