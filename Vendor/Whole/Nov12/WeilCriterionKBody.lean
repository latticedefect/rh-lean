-- VENDORED from intake/raw/plans_2026-11-12/weil_criterion_k/WeilCriterionKBody.lean@3f53d89b (whole file, sealed as it is; source sha256 dbc4a301e0d6f167d65d598617303309b60e8d62d7a26727f9572493794bd669): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Imports the intake `QiChain` (.lake/intake_build/) and this folder's `ChiZeroFamily`
-- (.lake/intake_build_wck/, built by `build.sh`); it does not import the thesis modules of `WeilCriterionK.lean`, whose
-- `RiemannHypothesis.WeilForm` clashes with the vendored module of the same name that `QiChain` carries.
import Definitions.Def_U63_QiChain
import Vendor.Nov11.QiChain
import Theorems.Thm_RH_QiChain_primeCombChi_eq_of_le
import Theorems.Thm_RH_QiChain_weilFormK_eq_of_le
import Theorems.Thm_RH_QiChain_pfLevelK_mono
import Theorems.Thm_RH_QiChain_primeComb_three
import Theorems.Thm_RH_QiChain_integrable_sq_window
import Theorems.Thm_RH_QiChain_abs_autocorr_le
import Theorems.Thm_RH_QiChain_weilFormK_three_ge
import Theorems.Thm_RH_QiChain_pfLevelK_three
import Theorems.Thm_RH_QiChain_gapK_three
import Theorems.Thm_RH_QiChain_pfLevelK_of_gapK
import Theorems.Thm_RH_QiChain_pfLevelK_succ_of_K3
import Theorems.Thm_RH_QiChain_thesisRH_of_pfLevelK
import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK
import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK_ge_four
import Definitions.Def_U63_DedekindGaussian
import Vendor.Nov08.DedekindGaussian
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_cases
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_two
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weightK_nonneg
import Theorems.Thm_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi
import Theorems.Thm_RH_Plans_DedekindGaussian_primeCombChi_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weilFormK_three
import Theorems.Thm_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub
import Theorems.Thm_RH_Plans_DedekindGaussian_re_cot_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero
import Theorems.Thm_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero
import Vendor.Nov12.ChiZeroFamily
import Theorems.Thm_RH_WCK_chiC_ne_one
import Theorems.Thm_RH_WCK_dirichletCharacter_two_eq_one
import Theorems.Thm_RH_WCK_chiC_isPrimitive
import Theorems.Thm_RH_WCK_completedLFunction_ne_zero_of_one_le_re
import Theorems.Thm_RH_WCK_lZero_re_lt_one
import Theorems.Thm_RH_WCK_lZero_re_pos

/-!
# `WeilCriterionK` is the statement proved in `WeilCriterionK.lean`

`weilCriterionK_iff` unfolds `RH.QiChain.WeilCriterionK` to the proposition that `RH.WCK.weilCriterionK_of_chiZeroFamily`
and `RH.WCK.weilCriterionK_of_explicitFormulaChi` conclude, by `Iff.rfl`.
-/

set_option autoImplicit false

namespace RH.WCK

open RH.Thesis RH.Plans.DedekindGaussian

/-- `WeilCriterionK` is, by definition, the proposition: every off-line zero `ρ` of `ξ` gives a window `G` at a level
`x > 1` with `poleMoment G = 0` and `weilFormK x G < 0`. Proof path: the conclusion of `weilCriterionK_of_explicitFormulaChi`
is the hypothesis `WeilCriterionK` of the `ℚ(i)` doors. -/
theorem weilCriterionK_iff :
    RH.QiChain.WeilCriterionK ↔
      ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
        ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, RH.Thesis.IsWindow x G ∧ RH.Thesis.poleMoment G = 0 ∧
          weilFormK x G < 0 :=
  Iff.rfl

end RH.WCK

#print axioms RH.WCK.weilCriterionK_iff
