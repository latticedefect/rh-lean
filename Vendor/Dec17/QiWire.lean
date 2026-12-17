-- VENDORED from intake/raw/plans_2026-12-17/qi_wire/QiWire.lean@d8efcb22f (whole file; commit d8efcb22f, the Q(i) ladder at levels 5 and 6 in the DAG): the module laid out at Gate A as Plans.Dec17.QiWire, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit68. Do not edit; regenerate.
import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK_ge_four
import Theorems.Thm_RH_QiLevelFive_pfLevelK_five_iff
import Vendor.Whole.Nov11.QiLevelFour.Cover
import Vendor.Whole.Nov12.QiLevelFive.Cover5
import Vendor.Whole.Nov16.QiCriterion

-- rh-lean's own. The `ℚ(i)` ladder in the DAG: level 5 from the certificate in the tree, read through the DAG's level-5
-- statement, and the level-6 door through the DAG's door at level 4.
set_option autoImplicit false
noncomputable section

namespace RH.QiWire

open RH.Thesis RH.Plans.DedekindGaussian

/-- Photon-free positivity of the `ℚ(i)` form at level 5, `PFLevelK 5`. Proof path: level 5 of the `ℚ(i)` ladder, the
level that `riemannHypothesis_of_pfLevelK_ge_six` discharges besides level 4. -/
theorem pfLevelK_five_vendored : PFLevelK 5 := RH.QiCheck5.pfLevelK_five

/-- Every window `g` of level 5 with zero pole moment has `0 ≤ QK5 g`. Proof path: the spectral side of
`RH.QiLevelFive.pfLevelK_five_iff`, read at the level-5 certificate. -/
theorem qk5_nonneg_vendored : ∀ g : ℝ → ℝ, IsWindow 5 g → poleMoment g = 0 → 0 ≤ RH.QiLevelFive.QK5 g :=
  RH.QiLevelFive.pfLevelK_five_iff.mp pfLevelK_five_vendored

/-- `PFLevelK n` at every integer `n ≥ 6` gives Mathlib's `RiemannHypothesis`. Proof path: the door
`RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four` with `WeilCriterionK` (`RH.QiCriterion.weilCriterionK`), level 4
(`RH.QiCheck.pfLevelK_four`) and level 5 (`pfLevelK_five`) discharged; the open input of the `ℚ(i)` route is its
ladder from level 6. -/
theorem riemannHypothesis_of_pfLevelK_ge_six_vendored (hPF : ∀ n : ℕ, 6 ≤ n → PFLevelK n) : _root_.RiemannHypothesis :=
  RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four RH.QiCriterion.weilCriterionK fun n hn => by
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n
      · exact_mod_cast RH.QiCheck.pfLevelK_four
      · exact_mod_cast pfLevelK_five_vendored
    · exact hPF n h

end RH.QiWire
