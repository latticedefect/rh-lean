-- MOVED from intake/raw/plans_2026-11-16/qi_criterion/QiLevelSix.lean@b7e95cc6c (whole file, raw).
-- rh-lean's own (2026-11-16). The `ℚ(i)` door with `WeilCriterionK` discharged, from level 6: levels 3, 4 and 5 are the
-- kernel-checked certificates of `plans_2026-11-11/qi_chain/`, `qi_level_four/` and `plans_2026-11-12/qi_level_five/`.
-- Compile with `test.sh`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov16.QiCriterion
import Vendor.Whole.Nov12.QiLevelFive.Cover5

set_option autoImplicit false
noncomputable section

namespace RH.QiCriterion

open RH.Plans.DedekindGaussian

/-- **The `ℚ(i)` door from level 6, with no classical input.** `PFLevelK n` at every integer `n ≥ 6` gives Mathlib's RH.
Proof path: `RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six` with `weilCriterionK`; the route's only open input is its
level ladder above 5. -/
theorem riemannHypothesis_of_pfLevelK_ge_six (hPF : ∀ n : ℕ, 6 ≤ n → PFLevelK n) : _root_.RiemannHypothesis :=
  RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six weilCriterionK hPF

end RH.QiCriterion

#print axioms RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_six
