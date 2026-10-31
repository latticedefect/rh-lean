-- GENERATED statement from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean; laid out at the pin as module Plans.Oct31.Transfer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.Transfer

open RH.Thesis

/-- **The leaf from base + transfer.** -/
@[blueprint "thm:thesis-transfer-zeta-ne-zero-of-base-and-transfer"]
theorem zeta_ne_zero_of_base_and_transfer
    (hbase : ∀ x : ℝ, 1 < x → x ≤ 2 → PFLevel x)
    (hstep : ∀ x : ℝ, 2 ≤ x → PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → PFLevel y) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer.solution

end RH.Thesis.Transfer
