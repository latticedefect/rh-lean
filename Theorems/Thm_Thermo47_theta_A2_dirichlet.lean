-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.theta_A2_dirichlet
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_theta_A2_dirichlet
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Finset.Defs

namespace Thermo47

section
open Real

/-- For `1 ≤ n ≤ 13`, `(A2shell n).card = 6 * ∑ d ∈ divisors n, chi3 d`. -/
@[blueprint "thm:thermo47-theta-a2-dirichlet"]
theorem theta_A2_dirichlet :
    ∀ n ∈ Finset.Icc 1 13, ((A2shell n).card : ℤ) = 6 * ∑ d ∈ Nat.divisors n.toNat, chi3 d := by p2m_exact_reverting @P2MW.S_Thermo47_theta_A2_dirichlet.solution

end

end Thermo47
