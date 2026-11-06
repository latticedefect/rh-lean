-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Theta.lean@029fda21 (whole file; commit 029fda21, finite theta-shell checks) :: Thermo47.E4_sq_eq_E8_upto
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Theta.lean; laid out at the pin as module Plans.Oct31.ThermoTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_E4_sq_eq_E8_upto
import Definitions.Def_RH_Lattice_ThermoTheta
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace Thermo47

section

/-- For n from 1 to 14, $\sigma_7(n)=\sigma_3(n)+120\sum_{m=1}^{n-1}\sigma_3(m)\sigma_3(n-m)$, the coefficientwise form of $E_4^2=E_8$. -/
@[blueprint "thm:thermo47-e4-sq-eq-e8-upto"]
theorem E4_sq_eq_E8_upto :
    ∀ n ∈ Finset.Icc 1 14, sig 7 n = sig 3 n + 120 * ∑ m ∈ Finset.Ioo 0 n, sig 3 m * sig 3 (n - m) := by p2m_exact_reverting @P2MW.S_Thermo47_E4_sq_eq_E8_upto.solution

end

end Thermo47
