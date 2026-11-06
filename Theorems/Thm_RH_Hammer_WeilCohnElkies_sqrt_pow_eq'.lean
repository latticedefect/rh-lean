-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.sqrt_pow_eq'
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_sqrt_pow_eq'
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- For `x ≥ 0`, `√(x ^ k) = √x ^ k`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-sqrt-pow-eq"]
lemma sqrt_pow_eq' (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_sqrt_pow_eq'.solution

end

end RH.Hammer.WeilCohnElkies
