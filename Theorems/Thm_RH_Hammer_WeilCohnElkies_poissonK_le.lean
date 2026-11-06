-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.poissonK_le
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_poissonK_le
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- For `0 ≤ r < 1`, `poissonK r θ ≤ (1 + r) / (1 - r)`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-poissonk-le"]
theorem poissonK_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : poissonK r θ ≤ (1 + r) / (1 - r) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_poissonK_le.solution

end

end RH.Hammer.WeilCohnElkies
