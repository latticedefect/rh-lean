-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.Ex_zero_tendsto_atBot
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_Ex_zero_tendsto_atBot
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- The Euler-completed kernel at 0 diverges to −∞ with the level: `Filter.Tendsto (fun N : ℕ => Ex N 0) Filter.atTop Filter.atBot`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-ex-zero-tendsto-atbot"]
theorem Ex_zero_tendsto_atBot : Filter.Tendsto (fun N : ℕ => Ex N 0) Filter.atTop Filter.atBot := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_Ex_zero_tendsto_atBot.solution

end

end RH.Hammer.WeilCohnElkies
