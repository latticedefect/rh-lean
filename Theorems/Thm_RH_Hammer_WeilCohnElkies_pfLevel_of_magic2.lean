-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.pfLevel_of_magic2
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_pfLevel_of_magic2
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- For `1 < x` and `C : WeilMagic2 x`, `RH.Thesis.Transfer.PFLevel x` holds, where `WeilMagic2 x` is a pair of far cosine sums with `(τ² + 1/4)² (Kx x τ + ∑ d j cos(τ s j)) ≥ 0`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-pflevel-of-magic2"]
theorem pfLevel_of_magic2 {x : ℝ} (hx : 1 < x) (C : WeilMagic2 x) : RH.Thesis.Transfer.PFLevel x := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_pfLevel_of_magic2.solution

end

end RH.Hammer.WeilCohnElkies
