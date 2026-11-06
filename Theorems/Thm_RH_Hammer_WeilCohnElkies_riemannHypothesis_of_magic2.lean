-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.riemannHypothesis_of_magic2
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_riemannHypothesis_of_magic2
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- If `Nonempty (WeilMagic2 x)` for every real `x > 2`, then `RiemannHypothesis`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-riemannhypothesis-of-magic2"]
theorem riemannHypothesis_of_magic2 (H : ∀ x : ℝ, 2 < x → Nonempty (WeilMagic2 x)) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_riemannHypothesis_of_magic2.solution

end

end RH.Hammer.WeilCohnElkies
