-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- If `g` is a level-`x` window and `log x < t`, then `autocorr g t = 0`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-autocorr-eq-zero-of-far"]
lemma autocorr_eq_zero_of_far {x t : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ht : Real.log x < t) :
    autocorr g t = 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far.solution

end

end RH.Hammer.WeilCohnElkies
