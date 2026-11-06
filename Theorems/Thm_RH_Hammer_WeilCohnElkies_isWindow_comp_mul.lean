-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.isWindow_comp_mul
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_isWindow_comp_mul
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- If `g` is a level-`y` window, `lam > 0` and `log y ≤ lam * log x`, then `w ↦ g (lam * w)` is a level-`x` window. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-iswindow-comp-mul"]
lemma isWindow_comp_mul {x y lam : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (hl : 0 < lam)
    (hxy : Real.log y ≤ lam * Real.log x) : IsWindow x (fun w => g (lam * w)) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_isWindow_comp_mul.solution

end

end RH.Hammer.WeilCohnElkies
