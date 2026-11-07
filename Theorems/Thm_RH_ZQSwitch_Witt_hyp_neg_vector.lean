-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean@9413496b (whole file; commit 9413496b, the hyperbolic Witt plane and its negative planes) :: RH.ZQSwitch.Witt.hyp_neg_vector
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean; laid out at the pin as module Plans.Nov07.HyperbolicKappa = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Witt_hyp_neg_vector
import Definitions.Def_RH_ZQSwitch_HyperbolicKappa
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.ZQSwitch.Witt

section
open Complex
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

omit [Module ℂ W] in
/-- When `fW 0 0 = 0`, the hyperbolic plane carries a negative vector: `((1, -1), 0)` has negative real value for the hyperbolic plane added to `fW`. A negative square lies in the switch plane. -/
@[blueprint "thm:rh-zqswitch-witt-hyp-neg-vector"]
theorem hyp_neg_vector (fW : W → W → ℂ) (hW0 : fW 0 0 = 0) :
    (plusHyp fW ((1, -1), 0) ((1, -1), 0)).re < 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Witt_hyp_neg_vector.solution

end

end RH.ZQSwitch.Witt
