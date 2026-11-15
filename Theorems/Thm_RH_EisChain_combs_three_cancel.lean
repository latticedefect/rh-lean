-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.combs_three_cancel
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_combs_three_cancel
import Definitions.Def_U63_EisensteinChain
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- On a level-3 window the two combs cancel: the only prime power read is 2, inert (`χ₋₃(2) = −1`), and `A_g(log 3) = 0` at
the edge. So `ζ_{ℚ(√−3)}`'s level-3 form is archimedean: it is the level at which the route's first certificate is needed. -/
@[blueprint "thm:rh-eischain-combs-three-cancel"]
theorem combs_three_cancel {g : ℝ → ℝ} (hg : IsWindow 3 g) : primeComb 3 g + primeCombChi3 3 g = 0 := by p2m_exact_reverting @P2MW.S_RH_EisChain_combs_three_cancel.solution

end

end RH.EisChain
