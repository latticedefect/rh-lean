-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.gapE_le_two
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_gapE_le_two
import Definitions.Def_U63_EisensteinChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- **The gap at every level `≤ 2`**: `λ = log 3`. Proof path: the margin the `ℚ(√−3)` ladder starts from, with the 
`RH.Stitch.B2.photonFree_le_two`. -/
@[blueprint "thm:rh-eischain-gape-le-two"]
theorem gapE_le_two {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) : GapE x (Real.log 3) := by p2m_exact_reverting @P2MW.S_RH_EisChain_gapE_le_two.solution

end

end RH.EisChain
