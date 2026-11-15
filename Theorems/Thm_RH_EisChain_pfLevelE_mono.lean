-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.pfLevelE_mono
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_pfLevelE_mono
import Definitions.Def_U63_EisensteinChain
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `PFLevelE x` gives `PFLevelE y` for `1 < y ≤ x`. Proof path: the door needs the integer levels only. -/
@[blueprint "thm:rh-eischain-pflevele-mono"]
theorem pfLevelE_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevelE x) : PFLevelE y := by p2m_exact_reverting @P2MW.S_RH_EisChain_pfLevelE_mono.solution

end

end RH.EisChain
