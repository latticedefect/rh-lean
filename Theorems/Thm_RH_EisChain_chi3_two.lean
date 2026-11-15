-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.chi3_two
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_chi3_two
import Definitions.Def_U63_EisensteinChain
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- `χ₋₃(2) = −1`: the prime 2 is inert in `ℚ(√−3)`, so its weight `Λ(2)(1 + χ₋₃(2))` is `0`. -/
@[blueprint "thm:rh-eischain-chi3-two"]
theorem chi3_two : chi3 2 = -1 := by p2m_exact_reverting @P2MW.S_RH_EisChain_chi3_two.solution

end

end RH.EisChain
