-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.weightE_nonneg
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_weightE_nonneg
import Definitions.Def_U63_EisensteinChain
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The `ℚ(√−3)` prime weights are nonnegative: `Λ(n)(1 + χ₋₃(n)) ∈ {0, Λ(n), 2Λ(n)}`. -/
@[blueprint "thm:rh-eischain-weighte-nonneg"]
theorem weightE_nonneg (n : ℕ) : 0 ≤ Λ n * (1 + chi3 n) := by p2m_exact_reverting @P2MW.S_RH_EisChain_weightE_nonneg.solution

end

end RH.EisChain
