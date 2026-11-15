-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.primeCombChi3_eq_of_le
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_primeCombChi3_eq_of_le
import Definitions.Def_U63_EisensteinChain
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.EisChain

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- For a window at level `y ≤ x`, the twisted comb at `x` is the one at `y`. Proof path: the `ℚ(√−3)` form of a window does
not depend on the level above its support. -/
@[blueprint "thm:rh-eischain-primecombchi3-eq-of-le"]
theorem primeCombChi3_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeCombChi3 x g = primeCombChi3 y g := by p2m_exact_reverting @P2MW.S_RH_EisChain_primeCombChi3_eq_of_le.solution

end

end RH.EisChain
