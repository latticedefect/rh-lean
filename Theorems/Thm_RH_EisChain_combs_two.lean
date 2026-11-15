-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.combs_two
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_combs_two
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

/-- On a level-2 window both combs vanish: `Λ(1) = 0` and `A_g(log 2) = 0` at the support edge. -/
@[blueprint "thm:rh-eischain-combs-two"]
theorem combs_two {g : ℝ → ℝ} (hg : IsWindow 2 g) : primeComb 2 g = 0 ∧ primeCombChi3 2 g = 0 := by p2m_exact_reverting @P2MW.S_RH_EisChain_combs_two.solution

end

end RH.EisChain
