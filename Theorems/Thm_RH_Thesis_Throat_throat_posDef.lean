-- GENERATED statement from intake/raw/plans_2026-11-01/throat/Throat.lean@ad51a8f (whole file; namespace OAI.Bridge.Throat -> RH.Thesis.Throat; the one-dimensional throat of node/unit24-xi-casimir:intake/raw/plans_2026-11-01/thesis_xi/Throat.lean, origin new-physics/openai-math/lean/OAI/Bridge/Throat.lean, plus its n-dimensional section) :: OAI.Bridge.Throat.throat_posDef
-- (intake copy intake/raw/plans_2026-11-01/throat/Throat.lean; laid out at the pin as module Plans.Nov01.Throat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit25 (Stage 2 spans; namespaces `OAI.Bridge.Throat` -> `RH.Thesis.Throat`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_throat_posDef
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- **Lemma A**: the archimedean autocorrelation `1/√cosh` is positive-definite. -/
@[blueprint "thm:thesis-throat-throat-posdef"]
theorem throat_posDef (n : ℕ) (c x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (1 / √(cosh (x i - x j))) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_throat_posDef.solution

end

end RH.Thesis.Throat
