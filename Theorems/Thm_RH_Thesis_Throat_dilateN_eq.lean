-- GENERATED statement from intake/raw/plans_2026-11-01/throat/Throat.lean@ad51a8f (whole file; namespace OAI.Bridge.Throat -> RH.Thesis.Throat; the one-dimensional throat of node/unit24-xi-casimir:intake/raw/plans_2026-11-01/thesis_xi/Throat.lean, origin new-physics/openai-math/lean/OAI/Bridge/Throat.lean, plus its n-dimensional section) :: OAI.Bridge.Throat.dilateN_eq
-- (intake copy intake/raw/plans_2026-11-01/throat/Throat.lean; laid out at the pin as module Plans.Nov01.Throat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit25 (Stage 2 spans; namespaces `OAI.Bridge.Throat` -> `RH.Thesis.Throat`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_dilateN_eq
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- `Uₓ ξₙ (u) = e^{nx/2} ξₙ(eˣ u)`: the product state is the `n`-dimensional dilation of the `n`-dimensional Gaussian. -/
@[blueprint "thm:thesis-throat-dilaten-eq"]
theorem dilateN_eq (n : ℕ) (x : ℝ) (u : Fin n → ℝ) :
    dilateN n x u = exp (n * x / 2) * ∏ i, xi (exp x * u i) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_dilateN_eq.solution

end

end RH.Thesis.Throat
