-- GENERATED statement from intake/raw/plans_2026-11-01/throat/Throat.lean@ad51a8f (whole file; namespace OAI.Bridge.Throat -> RH.Thesis.Throat; the one-dimensional throat of node/unit24-xi-casimir:intake/raw/plans_2026-11-01/thesis_xi/Throat.lean, origin new-physics/openai-math/lean/OAI/Bridge/Throat.lean, plus its n-dimensional section) :: OAI.Bridge.Throat.throatN_pair
-- (intake copy intake/raw/plans_2026-11-01/throat/Throat.lean; laid out at the pin as module Plans.Nov01.Throat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit25 (Stage 2 spans; namespaces `OAI.Bridge.Throat` -> `RH.Thesis.Throat`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_throatN_pair
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- **The `n`-dimensional throat**: `⟨U_a ξₙ, U_b ξₙ⟩ = (1/√cosh(a − b))ⁿ = sech(a − b)^{n/2}`. -/
@[blueprint "thm:thesis-throat-throatn-pair"]
theorem throatN_pair (n : ℕ) (a b : ℝ) :
    ∫ u : Fin n → ℝ, dilateN n a u * dilateN n b u = (1 / √(cosh (a - b))) ^ n := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_throatN_pair.solution

end

end RH.Thesis.Throat
