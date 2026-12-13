-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.golden_e_linearIndependent
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_golden_e_linearIndependent
import Definitions.Def_U64_OAIStatements
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.PhaseIndependence

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- Under Schanuel, `1`, `log φ`, `e log φ`, `iπ` are linearly independent over `ℚ`. -/
@[blueprint "thm:rh-phaseindependence-golden-e-linearindependent"]
theorem golden_e_linearIndependent (hS : OAISchanuel) :
    LinearIndependent ℚ ![(1 : ℂ), ((Real.log Real.goldenRatio : ℝ) : ℂ),
      cexp 1 * ((Real.log Real.goldenRatio : ℝ) : ℂ), (π : ℂ) * I] := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_golden_e_linearIndependent.solution

end

end RH.PhaseIndependence
