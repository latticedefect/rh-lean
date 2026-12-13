-- GENERATED statement from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence) :: RH.PhaseIndependence.holonomy_of_logIndependence
-- (intake copy intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean; laid out at the pin as module Plans.Dec13.PhaseIndependence = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhaseIndependence_holonomy_of_logIndependence
import Definitions.Def_U64_OAIStatements
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace RH.PhaseIndependence
local notation "ℚ̄" => algebraicClosure ℚ ℂ

noncomputable section
open scoped Real Complex
open Complex Polynomial IntermediateField

/-- **Holonomy door**: under `OAILogIndependence`, real angles `θⱼ` with `e^{iθⱼ}` algebraic which, together with `π`, are
linearly independent over `ℚ`, are algebraically independent over `ℚ` together with `π`. The linear independence is the
hypothesis; by `relation_iff_multiplicative` it fails exactly through a multiplicative relation `Π (e^{iθⱼ})^{nⱼ} = ±1`
among the unitary Frobenius eigenvalues. On the phase route: the Hecke angles of the matter, read as phases. -/
@[blueprint "thm:rh-phaseindependence-holonomy-of-logindependence"]
theorem holonomy_of_logIndependence (h : OAILogIndependence.{0}) {ι : Type} (θ : ι → ℝ)
    (hθ : ∀ j, cexp ((θ j : ℂ) * I) ∈ ℚ̄)
    (hlin : LinearIndependent ℚ (fun o : Option ι => Option.elim o π θ)) :
    AlgebraicIndependent ℚ (fun o : Option ι => Option.elim o π θ) := by p2m_exact_reverting @P2MW.S_RH_PhaseIndependence_holonomy_of_logIndependence.solution

end

end RH.PhaseIndependence
