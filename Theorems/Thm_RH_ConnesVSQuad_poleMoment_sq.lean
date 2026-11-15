-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.poleMoment_sq
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_poleMoment_sq
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis

/-- `M₀(g)² = ∫ A_g(t) e^{t/2} dt` for a window (Fubini on `[−L/2, L/2] × [−L, L]`). -/
@[blueprint "thm:rh-connesvsquad-polemoment-sq"]
theorem poleMoment_sq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    poleMoment g ^ 2 = ∫ t, autocorr g t * Real.exp (t / 2) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_poleMoment_sq.solution

end

end RH.ConnesVSQuad
