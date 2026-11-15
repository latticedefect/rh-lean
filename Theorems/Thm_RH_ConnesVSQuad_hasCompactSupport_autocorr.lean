-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.hasCompactSupport_autocorr
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_hasCompactSupport_autocorr
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis

/-- `A_g` vanishes outside `[−log x, log x]` for a window, so it has compact support. -/
@[blueprint "thm:rh-connesvsquad-hascompactsupport-autocorr"]
theorem hasCompactSupport_autocorr {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    HasCompactSupport (autocorr g) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_hasCompactSupport_autocorr.solution

end

end RH.ConnesVSQuad
