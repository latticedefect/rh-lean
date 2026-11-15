-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.summable_levyTerm
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_summable_levyTerm
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis RH.Thesis.LevyEnergy

/-- The Lévy terms of a window are summable, so `levyEnergy g = Σ' n, levyTerm g n` is their sum and the series can be
exchanged with the integral; the partial sums are bounded by `(1/π)∫₀^∞ ĝ²(k − k(0))` through the pairing and
the series of Lorentzian tails. -/
@[blueprint "thm:rh-connesvsquad-summable-levyterm"]
theorem summable_levyTerm {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable (fun n : ℕ => levyTerm g n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_summable_levyTerm.solution

end

end RH.ConnesVSQuad
