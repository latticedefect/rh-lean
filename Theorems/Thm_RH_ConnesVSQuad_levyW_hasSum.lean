-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.levyW_hasSum
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_levyW_hasSum
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

/-- For `u > 0`, `Σ_n 2e^{−(2n+½)u} = w(u)`: the Lévy weight is the sum of the exponential kernels of the terms of
`levyEnergy`, so the series of Lévy terms is one integral against `w`. -/
@[blueprint "thm:rh-connesvsquad-levyw-hassum"]
theorem levyW_hasSum {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)) (levyW u) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_levyW_hasSum.solution

end

end RH.ConnesVSQuad
