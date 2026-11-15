-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.tendsto_ftl2_line
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_tendsto_ftl2_line
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open RH.ConnesVS

/-- For square-summable `ξ`, `ftl2 ξ (2πm + iy) → ξ m` as `y → 0⁺` (dominated convergence, bound
`ξ_k² + 4/(1 + (k - m)²)`). -/
@[blueprint "thm:rh-connesvsquad-tendsto-ftl2-line"]
theorem tendsto_ftl2_line (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2) (m : ℤ) :
    Tendsto (fun y : ℝ => ftl2 ξ ((2 * Real.pi * m : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (ξ m : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_tendsto_ftl2_line.solution

end

end RH.ConnesVSQuad
