-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.tendsto_hk_line
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_tendsto_hk_line
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open RH.ConnesVS

/-- The kernel at `2πm + iy` tends to `1` at `k = m` and to `0` at `k ≠ m` as `y → 0⁺`. -/
@[blueprint "thm:rh-connesvsquad-tendsto-hk-line"]
lemma tendsto_hk_line (m k : ℤ) :
    Tendsto (fun y : ℝ => hk ((2 * Real.pi * m : ℂ) + y * I) k) (𝓝[>] 0)
      (𝓝 (if k = m then 1 else 0)) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_tendsto_hk_line.solution

end

end RH.ConnesVSQuad
