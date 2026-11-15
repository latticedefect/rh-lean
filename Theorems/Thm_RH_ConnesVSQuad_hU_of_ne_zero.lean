-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.hU_of_ne_zero
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_hU_of_ne_zero
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open RH.ConnesVS

/-- A nonzero square-summable `ξ` has `ftl2 ξ` nonzero somewhere in the open upper half-plane.
This discharges the hypothesis `hU` of `RH.ConnesVS.theorem_6_1`, which the paper's Theorem 6.1
does not carry: `ftl2 ξ (2πm + iy) → ξ m` as `y → 0⁺`, so vanishing on `Im z > 0` forces `ξ = 0`. -/
@[blueprint "thm:rh-connesvsquad-hu-of-ne-zero"]
theorem hU_of_ne_zero (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2) (h0 : ξ ≠ 0) :
    ∃ z₁ : ℂ, 0 < z₁.im ∧ RH.ConnesVS.ftl2 ξ z₁ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_hU_of_ne_zero.solution

end

end RH.ConnesVSQuad
