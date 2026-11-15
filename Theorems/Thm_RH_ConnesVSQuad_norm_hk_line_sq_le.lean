-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.norm_hk_line_sq_le
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_norm_hk_line_sq_le
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open RH.ConnesVS

/-- For `0 < y ≤ 1`, on the line `z = 2πm + iy`: `‖h_z(k)‖² ≤ 4/(1 + (k - m)²)`. -/
@[blueprint "thm:rh-connesvsquad-norm-hk-line-sq-le"]
lemma norm_hk_line_sq_le (m k : ℤ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ‖hk ((2 * Real.pi * m : ℂ) + y * I) k‖ ^ 2 ≤ 4 / (1 + ((k - m : ℤ) : ℝ) ^ 2) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_norm_hk_line_sq_le.solution

end

end RH.ConnesVSQuad
