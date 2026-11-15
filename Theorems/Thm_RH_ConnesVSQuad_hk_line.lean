-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.hk_line
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_hk_line
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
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

/-- On the line `z = 2πm + iy` the kernel is `h_z(k) = (e^y - 1)/(y + 2πi(k - m))`. -/
@[blueprint "thm:rh-connesvsquad-hk-line"]
lemma hk_line (m k : ℤ) (y : ℝ) :
    hk ((2 * Real.pi * m : ℂ) + y * I) k
      = ((Real.exp y - 1 : ℝ) : ℂ) /
          ((y : ℂ) + ((2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) : ℂ) * I) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_hk_line.solution

end

end RH.ConnesVSQuad
