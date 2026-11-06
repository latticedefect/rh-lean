-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.continuous_quad
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_continuous_quad
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- For fixed v, the map M -> v dot (M v) from m by m real matrices to the reals is continuous. -/
@[blueprint "thm:rh-doorcascade-continuous-quad"]
theorem continuous_quad {m : ℕ} (v : Fin m → ℝ) :
    Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => v ⬝ᵥ (M.mulVec v)) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_continuous_quad.solution

end

end RH.DoorCascade
