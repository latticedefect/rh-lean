-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.quadNonneg_of_tendsto
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_quadNonneg_of_tendsto
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- If matrices Mseq i are eventually positive semidefinite (QuadNonneg) along a non-trivial filter and converge to M, then M is positive semidefinite. -/
@[blueprint "thm:rh-doorcascade-quadnonneg-of-tendsto"]
theorem quadNonneg_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {m : ℕ}
    {Mseq : ι → Matrix (Fin m) (Fin m) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hlim : Tendsto Mseq l (𝓝 M)) (hpos : ∀ᶠ i in l, QuadNonneg (Mseq i)) : QuadNonneg M := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_quadNonneg_of_tendsto.solution

end

end RH.DoorCascade
