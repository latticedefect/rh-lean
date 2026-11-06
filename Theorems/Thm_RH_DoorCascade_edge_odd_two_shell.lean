-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.edge_odd_two_shell
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_edge_odd_two_shell
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- For the two-shell edge on indices (1,4),(4,1) with coefficients c14 and -c14/2, iota(edge) - edge at u equals u^-1 * (-(3/2) c14) * (exp(-X (u + 4/u)) - exp(-X (4u + 1/u))). -/
@[blueprint "thm:rh-doorcascade-edge-odd-two-shell"]
theorem edge_odd_two_shell (X u c14 : ℝ) (hu : u ≠ 0) :
    iota (edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X) u
      - edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X u
    = u⁻¹ * (-(3 / 2) * c14) * (Real.exp (-X * (u + 4 / u)) - Real.exp (-X * (4 * u + 1 / u))) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_edge_odd_two_shell.solution

end

end RH.DoorCascade
