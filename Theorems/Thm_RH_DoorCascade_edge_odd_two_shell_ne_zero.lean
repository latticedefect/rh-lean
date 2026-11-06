-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.edge_odd_two_shell_ne_zero
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_edge_odd_two_shell_ne_zero
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Algebra.Group.Defs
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

/-- For X > 0 and c14 nonzero, iota(edge) - edge for the two-shell edge with coefficients c14, -c14/2 is nonzero at u = 2. -/
@[blueprint "thm:rh-doorcascade-edge-odd-two-shell-ne-zero"]
theorem edge_odd_two_shell_ne_zero {X c14 : ℝ} (hX : 0 < X) (hc : c14 ≠ 0) :
    iota (edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X) 2
      - edge {(1, 4), (4, 1)} (fun jm => if jm = (1, 4) then c14 else -c14 / 2) X 2 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_edge_odd_two_shell_ne_zero.solution

end

end RH.DoorCascade
