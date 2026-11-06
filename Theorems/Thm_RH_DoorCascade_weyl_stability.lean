-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.weyl_stability
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_weyl_stability
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- If qA >= 0, qM >= lam * qA, |qE| <= eps * qA and eps <= lam, then qM + qE >= 0 everywhere. -/
@[blueprint "thm:rh-doorcascade-weyl-stability"]
theorem weyl_stability {α : Type*} (qM qA qE : α → ℝ) (lam eps : ℝ)
    (hA : ∀ v, 0 ≤ qA v) (hM : ∀ v, lam * qA v ≤ qM v) (hE : ∀ v, |qE v| ≤ eps * qA v) (hle : eps ≤ lam) :
    ∀ v, 0 ≤ qM v + qE v := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_weyl_stability.solution

end

end RH.DoorCascade
