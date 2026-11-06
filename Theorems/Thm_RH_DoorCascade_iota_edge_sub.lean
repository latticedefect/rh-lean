-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.iota_edge_sub
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_iota_edge_sub
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology

/-- For a swap-closed index set s and u nonzero, iota(edge) - edge at u equals u^-1 times the sum of (c(m,j) - c(j,m)) exp(-X (j u + m/u)). -/
@[blueprint "thm:rh-doorcascade-iota-edge-sub"]
theorem iota_edge_sub (s : Finset (ℕ × ℕ)) (hs : ∀ jm ∈ s, (jm.2, jm.1) ∈ s) (c : ℕ × ℕ → ℝ) (X : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    iota (edge s c X) u - edge s c X u =
      u⁻¹ * ∑ jm ∈ s, (c (jm.2, jm.1) - c jm) * Real.exp (-X * (jm.1 * u + jm.2 / u)) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_iota_edge_sub.solution

end

end RH.DoorCascade
