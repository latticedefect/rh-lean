-- GENERATED statement from intake/raw/plans_2026-11-01/packing_mine/DualCertificate.lean@fb0b6719 (whole file; commit fb0b6719, Delsarte abstract step) :: RH.Thesis.PackingMine.card_le_of_dualCertificate
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/DualCertificate.lean; laid out at the pin as module Plans.Nov01.DualCertificate = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMine_card_le_of_dualCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace RH.Thesis.PackingMine

section
open Finset

/-- For a finite set `C`, a kernel `K` and constants `a0 > 0`, `d ≥ 0` with `K u u ≤ d` on `C`, `K u v ≤ 0` for distinct `u v ∈ C`, and `a0 * |C|^2 ≤ ∑∑ K u v`, we get `|C| ≤ d / a0`. -/
@[blueprint "thm:thesis-packingmine-card-le-of-dualcertificate"]
theorem card_le_of_dualCertificate {α : Type*} (C : Finset α) (K : α → α → ℝ) (a0 d : ℝ)
    (ha : 0 < a0) (hd : 0 ≤ d)
    (hdiag : ∀ u ∈ C, K u u ≤ d)
    (hoff : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → K u v ≤ 0)
    (hpd : a0 * (C.card : ℝ) ^ 2 ≤ ∑ u ∈ C, ∑ v ∈ C, K u v) :
    (C.card : ℝ) ≤ d / a0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMine_card_le_of_dualCertificate.solution

end

end RH.Thesis.PackingMine
