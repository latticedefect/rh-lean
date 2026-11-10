-- GENERATED statement from intake/raw/plans_2026-11-09/null_window_door/NullWindowDoor.lean@5968c4bc (whole file; commit 5968c4bc, the null-window door: RH from the absence of critical null vectors) :: RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector
-- (intake copy intake/raw/plans_2026-11-09/null_window_door/NullWindowDoor.lean; laid out at the pin as module Plans.Nov09.NullWindowDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit54 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_riemannHypothesis_of_no_null_vector
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.NullWindow

section

/-- RH from the absence of critical null vectors: if for every natural number `n ≥ 2` with `PFLevel n`, no level `y*` with `n ≤ y* ≤ n + 1`, `PosAt n y*` and `¬ PosAt n y` for every `y > y*` has a function `g*` with `IsNullVector n y* g*`, then Mathlib's `RiemannHypothesis` holds. Proof path: the null-window route, a door of its own — riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) applied to widen_core_of_no_null_vector at every `n`; the door's hypothesis is what the route leaves. -/
@[blueprint "thm:rh-connections-nullwindow-riemannhypothesis-of-no-null-vector"]
theorem riemannHypothesis_of_no_null_vector
    (hno : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
        (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_riemannHypothesis_of_no_null_vector.solution

end

end RH.Connections.NullWindow
