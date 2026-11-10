import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Connections_NullWindow_widen_core_of_no_null_vector

/-!
# The null-window door

`widen_core_of_no_null_vector` gives the widening step at `n` from the absence of a null vector at a critical level, and
`riemannHypothesis_of_widen_core` gives RH from the widening step at every `n ≥ 2`. Applied one to the other they are a
door: RH from the absence of critical null vectors.
-/

namespace RH.Connections.NullWindow

/-- RH from the absence of critical null vectors: if for every natural number `n ≥ 2` with `PFLevel n`, no level `y*` with
`n ≤ y* ≤ n + 1`, `PosAt n y*` and `¬ PosAt n y` for every `y > y*` has a function `g*` with `IsNullVector n y* g*`, then
Mathlib's `RiemannHypothesis` holds. Proof path: the null-window route, a door of its own — riemannHypothesis_of_widen_core
(the widening step at every `n ≥ 2` implies RH) applied to widen_core_of_no_null_vector at every `n`; the door's hypothesis
is what the route leaves. -/
theorem riemannHypothesis_of_no_null_vector
    (hno : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
        (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn h => widen_core_of_no_null_vector n hn h (hno n hn h)

end RH.Connections.NullWindow
