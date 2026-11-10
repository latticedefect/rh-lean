-- NEW statement (no frozen source declaration): a DAG composition written 2026-11-10 (Tom: "wire them in"; "Yes, next").
-- The null-window door put on the live path's open statement: its hypothesis is asked for n ≥ 3 only, the case n = 2 being
-- level 3 (widen_core_two from pfLevel_three_kernel) through the sealed widen_core_of_ge_three and widen_core_of_no_null_vector.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_null_vector_ge_three
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.NullWindow.Wire

open RH.Thesis RH.Connections.NullWindow

/-- Mathlib's `RiemannHypothesis` follows if, for every natural number `n ≥ 3` with photon-free positivity at level `n`
(`PFLevel n`), no critical level `y*` with `n ≤ y* ≤ n + 1` (`PosAt n y*`, and `¬ PosAt n y` for every `y > y*`) has a
function `g*` with `IsNullVector n y* g*`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2`
implies RH) — the null-window route on that door's hypothesis for `n ≥ 3` only: the step at `n` from the absence of a
null vector by widen_core_of_no_null_vector, the case `n = 2` by widen_core_of_ge_three from level 3. -/
@[blueprint "thm:rh-connections-nullwindow-wire-riemannhypothesis-of-no-null-vector-ge-three"]
theorem riemannHypothesis_of_no_null_vector_ge_three
    (hno : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
        (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_null_vector_ge_three.solution

end RH.Connections.NullWindow.Wire
