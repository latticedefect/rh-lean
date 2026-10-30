-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §8
-- (Tom: "you have the argument"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_real_of_pairing_nonneg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic

open ComplexConjugate

namespace RH.Shot

/-- **Weil's criterion, finite core.** `σ` an involution pairing `γ_j` with `conj γ_j`; if the zero-pairing form
`Σ_j a_j conj(a_{σ j})` has nonnegative real part for every `a`, every `γ_j` is real (every zero `½ + iγ_j` on the line). -/
@[blueprint "thm:shot-real-of-pairing-nonneg"]
theorem real_of_pairing_nonneg {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (hpos : ∀ a : Fin n → ℂ, 0 ≤ ((fun a : Fin n → ℂ => ∑ j, a j * conj (a (σ j))) a).re) (j : Fin n) : (γ j).im = 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_real_of_pairing_nonneg.solution

end RH.Shot
