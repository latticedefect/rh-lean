-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §8
-- (Tom: "you have the argument"); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_on_line_of_level_forms
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic

open ComplexConjugate

namespace RH.Shot

/-- **Route 1 with forms, finite model.** Positive level forms converging to the zero-pairing form put every zero on the line. -/
@[blueprint "thm:shot-on-line-of-level-forms"]
theorem on_line_of_level_forms {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (Q : ℕ → (Fin n → ℂ) → ℝ) (hQpos : ∀ k a, 0 ≤ Q k a)
    (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds ((fun a : Fin n → ℂ => ∑ j, a j * conj (a (σ j))) a).re)) (j : Fin n) :
    (γ j).im = 0 := by p2m_exact_reverting @P2MW.S_RH_Shot_on_line_of_level_forms.solution

end RH.Shot
