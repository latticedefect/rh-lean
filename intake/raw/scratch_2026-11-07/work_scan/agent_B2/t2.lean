import Mathlib
import Theorems
import Vendor.Nov01.Polya
open Complex RH.Thesis.Polya

-- Ladder / Connect
example {ρ : ℂ} (h : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) : riemannZeta (1 - ρ) = 0 :=
  (RH.Thesis.MoebiusDoor.nontrivialZero_one_sub h).1
example {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {ρ : ℂ} (h : RH.Thesis.IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 := by exact?
example (z : ℂ) : H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + I * z) := by exact?
example : RealRooted 0 ↔ _root_.RiemannHypothesis := by exact?
example : Differentiable ℂ xiLine := by exact?
example (σ : ℝ) : 0 < (RH.Thesis.Xi.xi σ).re ∧ (RH.Thesis.Xi.xi σ).im = 0 := by exact?
example : xiLine (I / 2) = 1 / 2 := by exact?
example (t : ℂ) : RH.Thesis.Xi.xi t = (starRingEnd ℂ) (RH.Thesis.Xi.xi ((starRingEnd ℂ) t)) := by exact?
-- generic
example {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ} (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hnn x (interior_subset hx))
example {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ} (hd : ∀ x ∈ D, HasDerivAt f (f' x) x) (hnp : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hnp x (interior_subset hx))
example (T : ℝ) : ∃ t : ℝ, T < t ∧ 0 < t ∧ riemannZeta (1 / 2 + t * Complex.I) = 0 := by
  obtain ⟨t, ht, h⟩ := RH.Hardy.hardy_zeta (max T 0)
  exact ⟨t, lt_of_le_of_lt (le_max_left _ _) ht, lt_of_le_of_lt (le_max_right _ _) ht, h⟩
example {s : ℂ} (h : s.im ≠ 0) : s ≠ 2 := by rintro rfl; simp at h
example (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  have := Real.cosh_le_cosh.2 (le_of_eq (abs_abs x).symm)
  exact?
