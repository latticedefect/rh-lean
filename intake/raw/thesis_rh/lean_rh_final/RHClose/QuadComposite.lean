import RHClose.PanelQuadrature

/-!
# Brick 4d: the composite rule on `[0, 2Nr]`

Panels `[2kr, 2(k+1)r]`, centres `c_k = (2k+1)r`, the same nodes `yⱼ` and weights `ωⱼ` on each. If `f` is smooth and
`|f^{(k)}| ≤ Bₖ` on `[0, 2Nr]` for `k ≤ D + 1`, then
`|∫₀^{2Nr} f − ∑_{k<N} r∑ⱼ ωⱼ f(c_k + r yⱼ)| ≤ N·(∑_{k≤D} Bₖ r^{k+1}δₖ/k! + B_{D+1} r^{D+2}/(D+1)!·(2/(D+2) + ∑ⱼ|ωⱼ||yⱼ|^{D+1}))`
(`composite_error`), from `PanelQuadrature.panel_error` on each panel and Mathlib
`intervalIntegral.sum_integral_adjacent_intervals`.
-/

namespace RHClose.QuadComposite

open Finset MeasureTheory intervalIntegral Set RHClose.PanelQuadrature
open scoped Nat

noncomputable section

/-- The per-panel error bound of `panel_error`. -/
def panelBound (B : ℕ → ℝ) (D : ℕ) (r : ℝ) {n : ℕ} (y ω : Fin n → ℝ) (δ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (D + 1), B k * r ^ (k + 1) * δ k / k ! +
    B (D + 1) * r ^ (D + 2) / (D + 1)! * (2 / (D + 2) + ∑ j, |ω j| * |y j| ^ (D + 1))

/-- **The composite rule.** -/
theorem composite_error {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (N D : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (B : ℕ → ℝ) (hB : ∀ k ≤ D + 1, ∀ x ∈ Icc (0 : ℝ) (2 * N * r), |iteratedDeriv k f x| ≤ B k)
    {n : ℕ} (y ω : Fin n → ℝ) (hy : ∀ j, |y j| ≤ 1) (δ : ℕ → ℝ)
    (hδ : ∀ k ≤ D, |(1 - (-1 : ℝ) ^ (k + 1)) / (k + 1) - ∑ j, ω j * y j ^ k| ≤ δ k) :
    |(∫ x in (0 : ℝ)..(2 * N * r), f x) -
        ∑ p ∈ range N, r * ∑ j, ω j * f ((2 * p + 1) * r + r * y j)| ≤ N * panelBound B D r y ω δ := by
  have hcont : Continuous f := (contDiff_nat hf 0).continuous
  set a : ℕ → ℝ := fun k => 2 * k * r
  have hsplit : ∫ x in (0 : ℝ)..(2 * N * r), f x = ∑ p ∈ range N, ∫ x in a p..a (p + 1), f x := by
    rw [sum_integral_adjacent_intervals (fun k _ => hcont.intervalIntegrable _ _)]
    simp [a]
  rw [hsplit, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpanel : ∀ p ∈ range N, |(∫ x in a p..a (p + 1), f x) - r * ∑ j, ω j * f ((2 * p + 1) * r + r * y j)| ≤
      panelBound B D r y ω δ := by
    intro p hp
    have hpN : (p : ℝ) + 1 ≤ N := by
      have := mem_range.mp hp; exact_mod_cast this
    have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
    set c : ℝ := (2 * p + 1) * r
    have ha1 : a p = c - r := by simp only [a, c]; ring
    have ha2 : a (p + 1) = c + r := by simp only [a, c]; push_cast; ring
    rw [ha1, ha2]
    have hIcc : Icc (c - r) (c + r) ⊆ Icc (0 : ℝ) (2 * N * r) := by
      intro x hx
      constructor
      · have : 0 ≤ c - r := by simp only [c]; nlinarith
        linarith [hx.1]
      · have : c + r ≤ 2 * N * r := by simp only [c]; nlinarith
        linarith [hx.2]
    have hc : c ∈ Icc (0 : ℝ) (2 * N * r) := hIcc ⟨by linarith, by linarith⟩
    exact panel_error hf D B c hr (fun k hk => hB k (by omega) c hc)
      (fun x hx => hB (D + 1) le_rfl x (hIcc hx)) y ω hy δ hδ
  refine (sum_le_sum hpanel).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

end
end RHClose.QuadComposite

#print axioms RHClose.QuadComposite.composite_error
