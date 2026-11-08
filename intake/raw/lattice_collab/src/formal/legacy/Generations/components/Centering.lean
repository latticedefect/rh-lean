import Mathlib

/-!
# Centering of backward excursions (comb model)

The smoothed zero staircase is `comb y c u = Σ_k H (c (u - y_k))` (`Mortality.lean`).

* `comb_antisymm`: if the configuration is symmetric about `u`, then `comb (u + x) + comb (u - x) = n`
  for every `x`. Every excursion around `u`, in particular every backward one, is centred exactly on
  the level `n/2` (a crest when `n` is even). A birth from such an excursion needs a backward swing of a
  full unit (a half-turn of phase), not half a unit.
* `H_lipschitz`, `comb_lipschitz`: `|H a - H b| ≤ |a - b| / π`, so moving the points by `Σ|y_k - y'_k|`
  moves the comb by at most `(c/π) Σ|y_k - y'_k|`.
* `centering_offset`, `centering_offset_excursion`: for a configuration within `Σ|y - y'|` of a
  configuration symmetric about `u`, the excursion around `u` is centred on `n/2` up to
  `(c/π) Σ|y - y'|` (resp. twice that for the whole excursion).
-/

open Real

namespace Generations

/-- **Antisymmetry about a symmetry centre.** -/
theorem comb_antisymm {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u c : ℝ)
    (hsym : ∀ i, y (σ i) = 2 * u - y i) (x : ℝ) :
    comb y c (u + x) + comb y c (u - x) = n := by
  unfold comb
  have h1 : ∑ k, H (c * (u - x - y k)) = ∑ k, H (c * (u - x - y (σ k))) :=
    (Equiv.sum_comp σ (fun k => H (c * (u - x - y k)))).symm
  have h2 : ∑ k, H (c * (u - x - y (σ k))) = ∑ k, (1 - H (c * (u + x - y k))) := by
    congr 1; ext k
    rw [hsym k, show c * (u - x - (2 * u - y k)) = -(c * (u + x - y k)) by ring]
    linarith [H_add_H_neg (c * (u + x - y k))]
  rw [h1, h2, Finset.sum_sub_distrib]
  simp

/-- The sine integral is 1-Lipschitz (`|sinc| ≤ 1`). -/
lemma Si_lipschitz (a b : ℝ) : |Si a - Si b| ≤ |a - b| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := Si) (C := 1) (fun x _ => (hasDerivAt_Si x).differentiableAt)
    (fun x _ => by rw [(hasDerivAt_Si x).deriv, Real.norm_eq_abs]; exact abs_sinc_le_one x)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

lemma H_lipschitz (a b : ℝ) : |H a - H b| ≤ |a - b| / π := by
  unfold H
  rw [show 1 / 2 + Si a / π - (1 / 2 + Si b / π) = (Si a - Si b) / π by ring, abs_div,
    abs_of_pos pi_pos]
  exact div_le_div_of_nonneg_right (Si_lipschitz a b) pi_pos.le

/-- Moving the points moves the comb by at most `(c/π) Σ |y_k - y'_k|`. -/
theorem comb_lipschitz {n : ℕ} (y y' : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    |comb y c u - comb y' c u| ≤ c / π * ∑ k, |y k - y' k| := by
  unfold comb
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (H_lipschitz _ _).trans (le_of_eq ?_)
  rw [show c * (u - y k) - c * (u - y' k) = c * (y' k - y k) by ring, abs_mul, abs_of_nonneg hc,
    abs_sub_comm]
  ring

/-- **Centering, quantitative.** If `y` is within `Σ|y - y'|` of a configuration `y'` symmetric about
`u`, the comb at `u` is within `(c/π) Σ|y - y'|` of the level `n/2`. -/
theorem centering_offset {n : ℕ} (y y' : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hsym : ∀ i, y' (σ i) = 2 * u - y' i) :
    |comb y c u - n / 2| ≤ c / π * ∑ k, |y k - y' k| := by
  have h0 := comb_antisymm y' σ u c hsym 0
  simp only [add_zero, sub_zero] at h0
  have : comb y' c u = n / 2 := by linarith
  rw [← this]; exact comb_lipschitz y y' hc u

/-- **Centering of the whole excursion.** Around a near-symmetry centre `u`, the comb is antisymmetric
about `n/2` up to `2 (c/π) Σ|y - y'|`, at every distance `x`. -/
theorem centering_offset_excursion {n : ℕ} (y y' : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hsym : ∀ i, y' (σ i) = 2 * u - y' i) (x : ℝ) :
    |comb y c (u + x) + comb y c (u - x) - n| ≤ 2 * (c / π * ∑ k, |y k - y' k|) := by
  have h0 := comb_antisymm y' σ u c hsym x
  have h1 := comb_lipschitz y y' hc (u + x)
  have h2 := comb_lipschitz y y' hc (u - x)
  rw [show comb y c (u + x) + comb y c (u - x) - n
      = (comb y c (u + x) - comb y' c (u + x)) + (comb y c (u - x) - comb y' c (u - x)) by
    rw [← h0]; ring]
  refine (abs_add_le _ _).trans ?_
  linarith

end Generations
