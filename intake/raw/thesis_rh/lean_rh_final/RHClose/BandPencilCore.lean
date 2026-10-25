import RHClose.Band299Certificate
import RHClose.IntegrandBounds
import RHClose.QuadEntry
import RHClose.HValue
import RHClose.CertifiedMu
import RHClose.NodeData

/-!
# Brick 4d: a pencil entry as `2hᵢhₗ + [i=l](μ − λ)·2a/(4i+1) + (1/π)∫₀⁴⁵ gᵢgₗ(m − μ)`, and midpoint–radius algebra

`pencil_eq` unfolds `Band299Certificate.pencil` (with `⟪Lᵢ, Lₗ⟫ = [i=l]·2a/(4i+1)`, `LegendreBlock.inner_legLp_diag`, and
`∫_{(0,45]} = ∫₀⁴⁵`). `abs_mul_sub_le` (`|xy − x₀y₀| ≤ |x₀|e_y + |y₀|eₓ + eₓe_y`) and `abs_sub_mid_le` (an interval as
midpoint ± half-width) are the only arithmetic used to combine the certified windows of `hᵢ`, `μ`, `a`, `1/π` and the
integral. `fl`: the floor of a rational as `num / den`, with `fl q ≤ q < fl q + 1` (`fl_le`, `lt_fl_add_one`).
-/

namespace RHClose.BandPencilCore

open RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.BandKernel RiemannHypothesis.MatrixBlock
open RHClose.LegendreBlock RHClose.IntegrandBounds RHClose.NodeData RHClose.Band299Certificate
open scoped RealInnerProductSpace

theorem abs_mul_sub_le {x y x₀ y₀ eₓ e_y : ℝ} (hx : |x - x₀| ≤ eₓ) (hy : |y - y₀| ≤ e_y) :
    |x * y - x₀ * y₀| ≤ |x₀| * e_y + |y₀| * eₓ + eₓ * e_y := by
  have hex : 0 ≤ eₓ := (abs_nonneg _).trans hx
  have hsplit : x * y - x₀ * y₀ = x₀ * (y - y₀) + y₀ * (x - x₀) + (x - x₀) * (y - y₀) := by ring
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left hy (abs_nonneg x₀)
  have h2 := mul_le_mul_of_nonneg_left hx (abs_nonneg y₀)
  have h3 := mul_le_mul hx hy (abs_nonneg _) hex
  linarith

theorem abs_sub_mid_le {x lo hi : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : |x - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- The floor of a rational. -/
def fl (q : ℚ) : ℤ := q.num / (q.den : ℤ)

theorem fl_le (q : ℚ) : ((fl q : ℤ) : ℝ) ≤ (q : ℝ) := by
  have h := RHClose.NodeTransform.floor_div_le q.num q.den_pos
  rw [Rat.cast_def]; exact h

theorem lt_fl_add_one (q : ℚ) : (q : ℝ) < ((fl q : ℤ) : ℝ) + 1 := by
  have h := RHClose.NodeTransform.lt_floor_div_add_one q.num q.den_pos
  rw [Rat.cast_def]; exact h

noncomputable section

/-- `hᵢ = ⟪legLp a i, cosh(·/2)⟫`. -/
def hfun (a : ℝ) (i : ℕ) : ℝ := ⟪legLp a i, coshLp a⟫

theorem pencil_eq (i l : Fin J₀) :
    pencil i l = 2 * hfun aw i * hfun aw l +
      (if i = l then (StabilityBand.farFloor (299 / 100) 45 - lam) * (2 * aw / (4 * ((i : ℕ) : ℝ) + 1)) else 0) +
      (1 / Real.pi) * ∫ τ in (0 : ℝ)..45, (gfun aw i * gfun aw l * RHClose.MNode.mmu) τ := by
  have ha : 0 < aw := lt_of_lt_of_le (by unfold RHClose.HValue.ALO; positivity) aw_bounds.1
  have hint : ∀ F : ℝ → ℝ, (∀ τ, F τ = (gfun aw i * gfun aw l * RHClose.MNode.mmu) τ) →
      ∫ τ in Set.Ioc (0 : ℝ) T₀, F τ = ∫ τ in (0 : ℝ)..45, (gfun aw i * gfun aw l * RHClose.MNode.mmu) τ := by
    intro F hF
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 45)]
    have hT : T₀ = 45 := rfl
    rw [hT]
    simp only [hF]
  have hx : halfWidth x₀ = aw := rfl
  have hμ : StabilityBand.farFloor x₀ T₀ = StabilityBand.farFloor (299 / 100) 45 := rfl
  unfold pencil crossForm hfun
  rw [hx, inner_legLp_diag ha, hint, hμ]
  · by_cases h : i = l
    · subst h
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      ring
    · have h' : ¬ ((i : ℕ) = (l : ℕ)) := fun e => h (Fin.ext e)
      simp only [h, h', if_false]
      ring
  · intro τ; rfl

end
end RHClose.BandPencilCore

#print axioms RHClose.BandPencilCore.abs_mul_sub_le
#print axioms RHClose.BandPencilCore.fl_le
#print axioms RHClose.BandPencilCore.pencil_eq
