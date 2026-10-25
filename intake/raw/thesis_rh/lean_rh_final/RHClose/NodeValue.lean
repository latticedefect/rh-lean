import RHClose.NodeTransform
import RHClose.LegendreCosScaling

/-!
# Brick 4d: a node value `gᵢ(τ)` enclosed by kernel integers

For `a > 0`, `τ ≥ 0` and any rational `u₀ = P/Q ∈ [0, U]` with `U² ≤ (2J+1)(2J+2)/2`:
**`|gᵢ(τ) − a·gVal/2^p| ≤ a·(gErr/2^p + √(2/(4i+1))·tailCos 1 U J + √(2/(4i+1))·√(2/3)·|aτ − P/Q|)`**
(`abs_g_sub_node_le`), from `gᵢ(τ) = a·Gᵢ(aτ)` (`LegendreCosScaling.inner_legLp_cosLp_scale`), the Lipschitz bound
(`abs_G_sub_le`), the certified truncation at `a = 1` (`LegendreCosTransform.abs_inner_legLp_cosLp_sub_le`) and the
integer pipeline (`NodeTransform.abs_series_sub_gVal_le`).
-/

namespace RHClose.NodeValue

open Finset RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate RHClose.LegendreBlock
open RHClose.LegendreCosTransform RHClose.LegendreCosScaling RHClose.NodeTransform
open scoped RealInnerProductSpace Nat

noncomputable section

/-- **`Gᵢ(P/Q)` enclosed by the pipeline and the truncation.** -/
theorem abs_G_sub_gVal_le (p q : ℕ) {P Q : ℕ} (hQ : 0 < Q) (i J : ℕ) {U : ℝ} (hU : (P : ℝ) / Q ≤ U)
    (hJ : U ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) (sl : List ℤ) (hsl : sl.length = J)
    (hs : ∀ k < J, sl.getD k 0 = sTab q i k) :
    |⟪legLp 1 i, cosLp 1 ((P : ℝ) / Q)⟫ - (gVal q (tList p P Q J) sl : ℝ) / 2 ^ p| ≤
      (gErr q i (tList p P Q J) sl : ℝ) / 2 ^ p + Real.sqrt (2 / (4 * (i : ℝ) + 1)) * tailCos 1 U J := by
  have hu0 : (0 : ℝ) ≤ (P : ℝ) / Q := by positivity
  have hJ' : (U * 1) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2 := by rw [mul_one]; exact hJ
  have htr := abs_inner_legLp_cosLp_sub_le one_pos hJ' hu0 hU i
  have hpipe := abs_series_sub_gVal_le p q (P := P) hQ i J sl hsl hs
  have hser : 2 * 1 * ∑ m ∈ range J, (-1 : ℝ) ^ m * (1 * ((P : ℝ) / Q)) ^ (2 * m) / ((2 * m)! : ℝ) *
      legMoment i m = 2 * ∑ m ∈ range J, tReal P Q m * legMoment i m := by
    unfold tReal; simp only [one_mul, mul_one]
  rw [hser] at htr
  simp only [mul_one] at htr
  set S := 2 * ∑ m ∈ range J, tReal P Q m * legMoment i m
  have key : ⟪legLp 1 i, cosLp 1 ((P : ℝ) / Q)⟫ - (gVal q (tList p P Q J) sl : ℝ) / 2 ^ p =
      (S - (gVal q (tList p P Q J) sl : ℝ) / 2 ^ p) + (⟪legLp 1 i, cosLp 1 ((P : ℝ) / Q)⟫ - S) := by ring
  rw [key]
  exact (abs_add_le _ _).trans (add_le_add hpipe htr)

/-- **A node value `gᵢ(τ) = ⟪legLp a i, cos(τ·)⟫`, enclosed.** -/
theorem abs_g_sub_node_le (p q : ℕ) {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) {P Q : ℕ} (hQ : 0 < Q) (i J : ℕ)
    {U : ℝ} (hU : (P : ℝ) / Q ≤ U) (hJ : U ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) (sl : List ℤ)
    (hsl : sl.length = J) (hs : ∀ k < J, sl.getD k 0 = sTab q i k) :
    |⟪legLp a i, cosLp a τ⟫ - a * ((gVal q (tList p P Q J) sl : ℝ) / 2 ^ p)| ≤
      a * ((gErr q i (tList p P Q J) sl : ℝ) / 2 ^ p + Real.sqrt (2 / (4 * (i : ℝ) + 1)) * tailCos 1 U J +
        Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) * |a * τ - (P : ℝ) / Q|) := by
  rw [inner_legLp_cosLp_scale ha i hτ, ← mul_sub, abs_mul, abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have h1 := abs_G_sub_le i (a * τ) ((P : ℝ) / Q)
  have h2 := abs_G_sub_gVal_le p q hQ i J hU hJ sl hsl hs
  have key : ⟪legLp 1 i, cosLp 1 (a * τ)⟫ - (gVal q (tList p P Q J) sl : ℝ) / 2 ^ p =
      (⟪legLp 1 i, cosLp 1 (a * τ)⟫ - ⟪legLp 1 i, cosLp 1 ((P : ℝ) / Q)⟫) +
        (⟪legLp 1 i, cosLp 1 ((P : ℝ) / Q)⟫ - (gVal q (tList p P Q J) sl : ℝ) / 2 ^ p) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  linarith

end
end RHClose.NodeValue

#print axioms RHClose.NodeValue.abs_G_sub_gVal_le
#print axioms RHClose.NodeValue.abs_g_sub_node_le
