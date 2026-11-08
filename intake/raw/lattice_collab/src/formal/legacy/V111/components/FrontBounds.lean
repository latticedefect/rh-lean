import Mathlib

/- Arithmetic lemmas used in the angular-front proof. Integral formulas,
orthogonal projections, and gamma identities remain separate paper inputs. -/
namespace DesertAngularFront

theorem wallis_step (n a : ℝ) (hn : 0 ≤ n)
    (ha : (3 * n + 1) * a ^ 2 ≤ 1) :
    (3 * n + 4) * (a * ((2 * n + 1) / (2 * n + 2))) ^ 2 ≤ 1 := by
  have hd : 0 < 2 * n + 2 := by linarith
  have hc : (3 * n + 4) * (2 * n + 1) ^ 2 ≤
      (3 * n + 1) * (2 * n + 2) ^ 2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right ha (sq_nonneg (2 * n + 2))
  have he : (3 * n + 4) * (a * ((2 * n + 1) / (2 * n + 2))) ^ 2 =
      ((3 * n + 4) * (2 * n + 1) ^ 2 * a ^ 2) / (2 * n + 2) ^ 2 := by
    field_simp [ne_of_gt hd]
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  nlinarith

noncomputable def wallis : ℕ → ℝ
  | 0 => 1
  | n + 1 => wallis n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))

theorem wallis_square (n : ℕ) : (3 * (n : ℝ) + 1) * wallis n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [wallis]
  | succ n ih =>
    have h := wallis_step (n : ℝ) (wallis n) (Nat.cast_nonneg n) ih
    simpa only [wallis, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_assoc, show (3 : ℝ) + 1 = 4 by norm_num] using h

theorem legendre_weight (n a : ℝ)
    (ha : (3 * n + 1) * a ^ 2 ≤ 1) :
    (4 * n + 1) * a ^ 2 ≤ 4 / 3 := by
  nlinarith [sq_nonneg a]

theorem gegenbauer_weight (n a : ℝ) (hn : 0 ≤ n)
    (ha : (3 * n + 1) * a ^ 2 ≤ 1) :
    2 * (2 * n + 1) * (4 * n + 3) * a ^ 2 ≤ 3 * (2 * n + 2) := by
  have hcoef : 2 * (2 * n + 1) * (4 * n + 3) ≤
      3 * (2 * n + 2) * (3 * n + 1) := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3 * (2 * n + 2))
  nlinarith

theorem tensor_constant (p t : ℝ) (ht : t ≠ 0) :
    (9 * p / (32 * (t / 8))) * (p / (3 * (t / 8))) ^ 2 =
      16 * p ^ 3 / t ^ 3 := by
  field_simp
  ring

theorem subdimension_factorization (x v w : ℝ) :
    256 * (x * v) * (x * (1 - v)) * ((1 - x) * w) * ((1 - x) * (1 - w)) =
      (4 * x * (1 - x)) ^ 2 * (4 * v * (1 - v)) * (4 * w * (1 - w)) := by
  ring

end DesertAngularFront

#print axioms DesertAngularFront.wallis_step
#print axioms DesertAngularFront.wallis_square
#print axioms DesertAngularFront.legendre_weight
#print axioms DesertAngularFront.gegenbauer_weight
#print axioms DesertAngularFront.tensor_constant
#print axioms DesertAngularFront.subdimension_factorization
