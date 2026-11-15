import V311Local

/-!
V311 integral obstruction: no native `x` with `latticeN x = 6` satisfies the reduced
containment predicate `KR` for the literal norm-`(2, 3)` pair. Structural fact only.
-/
noncomputable section
namespace DesertOctavian.V311Nonprincipal23
open DesertOctavian
open DesertOctavian.V305Nonprincipal hiding c2 c3 right_right_nonprincipal right_right_index
  right_right_finite physical_right_right_nonprincipal right_right_joint_surjective

/-- `144 N(x)` is the weighted sum of squares of the raw coordinates; drop all but one. -/
theorem lin_bound (x : VecZ) :
    (3 * x 0 - 4 * x 2 + 16 * x 3 + 6 * x 6) ^ 2 ≤ 12 * latticeN x := by
  simp only [latticeN]
  nlinarith [sq_nonneg (6 * x 0), sq_nonneg (3 * x 1), sq_nonneg (2 * x 2),
    sq_nonneg (3 * x 1 - 8 * x 2 + 2 * x 3), sq_nonneg (6 * x 2 + 12 * x 4),
    sq_nonneg (-3 * x 1 + 24 * x 3 + 6 * x 5),
    sq_nonneg (3 * x 1 - 8 * x 2 + 6 * x 3 - 6 * x 5 + 12 * x 7)]

/-- The concrete bilinear bound against `c3`. -/
theorem B_c3_sq_le (x : VecZ) : B x c3 ^ 2 ≤ 4 * latticeN x * latticeN c3 := by
  rw [B_c3, latticeN_c3]
  have h := lin_bound x
  linarith

theorem latticeN_form3 (x : VecZ) (v0 v1 v2 v3 v4 v5 v7 : ℤ) (e0 : x 0 = 3 * v0)
    (e1 : x 1 = 3 * v1) (e2 : x 2 = 3 * v2) (e3 : x 3 = 3 * v3) (e4 : x 4 = 3 * v4)
    (e5 : x 5 = 3 * v5) (e7 : x 7 = 3 * v7) :
    ∃ q : ℤ, latticeN x =
      3 * x 6 ^ 2 + 3 * x 6 * (3 * v0 - 4 * v2 + 16 * v3) + 9 * q := by
  refine ⟨latticeN ![v0, v1, v2, v3, v4, v5, 0, v7], ?_⟩
  simp only [latticeN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e0, e1, e2,
    e3, e4, e5, e7]
  ring

theorem mod3_core (m z q : ℤ) (h : 3 * m ^ 2 + 3 * m * z + 9 * q = 6) : (3 : ℤ) ∣ z - m := by
  obtain ⟨a, r, hm, hr⟩ : ∃ a r : ℤ, m = 3 * a + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨m / 3, m % 3, by omega, by omega⟩
  obtain ⟨c, s, hz, hs⟩ : ∃ c s : ℤ, z = 3 * c + s ∧ (s = 0 ∨ s = 1 ∨ s = 2) :=
    ⟨z / 3, z % 3, by omega, by omega⟩
  subst hm hz
  have hE : 27 * (a * a) + 27 * (a * c) + 18 * (a * r) + 9 * (a * s) + 9 * (r * c) +
      3 * (r * r) + 3 * (r * s) + 9 * q = 6 := by linear_combination h
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega

/-- No native element of norm `6` satisfies the reduced containment predicate. -/
theorem no_norm_six_KR (x : VecZ) (hx : latticeN x = 6) : ¬ KR x := by
  intro h
  obtain ⟨p01, p2, p3, p4, p5, p6, p7⟩ := KR_mod2 x h
  obtain ⟨q0, q1, q2, q3, q4, q5, q7⟩ := KR_mod3 x h
  have hodd : ¬ (2 : ℤ) ∣ x 0 := by
    intro p0
    have hall : ∀ k, (2 : ℤ) ∣ x k := by
      refine forall8 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    have hall' : ∀ k, ∃ q, x k = 2 * q := fun k => hall k
    choose v hv using hall'
    have hxv : x = (2 : ℤ) • v := funext hv
    have hN := latticeN_zsmul 2 v
    rw [← hxv, hx] at hN
    omega
  obtain ⟨v0, e0⟩ := q0
  obtain ⟨v1, e1⟩ := q1
  obtain ⟨v2, e2⟩ := q2
  obtain ⟨v3, e3⟩ := q3
  obtain ⟨v4, e4⟩ := q4
  obtain ⟨v5, e5⟩ := q5
  obtain ⟨v7, e7⟩ := q7
  obtain ⟨q, hq⟩ := latticeN_form3 x v0 v1 v2 v3 v4 v5 v7 e0 e1 e2 e3 e4 e5 e7
  rw [hx] at hq
  have hd := mod3_core (x 6) (3 * v0 - 4 * v2 + 16 * v3) q hq.symm
  have hb := lin_bound x
  rw [hx] at hb
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = 3 * x 0 - 4 * x 2 + 16 * x 3 + 6 * x 6 := ⟨_, rfl⟩
  rw [← ht] at hb
  have hu : t ≤ 8 := by nlinarith
  have hl : -8 ≤ t := by nlinarith
  clear hb
  omega

end DesertOctavian.V311Nonprincipal23
