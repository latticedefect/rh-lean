import Collision

namespace DesertOctavian.V135
open V134

variable {R : Type*} [CommRing R]

/-- Coordinates on the complete represented plane; the two parameters stay separate. -/
def inFactor (s u t w x y l k : R) : Fin 8 → R :=
  quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))

/-- The forced output swaps the plane parameters and reverses the h coordinate. -/
def outFactor (s u t w x y l k : R) : Fin 8 → R :=
  quaternion (k*t) (l*(u*x-w*y)) (-k*s) (l*(u*y+w*x))

theorem star_quaternion (a b c d e f g h : R) :
    star (quaternion a b c d) (quaternion e f g h) =
      quaternion (a*e-2*b*f-c*g-2*d*h) (a*f+b*e-c*h+d*g)
        (a*g+2*b*h+c*e-2*d*f) (a*h-b*g+c*f+d*e) := by
  funext n
  fin_cases n <;> simp [quaternion, star] <;> ring

theorem conj_quaternion (a b c d : R) :
    octConj (quaternion a b c d) = quaternion a (-b) (-c) (-d) := by
  funext n
  fin_cases n <;> simp [quaternion, octConj]

private theorem swap_0 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 0 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 0 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 0 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero]
  linear_combination (-k*t)*hbal + (4*k*t*(u^2+w^2))*hxy

private theorem swap_1 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 1 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 1 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 1 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (l*(u*x-w*y))*hbal

private theorem swap_2 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 2 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 2 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 2 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  ring

private theorem swap_3 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 3 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 3 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 3 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  ring

private theorem swap_4 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 4 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 4 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 4 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  linear_combination (k*s)*hbal + (-4*k*s*(u^2+w^2))*hxy

private theorem swap_5 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 5 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 5 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 5 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  linear_combination (l*(u*y+w*x))*hbal

private theorem swap_6 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 6 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 6 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 6 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  ring

private theorem swap_7 (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (_hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) 7 =
      (normSq (quaternion s u t w) • outFactor s u t w x y l k) 7 := by
  rw [balanced_circle_outer s u t w x y _ hbal]
  change star (quaternion (2*t) 0 (-2*s) 0)
    (star (quaternion 0 (u*x-w*y) 0 (u*y+w*x))
      (octConj (quaternion (l*t) (k*(u*x-w*y)) (l*s) (k*(u*y+w*x))))) 7 = _
  rw [conj_quaternion, star_quaternion, star_quaternion, normSq_quaternion]
  simp only [outFactor, quaternion, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  ring

/-- The outer-norm denominator cancels identically on the represented plane. -/
theorem swap_numerator (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) :
    fieldMul (circle x y) (outer (quaternion s u t w) (octConj (inFactor s u t w x y l k))) =
      normSq (quaternion s u t w) • outFactor s u t w x y l k := by
  funext n
  fin_cases n
  · exact swap_0 s u t w x y l k hbal hxy
  · exact swap_1 s u t w x y l k hbal hxy
  · exact swap_2 s u t w x y l k hbal hxy
  · exact swap_3 s u t w x y l k hbal hxy
  · exact swap_4 s u t w x y l k hbal hxy
  · exact swap_5 s u t w x y l k hbal hxy
  · exact swap_6 s u t w x y l k hbal hxy
  · exact swap_7 s u t w x y l k hbal hxy

theorem forced_output_swap (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) :
    normalizedOuter (quaternion s u t w) x y (octConj (inFactor s u t w x y l k)) =
      outFactor s u t w x y l k := by
  rw [normalizedOuter_apply, swap_numerator s u t w x y l k hbal hxy,
    smul_smul, inv_mul_cancel₀ (ne_of_gt (normSq_pos _ hb)), one_smul]

theorem input_plane (s u t w x y l k : ℝ) :
    inFactor s u t w x y l k =
      (l/2) • octConj (leftFactor s t) + k • rightFactor u w x y := by
  funext n
  fin_cases n <;>
    simp [inFactor, quaternion, leftFactor, rightFactor, circle, octConj] <;> ring

/-- These parameters exhaust the represented plane, not only a subset of it. -/
theorem represented_iff_inFactor (s u t w x y : ℝ) (i : VecR)
    (hb : quaternion s u t w ≠ 0)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star (normalizedOuter (quaternion s u t w) x y (octConj i))
      (star i v) = normalizedOuter (quaternion s u t w) x y v) ↔
      ∃ l k : ℝ, i = inFactor s u t w x y l k := by
  rw [represented_input_iff_plane s u t w x y i hb hbal hxy hi]
  constructor
  · rintro ⟨a,c,he⟩
    refine ⟨2*a,c,?_⟩
    rw [input_plane]
    simpa only [mul_div_cancel_left₀ a (by norm_num : (2:ℝ) ≠ 0)] using he
  · rintro ⟨l,k,rfl⟩
    exact ⟨l/2,k,input_plane s u t w x y l k⟩

theorem inFactor_norm (s u t w x y l k : R)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) :
    normSq (inFactor s u t w x y l k) = 2*(u^2+w^2)*(l^2+k^2) := by
  rw [inFactor, normSq_quaternion]
  linear_combination l^2*hbal + (2*k^2*(u^2+w^2))*hxy

theorem swap_operator (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1)
    (hi : inFactor s u t w x y l k ≠ 0) (v : VecR) :
    (normSq (inFactor s u t w x y l k))⁻¹ •
      star (outFactor s u t w x y l k) (star (inFactor s u t w x y l k) v) =
        normalizedOuter (quaternion s u t w) x y v := by
  rw [← forced_output_swap s u t w x y l k hb hbal hxy]
  exact (represented_input_iff_plane s u t w x y _ hb hbal hxy hi).mpr
    ⟨l/2, k, input_plane s u t w x y l k⟩ v

theorem swap_norm (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1) :
    normSq (outFactor s u t w x y l k) = normSq (inFactor s u t w x y l k) := by
  rw [← forced_output_swap s u t w x y l k hb hbal hxy,
    normalizedOuter_norm _ _ x y hb hxy, normSq_octConj]

theorem swap_profile (s u t w x y l k : ℝ)
    (hb : quaternion s u t w ≠ 0)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hxy : x^2+y^2=1)
    (hi : inFactor s u t w x y l k ≠ 0) (v : VecR) :
    fieldNormPoly ((normSq (inFactor s u t w x y l k))⁻¹ •
      star (outFactor s u t w x y l k)
        (star (inFactor s u t w x y l k) (normalizedActualOuter (quaternion s u t w) v))) =
      fieldNormPoly v := by
  rw [swap_operator s u t w x y l k hb hbal hxy hi]
  exact normalized_twist_profile _ v x y hb hxy

end DesertOctavian.V135
