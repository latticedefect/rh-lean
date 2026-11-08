import NegativeAdmission
import NormObstruction

namespace DesertOctavian.V148
open V133 V134 V138 V146

/-- The only arithmetic obstruction in the rational B5 exhaustion. -/
theorem two_not_rational_square : ¬ IsSquare (2 : ℚ) := by
  have h : ¬ IsSquare (2 : ℕ) := (by norm_num : Nat.Prime 2).not_isSquare
  exact fun hs => h (Rat.isSquare_natCast_iff.mp hs)

/-- Rational cross equations force at most one of the four labelled axes.
This assertion is deliberately not stated over the reals. -/
theorem B5_rational_one_axis (p r x y : ℚ)
    (hpr : p*r+3*x*y=0) (hpx : p*x+2*r*y=0) (hpy : p*y+r*x=0) :
    (r=0 ∧ x=0 ∧ y=0) ∨ (p=0 ∧ x=0 ∧ y=0) ∨
      (p=0 ∧ r=0 ∧ y=0) ∨ (p=0 ∧ r=0 ∧ x=0) := by
  by_cases hp : p=0
  · subst p
    have hxy : x*y=0 := by nlinarith [hpr]
    have hry : r*y=0 := by nlinarith [hpx]
    have hrx : r*x=0 := by simpa using hpy
    by_cases hr : r=0
    · rcases mul_eq_zero.mp hxy with hx | hy
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,hr,hx⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,hr,hy⟩))
    · exact Or.inr (Or.inl ⟨rfl,(mul_eq_zero.mp hrx).resolve_left hr,
        (mul_eq_zero.mp hry).resolve_left hr⟩)
  · have he : x*(p^2-2*r^2)=0 := by
      linear_combination p*hpx-2*r*hpy
    have hns : p^2-2*r^2≠0 := by
      intro heq
      have hr : r≠0 := by
        intro hr
        rw [hr] at heq
        have : p^2=0 := by nlinarith
        exact hp (sq_eq_zero_iff.mp this)
      apply two_not_rational_square
      refine ⟨p/r,?_⟩
      field_simp
      nlinarith
    have hx : x=0 := (mul_eq_zero.mp he).resolve_right hns
    have hy : y=0 := by
      rw [hx] at hpy
      exact (mul_eq_zero.mp (by simpa using hpy : p*y=0)).resolve_left hp
    have hr : r=0 := by
      rw [hx] at hpr
      exact (mul_eq_zero.mp (by simpa using hpr : p*r=0)).resolve_left hp
    exact Or.inl ⟨hr,hx,hy⟩

variable {K : Type*} [Field K] [CharZero K]

/-- The four axes retain their separate labels, including their common scalar endpoints. -/
def axisAlpha (d : Bool) (n : Fin 4) (v z : K) : Fin 8 → K :=
  negativeB5 d (if n=0 then v else 0) (if n=1 then v else 0)
    (if n=2 then v else 0) (if n=3 then v else 0) z

def axisWeight (n : Fin 4) : K := ![1,2,3,6] n

def axisNorm (n : Fin 4) : K := ![2,6,3,1] n

/-- Coordinate planes in order (1,5), (3,6), (2,4), (0,7). -/
def axisI (n : Fin 4) : Fin 8 → K :=
  ![![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],
    ![0,0,1,0,0,0,0,0],![1,0,0,0,0,0,0,0]] n

def axisE (n : Fin 4) : Fin 8 → K :=
  ![![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],
    ![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,1]] n

/-- The literal numerator applied to the conjugate of the first coordinate vector. -/
def axisP (d : Bool) (n : Fin 4) (v z : K) : Fin 8 → K :=
  let k := if d then z else -z
  ![![0,-k,0,0,0,v,0,0],![0,0,0,-k,0,0,2*v,0],
    ![0,0,-k,0,3*v,0,0,0],![k,0,0,0,0,0,0,-v]] n

theorem axisNorm_ne_zero (n : Fin 4) : (axisNorm n : K)≠0 := by
  fin_cases n <;> norm_num [axisNorm]

omit [CharZero K] in
theorem axisI_norm (n : Fin 4) : normSq (axisI n : Fin 8 → K)=axisNorm n := by
  fin_cases n <;> simp [axisI,axisNorm,normSq,Matrix.cons_val]

omit [CharZero K] in
theorem axisP_norm (d : Bool) (n : Fin 4) (v z : K) :
    normSq (axisP d n v z)=axisNorm n*(z^2+axisWeight n*v^2) := by
  cases d <;> fin_cases n <;> simp [axisP,axisNorm,axisWeight,normSq] <;> ring

private theorem axis_alpha_false_0_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 0 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 1 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 2 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 3 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 4 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 5 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 6 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_0_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 0 v z) w 7 =
      ((2*c/axisNorm 0) • star (axisP false 0 v z) (star (axisI 0) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 0 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 1 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 2 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 3 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 4 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 5 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 6 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_1_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 1 v z) w 7 =
      ((2*c/axisNorm 1) • star (axisP false 1 v z) (star (axisI 1) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 0 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 1 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 2 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 3 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 4 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 5 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 6 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_false_2_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 2 v z) w 7 =
      ((2*c/axisNorm 2) • star (axisP false 2 v z) (star (axisI 2) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 0 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 1 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 2 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 3 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 4 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 5 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 6 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_false_3_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator false false (if false then c else 0) (if false then 0 else c)
      (axisAlpha false 3 v z) w 7 =
      ((2*c/axisNorm 3) • star (axisP false 3 v z) (star (axisI 3) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 0 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 1 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 2 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 3 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 4 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 5 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 6 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_0_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 0 v z) w 7 =
      ((2*c/axisNorm 0) • star (axisP true 0 v z) (star (axisI 0) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 0 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 1 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 2 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 3 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 4 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 5 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 6 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_1_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 1 v z) w 7 =
      ((2*c/axisNorm 1) • star (axisP true 1 v z) (star (axisI 1) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 0 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 1 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 2 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 3 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 4 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 5 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 6 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem axis_alpha_true_2_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 2 v z) w 7 =
      ((2*c/axisNorm 2) • star (axisP true 2 v z) (star (axisI 2) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_0 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 0 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 0 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_1 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 1 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 1 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_2 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 2 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 2 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_3 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 3 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 3 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_4 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 4 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 4 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_5 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 5 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 5 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_6 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 6 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 6 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

omit [CharZero K] in
private theorem axis_alpha_true_3_7 (c v z : K) (w : Fin 8 → K) :
    alphaOperator true false (if true then c else 0) (if true then 0 else c)
      (axisAlpha true 3 v z) w 7 =
      ((2*c/axisNorm 3) • star (axisP true 3 v z) (star (axisI 3) w)) 7 := by
  simp [alphaOperator,axisAlpha,negativeB5,axisNorm,axisP,axisI,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

/-- All four signed polynomial ordered-product identities, with physical coordinate weights. -/
theorem axis_alpha_operator (d : Bool) (n : Fin 4) (c v z : K) (w : Fin 8 → K) :
    alphaOperator d false (if d then c else 0) (if d then 0 else c)
      (axisAlpha d n v z) w =
      (2*c/axisNorm n) • star (axisP d n v z) (star (axisI n) w) := by
  funext m
  cases d <;> fin_cases n <;> fin_cases m
  · exact axis_alpha_false_0_0 c v z w
  · exact axis_alpha_false_0_1 c v z w
  · exact axis_alpha_false_0_2 c v z w
  · exact axis_alpha_false_0_3 c v z w
  · exact axis_alpha_false_0_4 c v z w
  · exact axis_alpha_false_0_5 c v z w
  · exact axis_alpha_false_0_6 c v z w
  · exact axis_alpha_false_0_7 c v z w
  · exact axis_alpha_false_1_0 c v z w
  · exact axis_alpha_false_1_1 c v z w
  · exact axis_alpha_false_1_2 c v z w
  · exact axis_alpha_false_1_3 c v z w
  · exact axis_alpha_false_1_4 c v z w
  · exact axis_alpha_false_1_5 c v z w
  · exact axis_alpha_false_1_6 c v z w
  · exact axis_alpha_false_1_7 c v z w
  · exact axis_alpha_false_2_0 c v z w
  · exact axis_alpha_false_2_1 c v z w
  · exact axis_alpha_false_2_2 c v z w
  · exact axis_alpha_false_2_3 c v z w
  · exact axis_alpha_false_2_4 c v z w
  · exact axis_alpha_false_2_5 c v z w
  · exact axis_alpha_false_2_6 c v z w
  · exact axis_alpha_false_2_7 c v z w
  · exact axis_alpha_false_3_0 c v z w
  · exact axis_alpha_false_3_1 c v z w
  · exact axis_alpha_false_3_2 c v z w
  · exact axis_alpha_false_3_3 c v z w
  · exact axis_alpha_false_3_4 c v z w
  · exact axis_alpha_false_3_5 c v z w
  · exact axis_alpha_false_3_6 c v z w
  · exact axis_alpha_false_3_7 c v z w
  · exact axis_alpha_true_0_0 c v z w
  · exact axis_alpha_true_0_1 c v z w
  · exact axis_alpha_true_0_2 c v z w
  · exact axis_alpha_true_0_3 c v z w
  · exact axis_alpha_true_0_4 c v z w
  · exact axis_alpha_true_0_5 c v z w
  · exact axis_alpha_true_0_6 c v z w
  · exact axis_alpha_true_0_7 c v z w
  · exact axis_alpha_true_1_0 c v z w
  · exact axis_alpha_true_1_1 c v z w
  · exact axis_alpha_true_1_2 c v z w
  · exact axis_alpha_true_1_3 c v z w
  · exact axis_alpha_true_1_4 c v z w
  · exact axis_alpha_true_1_5 c v z w
  · exact axis_alpha_true_1_6 c v z w
  · exact axis_alpha_true_1_7 c v z w
  · exact axis_alpha_true_2_0 c v z w
  · exact axis_alpha_true_2_1 c v z w
  · exact axis_alpha_true_2_2 c v z w
  · exact axis_alpha_true_2_3 c v z w
  · exact axis_alpha_true_2_4 c v z w
  · exact axis_alpha_true_2_5 c v z w
  · exact axis_alpha_true_2_6 c v z w
  · exact axis_alpha_true_2_7 c v z w
  · exact axis_alpha_true_3_0 c v z w
  · exact axis_alpha_true_3_1 c v z w
  · exact axis_alpha_true_3_2 c v z w
  · exact axis_alpha_true_3_3 c v z w
  · exact axis_alpha_true_3_4 c v z w
  · exact axis_alpha_true_3_5 c v z w
  · exact axis_alpha_true_3_6 c v z w
  · exact axis_alpha_true_3_7 c v z w

/-- The actual B5 normalized operator, keeping the original ordered multiplication. -/
theorem axis_actual_operator (d : Bool) (n : Fin 4) (c u w v z : K)
    (a b : Fin 8 → K) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n v z) :
    negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a b =
      (c*axisNorm n)⁻¹ • star (axisP d n v z) (star (axisI n) b) := by
  have hbal : (if d then c else 0)^2+(if d then 0 else c)^2=2*(u^2+w^2) := by
    cases d <;> simpa using hb
  unfold negativeOperator
  rw [rawNegativeOperator_balanced d false _ u _ w a b hbal,ha,axis_alpha_operator,
    smul_smul,normSq_quaternion]
  have hn : (if d then c else 0)^2+(if d then 0 else c)^2+2*(u^2+w^2)=2*c^2 := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_pow (by decide : 2≠0),
      zero_add,add_zero] <;> linear_combination -hb
  rw [hn]
  congr 1
  field_simp [hc,axisNorm_ne_zero (K:=K) n]

/-- Same-field conic labels exhaust every rational actual B5 unit. -/
theorem B5_rational_actual_labels (d : Bool) (c u w : ℚ) (a : Fin 8 → ℚ)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a)) :
    ∃ (n : Fin 4) (v z : ℚ), alphaCoordinates d false u w a=axisAlpha d n v z ∧
      z^2+axisWeight n*v^2=c^2 := by
  have hU : u^2+w^2≠0 := by intro h; rw [h] at hb; exact hc (sq_eq_zero_iff.mp (by simpa using hb))
  obtain ⟨p,r,x,y,z,ha,hn,hpr,hpx,hpy⟩ :=
    (negative_B5_actual_units_iff d c u w a hb hU).mp ⟨hu,hk⟩
  rcases B5_rational_one_axis p r x y hpr hpx hpy with h | h | h | h
  · rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨0,p,z,by simpa [axisAlpha] using ha,by simp [axisWeight]; nlinarith [hn,hb]⟩
  · rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨1,r,z,by simpa [axisAlpha] using ha,by simp [axisWeight]; nlinarith [hn,hb]⟩
  · rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨2,x,z,by simpa [axisAlpha] using ha,by simp [axisWeight]; nlinarith [hn,hb]⟩
  · rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨3,y,z,by simpa [axisAlpha] using ha,by simp [axisWeight]; nlinarith [hn,hb]⟩

/-- Every rational admitted B5 operator has rational nonzero equal-positive-norm factors. -/
theorem negative_B5_rational_factor_exists (d : Bool) (c u w : ℚ) (a : Fin 8 → ℚ)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a)) :
    ∃ I J : Fin 8 → ℚ, I≠0 ∧ J≠0 ∧ 0<normSq I ∧ normSq J=normSq I ∧
      ∀ b, (normSq I)⁻¹ • star J (star I b)=negativeOperator d false
        (quaternion (if d then c else 0) u (if d then 0 else c) w) a b := by
  obtain ⟨n,v,z,ha,hn⟩ := B5_rational_actual_labels d c u w a hb hc hu hk
  have hp : 0<(axisNorm n : ℚ) := by fin_cases n <;> norm_num [axisNorm]
  have hJ : normSq (c⁻¹ • axisP d n v z)=axisNorm n := by
    rw [normSq_smul,axisP_norm,hn]
    field_simp
  have hI0 : (axisI n : Fin 8 → ℚ)≠0 := by
    intro h
    have hh := axisI_norm (K:=ℚ) n
    rw [h] at hh
    norm_num [normSq] at hh
    exact (ne_of_gt hp) hh.symm
  have hJ0 : c⁻¹ • axisP d n v z≠0 := by
    intro h
    rw [h] at hJ
    norm_num [normSq] at hJ
    exact (ne_of_gt hp) hJ.symm
  refine ⟨axisI n,c⁻¹ • axisP d n v z,hI0,hJ0,?_,?_,?_⟩
  · rw [axisI_norm]; exact hp
  · rw [axisI_norm]; exact hJ
  · intro b
    rw [axisI_norm,star_smul_left,smul_smul,axis_actual_operator d n c u w v z a b hb hc ha]
    congr 1
    field_simp

/-- The all-zero axis labels give the same scalar endpoint on all four conics. -/
theorem axis_scalar_actual_operator (d : Bool) (n : Fin 4) (c u w z : K)
    (a b : Fin 8 → K) (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d false u w a=axisAlpha d n 0 z) :
    negativeOperator d false
      (quaternion (if d then c else 0) u (if d then 0 else c) w) a b =
      ((if d then z else -z)/c) • b := by
  have ha3 : alphaCoordinates d false u w a=axisAlpha d 3 0 z := by
    simpa [axisAlpha] using ha
  rw [axis_actual_operator d 3 c u w 0 z a b hb hc ha3]
  funext m
  cases d <;> fin_cases m <;>
    simp [axisP,axisI,axisNorm,star,Matrix.cons_val,div_eq_mul_inv] <;> ring

omit [CharZero K] in
/-- At a unit scalar endpoint the unchanged scalar ratio is precisely plus or minus one. -/
theorem axis_scalar_sign (d : Bool) (c z : K) (hc : c≠0) (hz : z^2=c^2) :
    ((if d then z else -z)/c)=1 ∨ ((if d then z else -z)/c)=-1 := by
  have hs : ((if d then z else -z)/c)^2=1 := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,neg_div,neg_sq,div_pow]
    all_goals rw [hz]; exact div_self (pow_ne_zero 2 hc)
  exact sq_eq_one_iff.mp hs

end DesertOctavian.V148
