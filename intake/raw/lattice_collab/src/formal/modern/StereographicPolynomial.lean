import ProfilePolynomials
import SphereMeasure

/-! Exact stereographic algebra on the existing Euclidean clock sphere.
This module does not assert a sphere-measure or oscillatory estimate. -/
noncomputable section
namespace DesertOctavian
open MvPolynomial

abbrev ChartPoly := MvPolynomial (Fin 7) ℝ

def stereoRadiusSq (w : Fin 7 → ℝ) : ℝ := ∑ j, (w j)^2
def stereoDenominator (w : Fin 7 → ℝ) : ℝ := 1 + stereoRadiusSq w
def stereoCoordinates (s : ℝ) (w : Fin 7 → ℝ) : Fin 8 → ℝ :=
  Fin.cons (s * (1 - stereoRadiusSq w) / stereoDenominator w)
    (fun j => 2 * s * w j / stereoDenominator w)
def stereoPoint (s : ℝ) (w : Fin 7 → ℝ) : ClockEuclidean :=
  WithLp.toLp 2 (stereoCoordinates s w)

theorem stereoDenominator_pos (w : Fin 7 → ℝ) : 0 < stereoDenominator w := by
  have h : 0 ≤ stereoRadiusSq w := Finset.sum_nonneg (fun j _ => sq_nonneg (w j))
  unfold stereoDenominator
  linarith

def stereoRadiusPolynomial : ChartPoly := ∑ j : Fin 7, X j ^ 2
def stereoSubstitution (s : ℝ) : Fin 8 → ChartPoly :=
  Fin.cons (C s * (1 - stereoRadiusPolynomial)) (fun j => C (2 * s) * X j)
def stereoNumerator (P : ClockPolyR) (s : ℝ) : ChartPoly :=
  eval₂ C (stereoSubstitution s) P

theorem homogeneous_eval_scale {P : ClockPolyR} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : ℝ) (v : Fin 8 → ℝ) :
    eval (fun i => a * v i) P = a^d * eval v P := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hd : ∑ i : Fin 8, e i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
      hP (mem_support_iff.mp he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem stereoSubstitution_eval (s : ℝ) (w : Fin 7 → ℝ) (i : Fin 8) :
    eval w (stereoSubstitution s i) =
      stereoDenominator w * stereoCoordinates s w i := by
  have hD := ne_of_gt (stereoDenominator_pos w)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [stereoSubstitution, stereoCoordinates, Fin.cons_zero, eval_mul,
      eval_C, eval_sub, map_one, stereoRadiusPolynomial, map_sum, eval_pow, eval_X]
    change s * (1 - stereoRadiusSq w) =
      stereoDenominator w * (s * (1 - stereoRadiusSq w) / stereoDenominator w)
    field_simp
  · simp only [stereoSubstitution, stereoCoordinates, Fin.cons_succ, eval_mul, eval_C,
      eval_X]
    field_simp

theorem stereoNumerator_eval {P : ClockPolyR} {d : ℕ}
    (hP : P.IsHomogeneous d) (s : ℝ) (w : Fin 7 → ℝ) :
    eval w (stereoNumerator P s) =
      stereoDenominator w ^ d * eval (stereoCoordinates s w) P := by
  unfold stereoNumerator
  rw [eval_eval₂]
  have hc : (eval w).comp C = RingHom.id ℝ := by ext; simp
  rw [hc]
  simp only [stereoSubstitution_eval]
  exact homogeneous_eval_scale hP _ _

theorem stereoSubstitution_totalDegree (s : ℝ) (i : Fin 8) :
    (stereoSubstitution s i).totalDegree ≤ 2 := by
  have hr : stereoRadiusPolynomial.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro j _
    simp
  refine Fin.cases ?_ (fun j => ?_) i
  · change (C s * (1 - stereoRadiusPolynomial)).totalDegree ≤ 2
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add]
    have h := totalDegree_add (1 : ChartPoly) (-stereoRadiusPolynomial)
    simp only [totalDegree_one, totalDegree_neg, Nat.zero_max] at h
    simpa only [sub_eq_add_neg] using h.trans hr
  · change (C (2*s) * X j : ChartPoly).totalDegree ≤ 2
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, totalDegree_X]
    omega

theorem stereoNumerator_totalDegree {P : ClockPolyR} {d : ℕ}
    (hP : P.IsHomogeneous d) (s : ℝ) :
    (stereoNumerator P s).totalDegree ≤ 2*d := by
  classical
  rw [stereoNumerator, eval₂_eq']
  apply totalDegree_finsetSum_le
  intro e he
  have hd : ∑ i : Fin 8, e i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
      hP (mem_support_iff.mp he)
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ i : Fin 8, 2 * e i := by
      apply Finset.sum_le_sum
      intro i _
      apply (totalDegree_pow _ _).trans
      simpa only [Nat.mul_comm] using
        Nat.mul_le_mul_right (e i) (stereoSubstitution_totalDegree s i)
    _ = 2*d := by rw [← Finset.mul_sum, hd]

theorem stereoCoordinates_sq_sum (s : ℝ) (hs : s^2 = 1) (w : Fin 7 → ℝ) :
    ∑ i : Fin 8, (stereoCoordinates s w i)^2 = 1 := by
  have hD := ne_of_gt (stereoDenominator_pos w)
  rw [Fin.sum_univ_succ]
  simp only [stereoCoordinates, Fin.cons_zero, Fin.cons_succ, div_pow, mul_pow]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  change s^2 * (1-stereoRadiusSq w)^2 / stereoDenominator w^2 +
    (2^2*s^2*stereoRadiusSq w) / stereoDenominator w^2 = 1
  rw [hs]
  unfold stereoDenominator at *
  field_simp
  ring

theorem stereoPoint_mem_sphere (s : ℝ) (hs : s^2 = 1) (w : Fin 7 → ℝ) :
    stereoPoint s w ∈ Metric.sphere (0 : ClockEuclidean) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [stereoPoint, Real.norm_eq_abs, sq_abs, one_pow] using
    stereoCoordinates_sq_sum s hs w

def stereoSpherePoint (s : ℝ) (hs : s^2 = 1) (w : Fin 7 → ℝ) : ClockSphere :=
  ⟨stereoPoint s w, stereoPoint_mem_sphere s hs w⟩

theorem stereoNumerator_eval_sphere {P : ClockPolyR} {d : ℕ}
    (hP : P.IsHomogeneous d) (s : ℝ) (hs : s^2 = 1) (w : Fin 7 → ℝ) :
    eval w (stereoNumerator P s) = stereoDenominator w ^ d *
      eval (fun i => (stereoSpherePoint s hs w).val i) P :=
  stereoNumerator_eval hP s w

theorem stereoNumerator_degree_fifteen (P : ClockPolyR)
    (hP : P.IsHomogeneous 15) (s : ℝ) :
    (stereoNumerator P s).totalDegree ≤ 30 :=
  stereoNumerator_totalDegree hP s

theorem homogeneous_eval_neg_fifteen (P : ClockPolyR)
    (hP : P.IsHomogeneous 15) (v : Fin 8 → ℝ) :
    eval (fun i => -v i) P = -eval v P := by
  simpa only [neg_one_mul, show (-1 : ℝ)^15 = -1 by norm_num] using
    homogeneous_eval_scale hP (-1) v

theorem clockSphere_coordinate_squares (y : ClockSphere) :
    ∑ i : Fin 8, (y.val i)^2 = 1 := by
  have hn : ‖y.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using y.property
  have h := EuclideanSpace.norm_sq_eq y.val
  simpa only [hn, one_pow, Real.norm_eq_abs, sq_abs] using h.symm

def stereoInverse (s : ℝ) (y : ClockSphere) : Fin 7 → ℝ :=
  fun j => s * y.val j.succ / (1 + s*y.val 0)

theorem stereoInverse_radiusSq (s : ℝ) (hs : s^2 = 1)
    (y : ClockSphere) (hy : 0 ≤ s*y.val 0) :
    stereoRadiusSq (stereoInverse s y) = (1-s*y.val 0)/(1+s*y.val 0) := by
  have hq : 1+s*y.val 0 ≠ 0 := ne_of_gt (by linarith : 0 < 1+s*y.val 0)
  have hn := clockSphere_coordinate_squares y
  rw [Fin.sum_univ_succ] at hn
  unfold stereoRadiusSq stereoInverse
  simp only [div_pow, mul_pow]
  rw [← Finset.sum_div, ← Finset.mul_sum, hs, one_mul]
  apply (div_eq_div_iff (pow_ne_zero 2 hq) hq).mpr
  have he : (∑ j : Fin 7, (y.val j.succ)^2) = 1-(s*y.val 0)^2 := by
    rw [mul_pow, hs, one_mul]
    linarith
  rw [he]
  ring

theorem stereoInverse_radiusSq_le_one (s : ℝ) (hs : s^2 = 1)
    (y : ClockSphere) (hy : 0 ≤ s*y.val 0) :
    stereoRadiusSq (stereoInverse s y) ≤ 1 := by
  rw [stereoInverse_radiusSq s hs y hy]
  apply (div_le_one (by linarith : 0 < 1+s*y.val 0)).mpr
  linarith

theorem stereoInverse_denominator (s : ℝ) (hs : s^2 = 1)
    (y : ClockSphere) (hy : 0 ≤ s*y.val 0) :
    stereoDenominator (stereoInverse s y) = 2/(1+s*y.val 0) := by
  have hq : 1+s*y.val 0 ≠ 0 := ne_of_gt (by linarith : 0 < 1+s*y.val 0)
  rw [stereoDenominator, stereoInverse_radiusSq s hs y hy]
  field_simp
  ring

theorem stereoPoint_inverse (s : ℝ) (hs : s^2 = 1)
    (y : ClockSphere) (hy : 0 ≤ s*y.val 0) :
    stereoPoint s (stereoInverse s y) = y.val := by
  have hq : 1+s*y.val 0 ≠ 0 := ne_of_gt (by linarith : 0 < 1+s*y.val 0)
  ext i
  change stereoCoordinates s (stereoInverse s y) i = y.val i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [stereoCoordinates, Fin.cons_zero,
      stereoInverse_radiusSq s hs y hy, stereoInverse_denominator s hs y hy]
    field_simp
    calc
      _ = 2*s^2*y.val 0 := by ring
      _ = _ := by rw [hs]; ring
  · simp only [stereoCoordinates, Fin.cons_succ,
      stereoInverse_denominator s hs y hy, stereoInverse]
    field_simp
    rw [hs, one_mul]

theorem stereoInverse_coordinate_le_one (s : ℝ) (hs : s^2 = 1)
    (y : ClockSphere) (hy : 0 ≤ s*y.val 0) (j : Fin 7) :
    |stereoInverse s y j| ≤ 1 := by
  have hsum := stereoInverse_radiusSq_le_one s hs y hy
  have hj : (stereoInverse s y j)^2 ≤ stereoRadiusSq (stereoInverse s y) :=
    Finset.single_le_sum (fun i _ => sq_nonneg (stereoInverse s y i))
      (Finset.mem_univ j)
  exact (sq_le_one_iff_abs_le_one _).mp (hj.trans hsum)

theorem stereoSphere_covered_by_two_hemispheres (y : ClockSphere) :
    (∃ w : Fin 7 → ℝ, stereoRadiusSq w ≤ 1 ∧ stereoPoint 1 w = y.val) ∨
    (∃ w : Fin 7 → ℝ, stereoRadiusSq w ≤ 1 ∧ stereoPoint (-1) w = y.val) := by
  by_cases hy : 0 ≤ y.val 0
  · left
    have h : 0 ≤ (1:ℝ)*y.val 0 := by simpa using hy
    exact ⟨stereoInverse 1 y, stereoInverse_radiusSq_le_one 1 (by norm_num) y h,
      stereoPoint_inverse 1 (by norm_num) y h⟩
  · right
    have h : 0 ≤ (-1:ℝ)*y.val 0 := by
      have hh := le_of_lt (lt_of_not_ge hy)
      nlinarith
    exact ⟨stereoInverse (-1) y, stereoInverse_radiusSq_le_one (-1) (by norm_num) y h,
      stereoPoint_inverse (-1) (by norm_num) y h⟩

end DesertOctavian

#print axioms DesertOctavian.homogeneous_eval_scale
#print axioms DesertOctavian.stereoNumerator_eval
#print axioms DesertOctavian.stereoNumerator_totalDegree
#print axioms DesertOctavian.stereoPoint_mem_sphere
#print axioms DesertOctavian.stereoNumerator_eval_sphere
#print axioms DesertOctavian.stereoNumerator_degree_fifteen
#print axioms DesertOctavian.homogeneous_eval_neg_fifteen
#print axioms DesertOctavian.stereoInverse_radiusSq_le_one
#print axioms DesertOctavian.stereoPoint_inverse
#print axioms DesertOctavian.stereoInverse_coordinate_le_one
#print axioms DesertOctavian.stereoSphere_covered_by_two_hemispheres
