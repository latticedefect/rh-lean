import ActualStereographic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Quantitative coefficient control for the actual stereographic numerators.
The estimates below are algebraic; no sphere-measure estimate is assumed. -/
noncomputable section
open scoped BigOperators
namespace DesertOctavian
open MvPolynomial

/-- Signed charts differ by the antipodal map in all eight coordinates. -/
theorem stereoCoordinates_neg (w : Fin 7 → ℝ) :
    stereoCoordinates (-1) w = fun i => -stereoCoordinates 1 w i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [stereoCoordinates, Fin.cons_zero, Fin.cons_succ] <;> ring

theorem stereoNumerator_neg_fifteen {P : ClockPolyR} (hP : P.IsHomogeneous 15) :
    stereoNumerator P (-1) = -stereoNumerator P 1 := by
  apply MvPolynomial.funext
  intro w
  rw [eval_neg, stereoNumerator_eval hP, stereoNumerator_eval hP,
    stereoCoordinates_neg, homogeneous_eval_neg_fifteen P hP]
  ring

private theorem homogeneous_fifteen_zero_of_sphere_zero {P : ClockPolyR}
    (hP : P.IsHomogeneous 15)
    (hS : ∀ y : ClockSphere, eval (fun i => y.val i) P = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  let u : ClockEuclidean := WithLp.toLp 2 v
  by_cases hu : u = 0
  · have hv : v = 0 := by
      funext i
      exact congrArg (fun z : ClockEuclidean => z i) hu
    have h := homogeneous_eval_scale hP (0:ℝ) v
    simpa [hv] using h
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hy : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg u),
        inv_mul_cancel₀ hn]
    let y : ClockSphere := ⟨(‖u‖⁻¹ : ℝ) • u, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩
    have hz := hS y
    have hscale := homogeneous_eval_scale hP (‖u‖⁻¹ : ℝ) v
    have hs : eval (fun i => y.val i) P = ‖u‖⁻¹ ^ 15 * eval v P := hscale
    rw [hs] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (inv_ne_zero hn))

/-- Injectivity uses the actual sphere coverage, not an assumed norm comparison. -/
theorem stereoNumerator_fifteen_eq_zero {P : ClockPolyR} (hP : P.IsHomogeneous 15)
    (hN : stereoNumerator P 1 = 0) : P = 0 := by
  apply homogeneous_fifteen_zero_of_sphere_zero hP
  intro y
  have hm : stereoNumerator P (-1) = 0 := by rw [stereoNumerator_neg_fifteen hP, hN, neg_zero]
  rcases stereoSphere_covered_by_two_hemispheres y with ⟨w, _, hw⟩ | ⟨w, _, hw⟩
  · have h := stereoNumerator_eval hP 1 w
    rw [hN, map_zero] at h
    have hz : eval (stereoCoordinates 1 w) P = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (ne_of_gt (stereoDenominator_pos w)))
    exact (congrArg (fun v : ClockEuclidean => eval (fun i => v i) P) hw).symm.trans hz
  · have h := stereoNumerator_eval hP (-1) w
    rw [hm, map_zero] at h
    have hz : eval (stereoCoordinates (-1) w) P = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (ne_of_gt (stereoDenominator_pos w)))
    exact (congrArg (fun v : ClockEuclidean => eval (fun i => v i) P) hw).symm.trans hz

abbrev HomogeneousClockFifteen := homogeneousSubmodule (Fin 8) ℝ 15

def stereoFifteenLinear : HomogeneousClockFifteen →ₗ[ℝ] ChartPoly :=
  (MvPolynomial.aeval (stereoSubstitution 1)).toLinearMap.comp
    (homogeneousSubmodule (Fin 8) ℝ 15).subtype

theorem stereoFifteenLinear_apply (P : HomogeneousClockFifteen) :
    stereoFifteenLinear P = stereoNumerator P.val 1 := rfl

theorem stereoFifteenLinear_injective : Function.Injective stereoFifteenLinear := by
  intro P Q h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply stereoNumerator_fifteen_eq_zero (P.property.sub Q.property)
  change stereoFifteenLinear (P-Q) = 0
  rw [map_sub, h, sub_self]

/-- A linear algebraic left inverse on homogeneous degree15 polynomials. Its
existence is proved from injectivity; no operator estimate is assumed. -/
def stereoFifteenReconstruction : ChartPoly →ₗ[ℝ] ClockPolyR :=
  (homogeneousSubmodule (Fin 8) ℝ 15).subtype.comp stereoFifteenLinear.leftInverse

theorem stereoFifteenReconstruction_leftInverse (P : ClockPolyR)
    (hP : P.IsHomogeneous 15) :
    stereoFifteenReconstruction (stereoNumerator P 1) = P := by
  have h := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr stereoFifteenLinear_injective)
    (⟨P, hP⟩ : HomogeneousClockFifteen)
  exact congrArg (fun x : HomogeneousClockFifteen => x.val) h

/-- All monomials with each of seven exponents at most 30. This fixed finite
set contains every possible degree≤30 chart support. -/
def chartExponentBox : Finset (Fin 7 →₀ ℕ) :=
  Finset.univ.image (fun f : Fin 7 → Fin 31 =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))

theorem mem_chartExponentBox (d : Fin 7 →₀ ℕ) (hd : ∀ i, d i ≤ 30) :
    d ∈ chartExponentBox := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun i => ⟨d i, by have := hd i; omega⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

theorem support_subset_chartExponentBox (P : ChartPoly) (hP : P.totalDegree ≤ 30) :
    P.support ⊆ chartExponentBox := by
  classical
  intro d hd
  apply mem_chartExponentBox
  intro i
  have hsum := (le_totalDegree hd).trans hP
  have hdi : d i ≤ d.sum (fun _ e => e) := by
    by_cases hi : i ∈ d.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  exact hdi.trans hsum

/-- Finite coefficient mass; used only to bound the finitely many images of
chart monomials under the fixed reconstruction map. -/
def clockCoefficientMass (P : ClockPolyR) : ℝ := ∑ d ∈ P.support, |coeff d P|

theorem clockCoefficientMass_nonneg (P : ClockPolyR) : 0 ≤ clockCoefficientMass P :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem coeff_abs_le_clockCoefficientMass (P : ClockPolyR) (d : Fin 8 →₀ ℕ) :
    |coeff d P| ≤ clockCoefficientMass P := by
  classical
  by_cases hd : d ∈ P.support
  · unfold clockCoefficientMass
    exact Finset.single_le_sum (fun m _ => abs_nonneg (coeff m P)) hd
  · rw [notMem_support_iff.mp hd, abs_zero]
    exact clockCoefficientMass_nonneg P

def stereoReconstructionMass : ℝ :=
  ∑ e ∈ chartExponentBox,
    clockCoefficientMass (stereoFifteenReconstruction (monomial e 1))

theorem stereoReconstructionMass_nonneg : 0 ≤ stereoReconstructionMass :=
  Finset.sum_nonneg (fun _ _ => clockCoefficientMass_nonneg _)

/-- Every source coefficient is bounded by a fixed finite sum times a uniform
bound for the degree≤30 chart coefficients. -/
theorem stereoReconstruction_coeff_le (P : ChartPoly) (hP : P.totalDegree ≤ 30)
    (b : ℝ) (hb : 0 ≤ b)
    (hcoeff : ∀ e ∈ chartExponentBox, |coeff e P| ≤ b) (d : Fin 8 →₀ ℕ) :
    |coeff d (stereoFifteenReconstruction P)| ≤ b * stereoReconstructionMass := by
  classical
  have heq : coeff d (stereoFifteenReconstruction P) =
      ∑ e ∈ P.support, coeff e P *
        coeff d (stereoFifteenReconstruction (monomial e 1)) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, coeff_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hm : (monomial e (coeff e P) : ChartPoly) = coeff e P • monomial e 1 := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, coeff_smul, smul_eq_mul]
  rw [heq]
  calc
    |∑ e ∈ P.support, coeff e P * coeff d (stereoFifteenReconstruction (monomial e 1))| ≤
        ∑ e ∈ P.support, |coeff e P * coeff d (stereoFifteenReconstruction (monomial e 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ P.support, b *
        clockCoefficientMass (stereoFifteenReconstruction (monomial e 1)) := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul (hcoeff e (support_subset_chartExponentBox P hP he))
        (coeff_abs_le_clockCoefficientMass _ d) (abs_nonneg _) hb
    _ ≤ ∑ e ∈ chartExponentBox, b *
        clockCoefficientMass (stereoFifteenReconstruction (monomial e 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (support_subset_chartExponentBox P hP)
      intro e he hn
      exact mul_nonneg hb (clockCoefficientMass_nonneg _)
    _ = b * stereoReconstructionMass := by rw [stereoReconstructionMass, Finset.mul_sum]

/-- Quantitative consequence of the proved left inverse on the fixed degree
spaces. The constant is a finite sum independent of the input polynomial. -/
theorem stereoNumerator_coefficient_separation (P : ClockPolyR)
    (hP : P.IsHomogeneous 15) (δ : ℝ) (hδ : 0 < δ)
    (hcoeff : ∃ d, δ ≤ |coeff d P|) :
    ∃ e : Fin 7 →₀ ℕ, δ / (stereoReconstructionMass + 1) ≤
      |coeff e (stereoNumerator P 1)| := by
  classical
  by_contra h
  push_neg at h
  have hM : 0 < stereoReconstructionMass + 1 := by
    have := stereoReconstructionMass_nonneg
    linarith
  have hb : 0 < δ / (stereoReconstructionMass + 1) := div_pos hδ hM
  obtain ⟨d, hd⟩ := hcoeff
  have hbound := stereoReconstruction_coeff_le (stereoNumerator P 1)
    (stereoNumerator_degree_fifteen P hP 1)
    (δ / (stereoReconstructionMass + 1)) hb.le (fun e _ => (h e).le) d
  rw [stereoFifteenReconstruction_leftInverse P hP] at hbound
  have hid : δ / (stereoReconstructionMass + 1) * (stereoReconstructionMass + 1) = δ :=
    div_mul_cancel₀ δ (ne_of_gt hM)
  nlinarith

/-- Absolute constant for the actual chart-numerator gap. It depends only on
the fixed degree15 reconstruction and the already proved metric loss. -/
def chartCoefficientConstant : ℝ :=
  (6^16 * 12^16 : ℝ)⁻¹ / (stereoReconstructionMass + 1)

theorem chartCoefficientConstant_pos : 0 < chartCoefficientConstant := by
  have hM := stereoReconstructionMass_nonneg
  unfold chartCoefficientConstant
  positivity

/-- Every actual complete-shell noncollision has one component and one
numerator coefficient that retain the same absolute `n⁻⁸` gap on both signed
charts. There is no representative selection or sphere-measure premise. -/
theorem actual_chart_coefficient_separation {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (hkl : ¬ clockCollision k l) :
    ∃ i : Fin 8, ∃ e : Fin 7 →₀ ℕ, ∀ s : ℝ, s^2 = 1 →
      chartCoefficientConstant * (n : ℝ)⁻¹ ^ 8 ≤
        |coeff e (clockCrossGradientStereoNumerator n k l i s)| := by
  obtain ⟨i, d, hd⟩ := orthonormal_clock_noncollision_coefficient_separation hn hk hl hkl
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ : 0 < (6^16 * 12^16 : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ 8 := by positivity
  obtain ⟨e, he⟩ := stereoNumerator_coefficient_separation
    (orthonormalClockCrossGradient n k l i)
    (orthonormalClockCrossGradient_homogeneous n k l i)
    _ hδ ⟨d, hd⟩
  have hbase : chartCoefficientConstant * (n : ℝ)⁻¹ ^ 8 ≤
      |coeff e (stereoNumerator (orthonormalClockCrossGradient n k l i) 1)| := by
    convert he using 1
    unfold chartCoefficientConstant
    ring
  refine ⟨i, e, fun s hs => ?_⟩
  have hs' : s = 1 ∨ s = -1 := (sq_eq_one_iff).mp hs
  rcases hs' with rfl | rfl
  · exact hbase
  · simpa only [clockCrossGradientStereoNumerator,
      stereoNumerator_neg_fifteen (orthonormalClockCrossGradient_homogeneous n k l i),
      coeff_neg, abs_neg] using hbase

end DesertOctavian

#print axioms DesertOctavian.stereoCoordinates_neg
#print axioms DesertOctavian.stereoNumerator_neg_fifteen
#print axioms DesertOctavian.stereoNumerator_fifteen_eq_zero
#print axioms DesertOctavian.stereoFifteenLinear_injective
#print axioms DesertOctavian.stereoFifteenReconstruction_leftInverse
#print axioms DesertOctavian.support_subset_chartExponentBox
#print axioms DesertOctavian.stereoReconstruction_coeff_le
#print axioms DesertOctavian.stereoNumerator_coefficient_separation
#print axioms DesertOctavian.chartCoefficientConstant_pos
#print axioms DesertOctavian.actual_chart_coefficient_separation
