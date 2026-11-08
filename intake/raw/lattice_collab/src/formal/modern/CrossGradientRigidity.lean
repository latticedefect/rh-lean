import ProfilePolynomials
import ClockMaximum
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.EuclideanDomain

/-! Exact algebraic separation of distinct complete-shell clock profiles. -/
noncomputable section
namespace DesertOctavian
open MvPolynomial

private theorem univariate_cross_values_of_wronskian_zero
    (P Q : Polynomial ℝ) (h : Polynomial.wronskian P Q = 0) (x y : ℝ) :
    P.eval x * Q.eval y = P.eval y * Q.eval x := by
  by_cases hQ : Q = 0
  · simp [hQ]
  let g := GCDMonoid.gcd P Q
  let A := P / g
  let B := Q / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hQ
  have hP : g * A = P := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)
  have hQB : g * B = Q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)
  have hcop : IsCoprime A B := isCoprime_div_gcd_div_gcd hQ
  have hw : Polynomial.wronskian (g*A) (g*B) = g^2 * Polynomial.wronskian A B := by
    simp only [Polynomial.wronskian, Polynomial.derivative_mul]
    ring
  rw [hP, hQB, h] at hw
  have hw0 : Polynomial.wronskian A B = 0 :=
    (mul_eq_zero.mp hw.symm).resolve_left (pow_ne_zero 2 hg)
  obtain ⟨hA, hB⟩ := hcop.wronskian_eq_zero_iff.mp hw0
  have hAC := Polynomial.eq_C_of_derivative_eq_zero hA
  have hBC := Polynomial.eq_C_of_derivative_eq_zero hB
  rw [← hP, ← hQB, hAC, hBC]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Restrict an actual multivariate polynomial to the affine line from `a` to `b`. -/
def clockLinePolynomial (P : ClockPolyR) (a b : VecR) : Polynomial ℝ :=
  eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (b i - a i)*Polynomial.X) P

private theorem clockLinePolynomial_C (r : ℝ) (a b : VecR) :
    clockLinePolynomial (C r) a b = Polynomial.C r := by
  simp [clockLinePolynomial]

private theorem clockLinePolynomial_add (P Q : ClockPolyR) (a b : VecR) :
    clockLinePolynomial (P+Q) a b = clockLinePolynomial P a b + clockLinePolynomial Q a b := by
  simp [clockLinePolynomial]

private theorem clockLinePolynomial_mul (P Q : ClockPolyR) (a b : VecR) :
    clockLinePolynomial (P*Q) a b = clockLinePolynomial P a b * clockLinePolynomial Q a b := by
  simp [clockLinePolynomial]

private theorem clockLinePolynomial_X (i : Fin 8) (a b : VecR) :
    clockLinePolynomial (X i) a b =
      Polynomial.C (a i) + Polynomial.C (b i - a i)*Polynomial.X := by
  simp [clockLinePolynomial]

theorem clockLinePolynomial_derivative (P : ClockPolyR) (a b : VecR) :
    (clockLinePolynomial P a b).derivative =
      ∑ i : Fin 8, Polynomial.C (b i - a i)*clockLinePolynomial (pderiv i P) a b := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [clockLinePolynomial]
  | add P Q hP hQ =>
    simp only [clockLinePolynomial_add, hP, hQ,
      map_add, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have hs : (∑ i : Fin 8, Polynomial.C (b i-a i) *
        (clockLinePolynomial P a b * clockLinePolynomial (if j = i then 1 else 0) a b)) =
        clockLinePolynomial P a b * Polynomial.C (b j-a j) := by
      classical
      rw [Finset.sum_eq_single j]
      · simp [clockLinePolynomial, mul_comm]
      · intro i _ hij
        simp [Ne.symm hij, clockLinePolynomial]
      · simp
    have hm : (∑ i : Fin 8, Polynomial.C (b i-a i) *
        ((Polynomial.C (a j) + Polynomial.C (b j-a j)*Polynomial.X) *
          clockLinePolynomial (pderiv i P) a b)) =
        (∑ i : Fin 8, Polynomial.C (b i-a i)*clockLinePolynomial (pderiv i P) a b) *
          (Polynomial.C (a j) + Polynomial.C (b j-a j)*Polynomial.X) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [clockLinePolynomial_mul, clockLinePolynomial_X, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_mul, zero_add, mul_one, hP, Derivation.leibniz, smul_eq_mul,
      clockLinePolynomial_add, clockLinePolynomial_mul, pderiv_X, Pi.single_apply]
    conv_rhs => simp only [mul_add, Finset.sum_add_distrib]
    rw [hs, hm]
    ring


theorem clockLinePolynomial_eval (P : ClockPolyR) (a b : VecR) (t : ℝ) :
    (clockLinePolynomial P a b).eval t = eval (fun i => a i+(b i-a i)*t) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [clockLinePolynomial]
  | add P Q hP hQ =>
    rw [clockLinePolynomial_add, Polynomial.eval_add, eval_add, hP, hQ]
  | mul_X P j hP =>
    rw [clockLinePolynomial_mul, clockLinePolynomial_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, eval_mul, eval_X, hP]

/-- Vanishing of every cross derivative implies constant cross-values globally. -/
theorem polynomial_cross_values_of_crossGradient_zero (P Q : ClockPolyR)
    (h : ∀ i : Fin 8, Q*pderiv i P-P*pderiv i Q=0) (a b : VecR) :
    eval a P * eval b Q = eval b P * eval a Q := by
  have hw : Polynomial.wronskian (clockLinePolynomial P a b)
      (clockLinePolynomial Q a b) = 0 := by
    unfold Polynomial.wronskian
    rw [clockLinePolynomial_derivative, clockLinePolynomial_derivative]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have he := congrArg (fun R : ClockPolyR => clockLinePolynomial R a b) (h i)
    simp only [clockLinePolynomial, eval₂_sub, eval₂_mul, eval₂_zero] at he
    change clockLinePolynomial Q a b * clockLinePolynomial (pderiv i P) a b -
      clockLinePolynomial P a b * clockLinePolynomial (pderiv i Q) a b = 0 at he
    linear_combination -(Polynomial.C (b i-a i))*he
  have hval := univariate_cross_values_of_wronskian_zero
    (clockLinePolynomial P a b) (clockLinePolynomial Q a b) hw 0 1
  simpa only [clockLinePolynomial_eval, mul_zero, add_zero, mul_one, add_sub_cancel] using hval


theorem normalizedClockPolynomial_eval_sphereProfile {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (y : ClockSphere) :
    eval (unweigh y) (normalizedClockPolynomial n k) =
      sphereRotationProfile (clockRotation (physicalVec k) (physicalVec_norm_pos hn hk)) y := by
  rw [normalizedClockPolynomial_eval_physical hn hk]
  change fieldNormPoly (leftRotate (physicalVec k) (unweigh y)) =
    fieldNormPoly (unweigh (clockRotation (physicalVec k) (physicalVec_norm_pos hn hk) y))
  rw [unweigh_clockRotation]

/-- On actual complete shells, cross-gradient vanishing is exactly profile collision. -/
theorem clockCrossGradient_zero_iff_collision {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) :
    (∀ i : Fin 8, clockCrossGradient n k l i = 0) ↔ clockCollision k l := by
  constructor
  · intro h
    let R := clockRotation (physicalVec k) (physicalVec_norm_pos hn hk)
    let S := clockRotation (physicalVec l) (physicalVec_norm_pos hn hl)
    let z : ClockSphere := sphereRotation S.symm sphereOne
    have hz : eval (unweigh z) (normalizedClockPolynomial n l) = 1 := by
      rw [normalizedClockPolynomial_eval_sphereProfile hn hl]
      exact (sphereRotationProfile_maximum S).2
    let c := eval (unweigh z) (normalizedClockPolynomial n k)
    have hprop : ∀ y : ClockSphere, sphereRotationProfile R y = c*sphereRotationProfile S y := by
      intro y
      have he := polynomial_cross_values_of_crossGradient_zero
        (normalizedClockPolynomial n k) (normalizedClockPolynomial n l) h (unweigh z) (unweigh y)
      rw [hz, mul_one, normalizedClockPolynomial_eval_sphereProfile hn hk y,
        normalizedClockPolynomial_eval_sphereProfile hn hl y] at he
      exact he.symm
    have heq := (sphereRotationProfile_scalar_rigidity R S c hprop).2
    exact (clockCollision_iff_physicalSphereProfiles hn hk hl).mpr heq
  · intro h i
    have heq := (normalizedClockPolynomial_eq_iff_collision hn k l).mpr h
    simp only [clockCrossGradient, heq, sub_self]

/-- Distinct actual shell profiles have a quantitatively separated cross-gradient coefficient. -/
theorem clock_noncollision_coefficient_separation {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (hkl : ¬clockCollision k l) :
    ∃ (i : Fin 8) (d : Fin 8 →₀ ℕ),
      (12 ^ 16 * (n : ℝ) ^ 8)⁻¹ ≤ |coeff d (clockCrossGradient n k l i)| := by
  have hnot : ¬∀ i : Fin 8, clockCrossGradient n k l i = 0 := by
    intro h
    exact hkl ((clockCrossGradient_zero_iff_collision hn hk hl).mp h)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  obtain ⟨d, hd⟩ := clockCrossGradient_nonzero_coeff_gap hn k l i hi
  exact ⟨i, d, hd⟩

#print axioms DesertOctavian.clockLinePolynomial_derivative
#print axioms DesertOctavian.polynomial_cross_values_of_crossGradient_zero
#print axioms DesertOctavian.clockCrossGradient_zero_iff_collision
#print axioms DesertOctavian.clock_noncollision_coefficient_separation
end DesertOctavian
