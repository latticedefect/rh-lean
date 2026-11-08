import CompositeDifferential

/-! Pointwise regularity of the actual composite phase. P and Q are exactly
V180's orthonormal composite and input polynomials, and C is V181's oriented
P*dQ-Q*dP vector. The ambient logarithmic derivative requires C ≠ 0. The
sphere statements are exact restrictions and ambient derivatives at sphere
points; no manifold derivative or almost-everywhere statement is asserted. -/
noncomputable section
namespace DesertOctavian.V185
open MvPolynomial

theorem orthonormalInputPolynomial_nonneg (v : ClockEuclidean) :
    0 ≤ euclideanPolynomial V180.orthonormalInputPolynomial v := by
  rw [euclideanPolynomial, V180.orthonormalInputPolynomial_eval]
  exact fieldNormPoly_nonneg _

theorem orthonormalCompositePolynomial_nonneg (b i j : VecR) (v : ClockEuclidean) :
    0 ≤ euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v := by
  rw [euclideanPolynomial, V180.orthonormalCompositePolynomial_eval]
  exact fieldNormPoly_nonneg _

theorem inputDifferential_eq_zero (v : ClockEuclidean)
    (hv : euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    euclideanPolynomialDifferential V180.orthonormalInputPolynomial v = 0 := by
  have hmin : IsLocalMin (euclideanPolynomial V180.orthonormalInputPolynomial) v :=
    Filter.Eventually.of_forall (fun w => by
      rw [hv]
      exact orthonormalInputPolynomial_nonneg w)
  exact hmin.hasFDerivAt_eq_zero (euclideanPolynomial_hasFDerivAt _ _)

theorem compositeDifferential_eq_zero (b i j : VecR) (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0) :
    euclideanPolynomialDifferential (V180.orthonormalCompositePolynomial b i j) v = 0 := by
  have hmin : IsLocalMin
      (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j)) v :=
    Filter.Eventually.of_forall (fun w => by
      rw [hv]
      exact orthonormalCompositePolynomial_nonneg b i j w)
  exact hmin.hasFDerivAt_eq_zero (euclideanPolynomial_hasFDerivAt _ _)

/-- A zero of either nonnegative profile forces the actual cross-gradient to vanish. -/
theorem compositeCrossGradientVector_zero_of_profile_zero (b i j : VecR)
    (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    V181.compositeCrossGradientVector b i j v = 0 := by
  ext r
  rw [V181.compositeCrossGradientVector_apply, V181.compositeCrossGradient_eval]
  rcases hv with hP | hQ
  · rw [hP, compositeDifferential_eq_zero b i j v hP]
    simp
  · rw [hQ, inputDifferential_eq_zero v hQ]
    simp

theorem compositeProfiles_pos_of_crossGradient_ne_zero (b i j : VecR)
    (v : ClockEuclidean) (hv : V181.compositeCrossGradientVector b i j v ≠ 0) :
    0 < euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ∧
      0 < euclideanPolynomial V180.orthonormalInputPolynomial v := by
  constructor
  · exact lt_of_le_of_ne (orthonormalCompositePolynomial_nonneg b i j v)
      (fun h => hv (compositeCrossGradientVector_zero_of_profile_zero b i j v
        (Or.inl h.symm)))
  · exact lt_of_le_of_ne (orthonormalInputPolynomial_nonneg v)
      (fun h => hv (compositeCrossGradientVector_zero_of_profile_zero b i j v
        (Or.inr h.symm)))

/-- Exact polynomial Euler cancellation, including identically zero profiles. -/
theorem compositeCrossGradient_radial_zero (b i j : VecR) :
    ∑ r : Fin 8, X r * V181.compositeCrossGradient b i j r = 0 := by
  have hP := (V180.orthonormalCompositePolynomial_homogeneous b i j).sum_X_mul_pderiv
  have hQ := V180.orthonormalInputPolynomial_homogeneous.sum_X_mul_pderiv
  calc
    (∑ r : Fin 8, X r * V181.compositeCrossGradient b i j r) =
        V180.orthonormalCompositePolynomial b i j *
          (∑ r : Fin 8, X r * pderiv r V180.orthonormalInputPolynomial) -
        V180.orthonormalInputPolynomial *
          (∑ r : Fin 8, X r * pderiv r (V180.orthonormalCompositePolynomial b i j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      unfold V181.compositeCrossGradient
      ring
    _ = 0 := by rw [hP, hQ]; simp only [nsmul_eq_mul]; ring

theorem compositeCrossGradient_inner_radial (b i j : VecR) (v : ClockEuclidean) :
    inner ℝ v (V181.compositeCrossGradientVector b i j v) = 0 := by
  have h := congrArg (eval (fun r => v r)) (compositeCrossGradient_radial_zero b i j)
  simpa only [eval_sum, eval_mul, eval_X, eval_zero, PiLp.inner_apply,
    V181.compositeCrossGradientVector_apply, RCLike.inner_apply,
    conj_trivial, mul_comm] using h

/-- V181's ambient phase derivative, with its nonzero profile premises discharged. -/
theorem physicalCompositePhase_hasFDerivAt_of_crossGradient_ne_zero
    (b i j : VecR) (v : ClockEuclidean)
    (hv : V181.compositeCrossGradientVector b i j v ≠ 0) :
    HasFDerivAt (fun w : ClockEuclidean => V179.physicalCompositePhase b i j (unweigh w))
      ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomial V180.orthonormalInputPolynomial v)⁻¹ •
        innerSL ℝ (V181.compositeCrossGradientVector b i j v)) v := by
  obtain ⟨hP, hQ⟩ := compositeProfiles_pos_of_crossGradient_ne_zero b i j v hv
  exact V181.physicalCompositePhase_hasFDerivAt_inner b i j v hQ.ne' hP.ne'

/-- The representing vector is orthogonal to the radius. This algebraic identity
holds everywhere; its interpretation as a phase derivative uses the preceding premise. -/
theorem physicalCompositePhase_vector_inner_radial (b i j : VecR) (v : ClockEuclidean) :
    inner ℝ v
      ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomial V180.orthonormalInputPolynomial v)⁻¹ •
        V181.compositeCrossGradientVector b i j v) = 0 := by
  rw [inner_smul_right, compositeCrossGradient_inner_radial, mul_zero]

/-- Exact all-shell profile restriction, preserving physical k/12 and map order. -/
theorem compositeProfiles_nonneg_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere) :
    0 ≤ sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ∧
      0 ≤ sphereFieldNorm y := by
  have hP := orthonormalCompositePolynomial_nonneg
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y
  have hQ := orthonormalInputPolynomial_nonneg y
  simpa only [euclideanPolynomial, V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using And.intro hP hQ

theorem compositeCrossGradientVector_zero_of_sphere_profile_zero (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere)
    (hy : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) = 0 ∨
      sphereFieldNorm y = 0) :
    V181.compositeCrossGradientVector (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) y = 0 := by
  apply compositeCrossGradientVector_zero_of_profile_zero
  simpa only [euclideanPolynomial, V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using hy

theorem compositeProfiles_pos_sphere_of_crossGradient_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere)
    (hy : V181.compositeCrossGradientVector (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) y ≠ 0) :
    0 < sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ∧
      0 < sphereFieldNorm y := by
  have h := compositeProfiles_pos_of_crossGradient_ne_zero
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y hy
  simpa only [euclideanPolynomial, V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using h

/-- Ambient derivative at each actual sphere point where the actual C is nonzero.
The displayed denominator uses exactly the two original sphere profiles. -/
theorem physicalCompositePhase_hasFDerivAt_sphere_of_crossGradient_ne_zero
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere)
    (hy : V181.compositeCrossGradientVector (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) y ≠ 0) :
    HasFDerivAt (fun w : ClockEuclidean => V179.physicalCompositePhase
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (unweigh w))
      ((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y)⁻¹ • innerSL ℝ (V181.compositeCrossGradientVector
          (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y)) (y : ClockEuclidean) := by
  have h := physicalCompositePhase_hasFDerivAt_of_crossGradient_ne_zero
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y hy
  simpa only [euclideanPolynomial, V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using h

theorem physicalCompositePhase_vector_inner_radial_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere) :
    inner ℝ (y : ClockEuclidean)
      ((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y)⁻¹ • V181.compositeCrossGradientVector
          (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y) = 0 := by
  have h := physicalCompositePhase_vector_inner_radial
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y
  simpa only [euclideanPolynomial, V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using h

end DesertOctavian.V185
