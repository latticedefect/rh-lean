import CompositePolynomial
import PolynomialDifferential

/-! The differential of V179's actual composite phase in orthonormal coordinates.
The oriented cross-gradient is P*dQ-Q*dP for V180's independent input Q and
normalized composite P. Polynomial identities include zero profiles. Only the
logarithmic derivative requires nonzero evaluated P and Q. Sphere results below
identify functions; they do not assert a tangent derivative or nonvanishing. -/
noncomputable section
namespace DesertOctavian.V181
open MvPolynomial

/-- Exact oriented polynomial covector in the orthonormal variables. -/
def compositeCrossGradient (b i j : VecR) (r : Fin 8) : ClockPolyR :=
  V180.orthonormalCompositePolynomial b i j * pderiv r V180.orthonormalInputPolynomial -
  V180.orthonormalInputPolynomial * pderiv r (V180.orthonormalCompositePolynomial b i j)

theorem compositeCrossGradient_homogeneous (b i j : VecR) (r : Fin 8) :
    (compositeCrossGradient b i j r).IsHomogeneous 15 :=
  ((V180.orthonormalCompositePolynomial_homogeneous b i j).mul
    V180.orthonormalInputPolynomial_homogeneous.pderiv).sub
    (V180.orthonormalInputPolynomial_homogeneous.mul
      (V180.orthonormalCompositePolynomial_homogeneous b i j).pderiv)

theorem compositeCrossGradient_totalDegree (b i j : VecR) (r : Fin 8) :
    (compositeCrossGradient b i j r).totalDegree ≤ 15 :=
  (compositeCrossGradient_homogeneous b i j r).totalDegree_le

theorem compositeCrossGradient_eval (b i j : VecR) (v : ClockEuclidean) (r : Fin 8) :
    eval (fun s => v s) (compositeCrossGradient b i j r) =
      euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomialDifferential V180.orthonormalInputPolynomial v
          (EuclideanSpace.single r 1) -
      euclideanPolynomial V180.orthonormalInputPolynomial v *
        euclideanPolynomialDifferential (V180.orthonormalCompositePolynomial b i j) v
          (EuclideanSpace.single r 1) := by
  simp only [compositeCrossGradient, eval_sub, eval_mul,
    euclideanPolynomialDifferential_single, euclideanPolynomial]

/-- Evaluation as a Euclidean vector, using the orthonormal metric. -/
def compositeCrossGradientVector (b i j : VecR) (v : ClockEuclidean) : ClockEuclidean :=
  WithLp.toLp 2 (fun r => eval (fun s => v s) (compositeCrossGradient b i j r))

@[simp] theorem compositeCrossGradientVector_apply (b i j : VecR)
    (v : ClockEuclidean) (r : Fin 8) :
    compositeCrossGradientVector b i j v r =
      eval (fun s => v s) (compositeCrossGradient b i j r) := rfl

/-- The same evaluated polynomial coefficients as a continuous linear covector. -/
def compositeCrossGradientCovector (b i j : VecR) (v : ClockEuclidean) :
    ClockEuclidean →L[ℝ] ℝ :=
  ∑ r : Fin 8, eval (fun s => v s) (compositeCrossGradient b i j r) • EuclideanSpace.proj r

theorem compositeCrossGradientCovector_apply (b i j : VecR) (v w : ClockEuclidean) :
    compositeCrossGradientCovector b i j v w =
      ∑ r : Fin 8, eval (fun s => v s) (compositeCrossGradient b i j r) * w r := by
  simp [compositeCrossGradientCovector]

theorem compositeCrossGradientCovector_eq (b i j : VecR) (v : ClockEuclidean) :
    compositeCrossGradientCovector b i j v =
      euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v •
        euclideanPolynomialDifferential V180.orthonormalInputPolynomial v -
      euclideanPolynomial V180.orthonormalInputPolynomial v •
        euclideanPolynomialDifferential (V180.orthonormalCompositePolynomial b i j) v := by
  ext w
  simp only [compositeCrossGradientCovector_apply, compositeCrossGradient,
    eval_sub, eval_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, euclideanPolynomialDifferential_apply, euclideanPolynomial,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem compositeCrossGradientCovector_eq_inner (b i j : VecR) (v : ClockEuclidean) :
    compositeCrossGradientCovector b i j v =
      innerSL ℝ (compositeCrossGradientVector b i j v) := by
  ext w
  simp only [compositeCrossGradientCovector_apply, innerSL_apply_apply,
    PiLp.inner_apply, compositeCrossGradientVector_apply, RCLike.inner_apply,
    conj_trivial]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

/-- Exact pullback of the existing total phase; valid also on zero strata. -/
theorem physicalCompositePhase_eq_polynomial (b i j : VecR) (v : ClockEuclidean) :
    V179.physicalCompositePhase b i j (unweigh v) =
      (1 / 8 : ℝ) * (Real.log (euclideanPolynomial V180.orthonormalInputPolynomial v) -
        Real.log (euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v)) := by
  rw [euclideanPolynomial, euclideanPolynomial, V180.orthonormalInputPolynomial_eval,
    V180.orthonormalCompositePolynomial_eval]
  unfold V179.physicalCompositePhase
  ring

/-- Frechet derivative of the actual composite phase, with C/(8*P*Q). -/
theorem physicalCompositePhase_hasFDerivAt (b i j : VecR) (v : ClockEuclidean)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial v ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ≠ 0) :
    HasFDerivAt (fun w : ClockEuclidean => V179.physicalCompositePhase b i j (unweigh w))
      ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomial V180.orthonormalInputPolynomial v)⁻¹ •
        compositeCrossGradientCovector b i j v) v := by
  have hf := funext (physicalCompositePhase_eq_polynomial b i j)
  rw [hf]
  have h := (((euclideanPolynomial_hasFDerivAt V180.orthonormalInputPolynomial v).log hQ).sub
    ((euclideanPolynomial_hasFDerivAt (V180.orthonormalCompositePolynomial b i j) v).log hP)).const_smul
      (1 / 8 : ℝ)
  convert h using 1
  ext w
  simp only [compositeCrossGradientCovector_eq, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul]
  field_simp

/-- Equivalent Euclidean-vector form of the same differential. -/
theorem physicalCompositePhase_hasFDerivAt_inner (b i j : VecR) (v : ClockEuclidean)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial v ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ≠ 0) :
    HasFDerivAt (fun w : ClockEuclidean => V179.physicalCompositePhase b i j (unweigh w))
      ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
        euclideanPolynomial V180.orthonormalInputPolynomial v)⁻¹ •
        innerSL ℝ (compositeCrossGradientVector b i j v)) v := by
  rw [← compositeCrossGradientCovector_eq_inner]
  exact physicalCompositePhase_hasFDerivAt b i j v hQ hP

/-- Exact restriction as a function on the actual sphere for every positive shell.
The physical k/12 parameters and return-after-outer order are unchanged. -/
theorem physicalCompositePhase_restrict_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    (fun y : ClockSphere => V179.physicalCompositePhase (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) (unweigh (y : ClockEuclidean))) =
      V179.compositePhase n hn m hm b i j := by
  funext y
  exact (V179.compositePhase_eq_physical n hn m hm b i j y).symm

end DesertOctavian.V181
