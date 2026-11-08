import SphereSublevel
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Analytic differentials of the existing Euclidean polynomial evaluations. -/
noncomputable section
open scoped BigOperators ContDiff Topology
open MvPolynomial
namespace DesertOctavian

def euclideanPolynomial (P : ClockPolyR) (v : ClockEuclidean) : ℝ :=
  eval (fun i => v i) P

def euclideanPolynomialDifferential (P : ClockPolyR) (v : ClockEuclidean) :
    ClockEuclidean →L[ℝ] ℝ :=
  ∑ i : Fin 8, eval (fun j => v j) (pderiv i P) • EuclideanSpace.proj i

@[simp] theorem euclideanPolynomial_C (r : ℝ) (v : ClockEuclidean) :
    euclideanPolynomial (C r) v = r := by simp [euclideanPolynomial]
@[simp] theorem euclideanPolynomial_X (i : Fin 8) (v : ClockEuclidean) :
    euclideanPolynomial (X i) v = v i := by simp [euclideanPolynomial]
@[simp] theorem euclideanPolynomial_add (P Q : ClockPolyR) (v : ClockEuclidean) :
    euclideanPolynomial (P+Q) v = euclideanPolynomial P v + euclideanPolynomial Q v := by
  simp [euclideanPolynomial]
@[simp] theorem euclideanPolynomial_mul (P Q : ClockPolyR) (v : ClockEuclidean) :
    euclideanPolynomial (P*Q) v = euclideanPolynomial P v * euclideanPolynomial Q v := by
  simp [euclideanPolynomial]

@[simp] theorem euclideanPolynomialDifferential_C (r : ℝ) (v : ClockEuclidean) :
    euclideanPolynomialDifferential (C r) v = 0 := by
  simp [euclideanPolynomialDifferential]

@[simp] theorem euclideanPolynomialDifferential_X (j : Fin 8) (v : ClockEuclidean) :
    euclideanPolynomialDifferential (X j) v = EuclideanSpace.proj j := by
  classical
  simp [euclideanPolynomialDifferential, pderiv_X, Pi.single_apply, apply_ite]

@[simp] theorem euclideanPolynomialDifferential_add (P Q : ClockPolyR) (v : ClockEuclidean) :
    euclideanPolynomialDifferential (P+Q) v =
      euclideanPolynomialDifferential P v + euclideanPolynomialDifferential Q v := by
  simp [euclideanPolynomialDifferential, add_smul, Finset.sum_add_distrib]

theorem euclideanPolynomialDifferential_mul (P Q : ClockPolyR) (v : ClockEuclidean) :
    euclideanPolynomialDifferential (P*Q) v =
      euclideanPolynomial P v • euclideanPolynomialDifferential Q v +
      euclideanPolynomial Q v • euclideanPolynomialDifferential P v := by
  simp only [euclideanPolynomialDifferential, pderiv_mul, eval_add, eval_mul,
    add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, euclideanPolynomial]
  conv_lhs => rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring

@[simp] theorem euclideanPolynomial_C_fun (r : ℝ) :
    euclideanPolynomial (C r) = fun _ => r := funext (euclideanPolynomial_C r)
@[simp] theorem euclideanPolynomial_X_fun (i : Fin 8) :
    euclideanPolynomial (X i) = (EuclideanSpace.proj (𝕜 := ℝ) i : ClockEuclidean → ℝ) :=
  funext (euclideanPolynomial_X i)
@[simp] theorem euclideanPolynomial_add_fun (P Q : ClockPolyR) :
    euclideanPolynomial (P+Q) = euclideanPolynomial P + euclideanPolynomial Q :=
  funext (euclideanPolynomial_add P Q)
@[simp] theorem euclideanPolynomial_mul_fun (P Q : ClockPolyR) :
    euclideanPolynomial (P*Q) = euclideanPolynomial P * euclideanPolynomial Q :=
  funext (euclideanPolynomial_mul P Q)

theorem euclideanPolynomial_hasFDerivAt (P : ClockPolyR) (v : ClockEuclidean) :
    HasFDerivAt (euclideanPolynomial P) (euclideanPolynomialDifferential P v) v := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [euclideanPolynomial_C_fun, euclideanPolynomialDifferential_C] using
      (hasFDerivAt_const (𝕜 := ℝ) r v)
  | add P Q hP hQ =>
    simpa only [euclideanPolynomial_add_fun, euclideanPolynomialDifferential_add] using hP.add hQ
  | mul_X P i hP =>
    have hi : HasFDerivAt (euclideanPolynomial (X i)) (EuclideanSpace.proj (𝕜 := ℝ) i) v := by
      rw [euclideanPolynomial_X_fun]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 8) i).hasFDerivAt
    simpa only [euclideanPolynomialDifferential_mul, euclideanPolynomialDifferential_X,
      euclideanPolynomial_mul_fun] using hP.mul hi

theorem euclideanPolynomial_contDiff (P : ClockPolyR) : ContDiff ℝ ∞ (euclideanPolynomial P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [euclideanPolynomial_C_fun] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ClockEuclidean => r))
  | add P Q hP hQ => simpa only [euclideanPolynomial_add_fun] using hP.add hQ
  | mul_X P i hP =>
    have hi : ContDiff ℝ ∞ (euclideanPolynomial (X i)) := by
      rw [euclideanPolynomial_X_fun]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 8) i).contDiff
    simpa only [euclideanPolynomial_mul_fun] using hP.mul hi

theorem euclideanPolynomialDifferential_apply (P : ClockPolyR) (v w : ClockEuclidean) :
    euclideanPolynomialDifferential P v w =
      ∑ i : Fin 8, eval (fun j => v j) (pderiv i P) * w i := by
  simp [euclideanPolynomialDifferential]

theorem euclideanPolynomialDifferential_single (P : ClockPolyR) (v : ClockEuclidean)
    (i : Fin 8) :
    euclideanPolynomialDifferential P v (EuclideanSpace.single i 1) =
      eval (fun j => v j) (pderiv i P) := by
  classical
  rw [euclideanPolynomialDifferential_apply]
  simp [EuclideanSpace.single_apply]

end DesertOctavian

#print axioms DesertOctavian.euclideanPolynomial_hasFDerivAt
#print axioms DesertOctavian.euclideanPolynomial_contDiff
#print axioms DesertOctavian.euclideanPolynomialDifferential_single
