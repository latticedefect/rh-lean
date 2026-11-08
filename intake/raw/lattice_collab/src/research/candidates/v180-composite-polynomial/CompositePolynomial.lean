import CompositePhase
import MetricPolynomialSeparation

/-! Polynomial realization of the actual input and literal normalized
return-after-outer profiles. No nonzero, unit, or shell assumptions enter the
generic realization. Positive shells enter only the exact sphere restrictions.
The local homogeneous helpers reproduce ProfilePolynomials' private algebraic
method; its public single-rotation polynomial is not substituted for this map. -/
noncomputable section
namespace DesertOctavian.V180
open MvPolynomial

/-- Original PB-coordinate columns of any real linear map. -/
def linearCoordinates (L : VecR →ₗ[ℝ] VecR) (j : Fin 8) : ClockPolyR :=
  ∑ r : Fin 8, C (L (V133.coordinateBasis r) j) * X r

theorem linearCoordinates_eval (L : VecR →ₗ[ℝ] VecR) (v : VecR) :
    (fun j => eval v (linearCoordinates L j)) = L v := by
  have hv := congrArg L (V133.coordinate_expansion v)
  simp only [map_sum, map_smul] at hv
  rw [← hv]
  funext j
  simp only [linearCoordinates, map_sum, map_mul, eval_C, eval_X,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

theorem linearCoordinates_homogeneous (L : VecR →ₗ[ℝ] VecR) (j : Fin 8) :
    (linearCoordinates L j).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro r _
  exact isHomogeneous_C_mul_X _ _

private theorem homogeneous_nat_mul {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin 8) R} {d : ℕ} (a : ℕ) (hp : p.IsHomogeneous d) :
    ((a : MvPolynomial (Fin 8) R) * p).IsHomogeneous d := by
  simpa only [map_natCast] using hp.C_mul (a : R)

private theorem normSq_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (normSq u).IsHomogeneous 2 := by
  have hp (i : Fin 8) : (u i ^ 2).IsHomogeneous 2 := (hu i).pow 2
  unfold normSq
  repeat' apply IsHomogeneous.add
  all_goals first | exact hp _ | exact homogeneous_nat_mul _ (hp _)

private theorem cm2_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (cm2 u).IsHomogeneous 2 := by
  have hp (a : ℕ) (i j : Fin 8) :
      ((a : MvPolynomial (Fin 8) R) * u i * u j).IsHomogeneous 2 := by
    simpa only [mul_assoc] using homogeneous_nat_mul a ((hu i).mul (hu j))
  unfold cm2
  repeat' apply IsHomogeneous.add
  all_goals exact hp _ _ _

private theorem cm3_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (cm3 u).IsHomogeneous 2 := by
  have hp (a : ℕ) (i j : Fin 8) :
      ((a : MvPolynomial (Fin 8) R) * u i * u j).IsHomogeneous 2 := by
    simpa only [mul_assoc] using homogeneous_nat_mul a ((hu i).mul (hu j))
  unfold cm3
  repeat' apply IsHomogeneous.add
  all_goals exact hp _ _ _

private theorem cm6_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (cm6 u).IsHomogeneous 2 := by
  have hp (a : ℕ) (i j : Fin 8) :
      ((a : MvPolynomial (Fin 8) R) * u i * u j).IsHomogeneous 2 := by
    simpa only [mul_assoc] using homogeneous_nat_mul a ((hu i).mul (hu j))
  unfold cm6
  repeat' apply IsHomogeneous.add
  all_goals exact hp _ _ _

theorem fieldNorm_polynomial_homogeneous {R : Type*} [CommRing R]
    (u : Fin 8 → MvPolynomial (Fin 8) R) (hu : ∀ i, (u i).IsHomogeneous 1) :
    (fieldNormPoly u).IsHomogeneous 8 := by
  have hn := normSq_polynomial_homogeneous u hu
  have hb := cm2_polynomial_homogeneous u hu
  have hc := cm3_polynomial_homogeneous u hu
  have hd := cm6_polynomial_homogeneous u hu
  simpa [fieldNormPoly, mul_assoc] using (((hn.pow 2).add (homogeneous_nat_mul 2 (hb.pow 2))).sub
    (homogeneous_nat_mul 3 (hc.pow 2)) |>.sub
    (homogeneous_nat_mul 6 (hd.pow 2)) |>.pow 2).sub
    (homogeneous_nat_mul 8 (((hn.mul hb).sub
      (homogeneous_nat_mul 3 (hc.mul hd))).pow 2))

/-- The input field norm, independently represented in the original variables. -/
def inputPolynomial : ClockPolyR := fieldNormPoly (fun r => X r)

/-- Field norm after V151's actual normalized composite linear map. -/
def compositePolynomial (b i j : VecR) : ClockPolyR :=
  fieldNormPoly (linearCoordinates (V151.collisionLinear b i j))

theorem inputPolynomial_eval (v : VecR) :
    eval v inputPolynomial = fieldNormPoly v := by
  rw [inputPolynomial, ← fieldNormPoly_map]
  simp only [eval_X]

theorem compositePolynomial_eval (b i j v : VecR) :
    eval v (compositePolynomial b i j) = V179.physicalCompositeProfile b i j v := by
  rw [compositePolynomial, ← fieldNormPoly_map, linearCoordinates_eval]
  rfl

/-- The literal order and both normalization factors remain in the polynomial. -/
theorem compositePolynomial_eval_order (b i j v : VecR) :
    eval v (compositePolynomial b i j) =
      fieldNormPoly ((normSq i)⁻¹ • star j (star i
        ((normSq b)⁻¹ • V134.outer b v))) := by
  rw [compositePolynomial_eval, V179.physicalCompositeProfile,
    V151.collisionLinear_apply, V151.normalizedOuterLinear_apply]

theorem inputPolynomial_homogeneous : inputPolynomial.IsHomogeneous 8 :=
  fieldNorm_polynomial_homogeneous _ (fun r => isHomogeneous_X ℝ r)

theorem compositePolynomial_homogeneous (b i j : VecR) :
    (compositePolynomial b i j).IsHomogeneous 8 :=
  fieldNorm_polynomial_homogeneous _ (linearCoordinates_homogeneous _)

theorem inputPolynomial_totalDegree : inputPolynomial.totalDegree ≤ 8 :=
  inputPolynomial_homogeneous.totalDegree_le

theorem compositePolynomial_totalDegree (b i j : VecR) :
    (compositePolynomial b i j).totalDegree ≤ 8 :=
  (compositePolynomial_homogeneous b i j).totalDegree_le

/-- Exact metric substitution of the independent input polynomial. -/
def orthonormalInputPolynomial : ClockPolyR :=
  diagonalPolynomialScale clockCoordinateScale inputPolynomial

/-- Exact metric substitution of the actual composite polynomial. -/
def orthonormalCompositePolynomial (b i j : VecR) : ClockPolyR :=
  diagonalPolynomialScale clockCoordinateScale (compositePolynomial b i j)

theorem orthonormalInputPolynomial_eval (v : ClockEuclidean) :
    eval (fun r => v r) orthonormalInputPolynomial =
      fieldNormPoly (unweigh v) := by
  rw [orthonormalInputPolynomial, diagonalPolynomialScale_eval,
    clockCoordinateScale_unweigh, inputPolynomial_eval]

theorem orthonormalCompositePolynomial_eval (b i j : VecR) (v : ClockEuclidean) :
    eval (fun r => v r) (orthonormalCompositePolynomial b i j) =
      V179.physicalCompositeProfile b i j (unweigh v) := by
  rw [orthonormalCompositePolynomial, diagonalPolynomialScale_eval,
    clockCoordinateScale_unweigh, compositePolynomial_eval]

theorem orthonormalInputPolynomial_homogeneous :
    orthonormalInputPolynomial.IsHomogeneous 8 :=
  diagonalPolynomialScale_homogeneous _ _ _ inputPolynomial_homogeneous

theorem orthonormalCompositePolynomial_homogeneous (b i j : VecR) :
    (orthonormalCompositePolynomial b i j).IsHomogeneous 8 :=
  diagonalPolynomialScale_homogeneous _ _ _ (compositePolynomial_homogeneous b i j)

theorem orthonormalInputPolynomial_totalDegree :
    orthonormalInputPolynomial.totalDegree ≤ 8 :=
  orthonormalInputPolynomial_homogeneous.totalDegree_le

theorem orthonormalCompositePolynomial_totalDegree (b i j : VecR) :
    (orthonormalCompositePolynomial b i j).totalDegree ≤ 8 :=
  (orthonormalCompositePolynomial_homogeneous b i j).totalDegree_le

/-- Original input polynomial restricted to the actual physical sphere. -/
theorem inputPolynomial_eval_sphere (y : ClockSphere) :
    eval (unweigh y) inputPolynomial = sphereFieldNorm y :=
  inputPolynomial_eval _

/-- Every actual positive outer/return shell, retaining physical k/12 indices. -/
theorem compositePolynomial_eval_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (y : ClockSphere) :
    eval (unweigh y) (compositePolynomial (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1)) =
      sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) := by
  rw [compositePolynomial_eval, V179.compositeProfile_eq_physical]

theorem orthonormalInputPolynomial_eval_sphere (y : ClockSphere) :
    eval (fun r => (y : ClockEuclidean) r) orthonormalInputPolynomial =
      sphereFieldNorm y :=
  orthonormalInputPolynomial_eval _

/-- Same actual endpoint in orthonormal coordinates, without changing map order. -/
theorem orthonormalCompositePolynomial_eval_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (y : ClockSphere) :
    eval (fun r => (y : ClockEuclidean) r)
      (orthonormalCompositePolynomial (physicalVec b.1)
        (physicalVec i.1) (physicalVec j.1)) =
      sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) := by
  rw [orthonormalCompositePolynomial_eval, V179.compositeProfile_eq_physical]

end DesertOctavian.V180
