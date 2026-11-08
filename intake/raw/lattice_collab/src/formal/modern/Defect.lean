import OperatorLaw

namespace DesertOctavian.V133

variable {R : Type*} [CommRing R]

def coordinateBasis (i : Fin 8) : Fin 8 → R := fun j => if i = j then 1 else 0

theorem coordinateBasis_eq (i : Fin 8) :
    coordinateBasis (R := R) i = ![![1,0,0,0,0,0,0,0],
      ![0,1,0,0,0,0,0,0],
      ![0,0,1,0,0,0,0,0],
      ![0,0,0,1,0,0,0,0],
      ![0,0,0,0,1,0,0,0],
      ![0,0,0,0,0,1,0,0],
      ![0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,0,0,1]] i := by
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [coordinateBasis]

/-- Six times the inverse metric weights, summed over the literal PB basis. -/
def weightedBasisSum (f : (Fin 8 → R) → R) : R :=
  6 * f (coordinateBasis 0) + 3 * f (coordinateBasis 1) +
  2 * f (coordinateBasis 2) + f (coordinateBasis 3) +
  6 * f (coordinateBasis 4) + 3 * f (coordinateBasis 5) +
  2 * f (coordinateBasis 6) + f (coordinateBasis 7)

def inverseWeightSix : Fin 8 → R := ![6,3,2,1,6,3,2,1]

theorem weightedBasisSum_eq_sum (f : (Fin 8 → R) → R) :
    weightedBasisSum f = ∑ i : Fin 8, inverseWeightSix i * f (coordinateBasis i) := by
  simp [weightedBasisSum, inverseWeightSix, Fin.sum_univ_succ]
  ring

theorem coordinate_expansion (x : Fin 8 → R) :
    (∑ i : Fin 8, x i • coordinateBasis i) = x := by
  funext j
  simp [coordinateBasis, Finset.sum_apply]

theorem star_add_left (x y z : Fin 8 → R) : star (x + y) z = star x z + star y z := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private def traceFourLinear (a b c : Fin 8 → R) : (Fin 8 → R) →ₗ[R] R where
  toFun := fun d => weightedBasisSum (fun v => weightedInner
    (star a (star (octConj b) (star c v))) (star d v))
  map_add' := by
    intro x y
    simp only [star_add_left, weightedInner_add_right, weightedBasisSum]
    ring
  map_smul' := by
    intro r x
    simp only [star_smul_left, weightedInner_smul_right, weightedBasisSum,
      RingHom.id_apply, smul_eq_mul]
    ring

private def traceFormulaLinear (a b c : Fin 8 → R) : (Fin 8 → R) →ₗ[R] R where
  toFun := fun d => 48 * (weightedInner b c * weightedInner a d -
    weightedInner a c * weightedInner b d + weightedInner a b * weightedInner c d)
  map_add' := by
    intro x y
    simp only [weightedInner_add_right]
    ring
  map_smul' := by
    intro r x
    simp only [weightedInner_smul_right, RingHom.id_apply, smul_eq_mul]
    ring

private def basisProductIndex (i j : Fin 8) : Fin 8 :=
  (![![0,1,2,3,4,5,6,7],
    ![1,0,3,2,5,4,7,6],
    ![2,3,0,1,6,7,4,5],
    ![3,2,1,0,7,6,5,4],
    ![4,5,6,7,0,1,2,3],
    ![5,4,7,6,1,0,3,2],
    ![6,7,4,5,2,3,0,1],
    ![7,6,5,4,3,2,1,0]]) i j

private def basisProductPairing (i j : Fin 8) : R :=
  (![![1,2,3,6,1,2,3,6],
    ![2,-2,-6,6,-2,2,6,-6],
    ![3,6,-3,-6,3,6,-3,-6],
    ![6,-6,6,-6,6,-6,6,-6],
    ![1,2,-3,-6,-1,-2,3,6],
    ![2,-2,-6,6,2,-2,-6,6],
    ![3,-6,3,-6,-3,6,-3,6],
    ![6,6,6,6,-6,-6,-6,-6]]) i j

private theorem weightedInner_basis_product_0_0 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![1,0,0,0,0,0,0,0]) =
      (1) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, add_zero]

private theorem weightedInner_basis_product_0_1 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,1,0,0,0,0,0,0]) =
      (2) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_0_2 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,0,1,0,0,0,0,0]) =
      (3) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_0_3 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,0,0,1,0,0,0,0]) =
      (6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_0_4 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,0,0,0,1,0,0,0]) =
      (1) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_0_5 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,0,0,0,0,1,0,0]) =
      (2) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_0_6 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,0,0,0,0,0,1,0]) =
      (3) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_0_7 (u : Fin 8 → R) :
    weightedInner u (star ![1,0,0,0,0,0,0,0] ![0,0,0,0,0,0,0,1]) =
      (6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_1_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![1,0,0,0,0,0,0,0]) =
      (2) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_1_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,1,0,0,0,0,0,0]) =
      (-2) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_1_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,0,1,0,0,0,0,0]) =
      (-6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_1_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,0,0,1,0,0,0,0]) =
      (6) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_1_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,0,0,0,1,0,0,0]) =
      (-2) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_1_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,0,0,0,0,1,0,0]) =
      (2) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_1_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,0,0,0,0,0,1,0]) =
      (6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_1_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,1,0,0,0,0,0,0] ![0,0,0,0,0,0,0,1]) =
      (-6) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_2_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![1,0,0,0,0,0,0,0]) =
      (3) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_2_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,1,0,0,0,0,0,0]) =
      (6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_2_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,0,1,0,0,0,0,0]) =
      (-3) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_2_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,0,0,1,0,0,0,0]) =
      (-6) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_2_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,0,0,0,1,0,0,0]) =
      (3) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_2_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,0,0,0,0,1,0,0]) =
      (6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_2_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,0,0,0,0,0,1,0]) =
      (-3) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_2_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,1,0,0,0,0,0] ![0,0,0,0,0,0,0,1]) =
      (-6) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_3_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![1,0,0,0,0,0,0,0]) =
      (6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_3_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,1,0,0,0,0,0,0]) =
      (-6) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_3_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,0,1,0,0,0,0,0]) =
      (6) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_3_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,0,0,1,0,0,0,0]) =
      (-6) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_3_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,0,0,0,1,0,0,0]) =
      (6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_3_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,0,0,0,0,1,0,0]) =
      (-6) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_3_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,0,0,0,0,0,1,0]) =
      (6) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_3_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,1,0,0,0,0] ![0,0,0,0,0,0,0,1]) =
      (-6) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_4_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![1,0,0,0,0,0,0,0]) =
      (1) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_4_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,1,0,0,0,0,0,0]) =
      (2) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_4_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,0,1,0,0,0,0,0]) =
      (-3) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_4_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,0,0,1,0,0,0,0]) =
      (-6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_4_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,0,0,0,1,0,0,0]) =
      (-1) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_4_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,0,0,0,0,1,0,0]) =
      (-2) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_4_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,0,0,0,0,0,1,0]) =
      (3) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_4_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,1,0,0,0] ![0,0,0,0,0,0,0,1]) =
      (6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_5_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![1,0,0,0,0,0,0,0]) =
      (2) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_5_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,1,0,0,0,0,0,0]) =
      (-2) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_5_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,0,1,0,0,0,0,0]) =
      (-6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_5_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,0,0,1,0,0,0,0]) =
      (6) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_5_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,0,0,0,1,0,0,0]) =
      (2) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_5_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,0,0,0,0,1,0,0]) =
      (-2) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_5_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,0,0,0,0,0,1,0]) =
      (-6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_5_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,1,0,0] ![0,0,0,0,0,0,0,1]) =
      (6) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_6_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![1,0,0,0,0,0,0,0]) =
      (3) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_6_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,1,0,0,0,0,0,0]) =
      (-6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_6_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,0,1,0,0,0,0,0]) =
      (3) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_6_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,0,0,1,0,0,0,0]) =
      (-6) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_6_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,0,0,0,1,0,0,0]) =
      (-3) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_6_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,0,0,0,0,1,0,0]) =
      (6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_6_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,0,0,0,0,0,1,0]) =
      (-3) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_6_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,1,0] ![0,0,0,0,0,0,0,1]) =
      (6) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_0 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![1,0,0,0,0,0,0,0]) =
      (6) * u 7 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]

private theorem weightedInner_basis_product_7_1 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,1,0,0,0,0,0,0]) =
      (6) * u 6 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_2 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,0,1,0,0,0,0,0]) =
      (6) * u 5 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_3 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,0,0,1,0,0,0,0]) =
      (6) * u 4 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_4 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,0,0,0,1,0,0,0]) =
      (-6) * u 3 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_5 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,0,0,0,0,1,0,0]) =
      (-6) * u 2 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_6 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,0,0,0,0,0,1,0]) =
      (-6) * u 1 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_7_7 (u : Fin 8 → R) :
    weightedInner u (star ![0,0,0,0,0,0,0,1] ![0,0,0,0,0,0,0,1]) =
      (-6) * u 0 := by
  simp only [star, weightedInner, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem weightedInner_basis_product_0 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 0) (coordinateBasis j)) =
      basisProductPairing 0 j * u (basisProductIndex 0 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_0_7 u

private theorem weightedInner_basis_product_1 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 1) (coordinateBasis j)) =
      basisProductPairing 1 j * u (basisProductIndex 1 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_1_7 u

private theorem weightedInner_basis_product_2 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 2) (coordinateBasis j)) =
      basisProductPairing 2 j * u (basisProductIndex 2 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_2_7 u

private theorem weightedInner_basis_product_3 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 3) (coordinateBasis j)) =
      basisProductPairing 3 j * u (basisProductIndex 3 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_3_7 u

private theorem weightedInner_basis_product_4 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 4) (coordinateBasis j)) =
      basisProductPairing 4 j * u (basisProductIndex 4 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_4_7 u

private theorem weightedInner_basis_product_5 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 5) (coordinateBasis j)) =
      basisProductPairing 5 j * u (basisProductIndex 5 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_5_7 u

private theorem weightedInner_basis_product_6 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 6) (coordinateBasis j)) =
      basisProductPairing 6 j * u (basisProductIndex 6 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_6_7 u

private theorem weightedInner_basis_product_7 (u : Fin 8 → R) (j : Fin 8) :
    weightedInner u (star (coordinateBasis 7) (coordinateBasis j)) =
      basisProductPairing 7 j * u (basisProductIndex 7 j) := by
  fin_cases j
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_0 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_1 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_2 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_3 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_4 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_5 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_6 u
  · simpa only [coordinateBasis_eq, basisProductPairing, basisProductIndex,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
        weightedInner_basis_product_7_7 u

private theorem weightedInner_basis_product (u : Fin 8 → R) (i j : Fin 8) :
    weightedInner u (star (coordinateBasis i) (coordinateBasis j)) =
      basisProductPairing i j * u (basisProductIndex i j) := by
  fin_cases i
  · exact weightedInner_basis_product_0 u j
  · exact weightedInner_basis_product_1 u j
  · exact weightedInner_basis_product_2 u j
  · exact weightedInner_basis_product_3 u j
  · exact weightedInner_basis_product_4 u j
  · exact weightedInner_basis_product_5 u j
  · exact weightedInner_basis_product_6 u j
  · exact weightedInner_basis_product_7 u j

private theorem trace_four_pair_basis_0 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 0) =
      traceFormulaLinear a b c (coordinateBasis 0) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_1 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 1) =
      traceFormulaLinear a b c (coordinateBasis 1) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_2 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 2) =
      traceFormulaLinear a b c (coordinateBasis 2) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_3 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 3) =
      traceFormulaLinear a b c (coordinateBasis 3) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_4 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 4) =
      traceFormulaLinear a b c (coordinateBasis 4) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_5 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 5) =
      traceFormulaLinear a b c (coordinateBasis 5) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_6 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 6) =
      traceFormulaLinear a b c (coordinateBasis 6) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

private theorem trace_four_pair_basis_7 (a b c : Fin 8 → R) :
    traceFourLinear a b c (coordinateBasis 7) =
      traceFormulaLinear a b c (coordinateBasis 7) := by
  simp only [traceFourLinear, traceFormulaLinear, LinearMap.coe_mk, AddHom.coe_mk,
    weightedBasisSum, weightedInner_basis_product]
  simp only [basisProductIndex, basisProductPairing, coordinateBasis_eq,
    weightedInner, star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, one_mul, mul_one, zero_add, add_zero
    ]
  ring

theorem trace_four_pair (a b c d : Fin 8 → R) :
    weightedBasisSum (fun v => weightedInner
      (star a (star (octConj b) (star c v))) (star d v)) =
      48 * (weightedInner b c * weightedInner a d -
        weightedInner a c * weightedInner b d +
        weightedInner a b * weightedInner c d) := by
  change traceFourLinear a b c d = traceFormulaLinear a b c d
  rw [← coordinate_expansion d]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  fin_cases i
  · exact trace_four_pair_basis_0 a b c
  · exact trace_four_pair_basis_1 a b c
  · exact trace_four_pair_basis_2 a b c
  · exact trace_four_pair_basis_3 a b c
  · exact trace_four_pair_basis_4 a b c
  · exact trace_four_pair_basis_5 a b c
  · exact trace_four_pair_basis_6 a b c
  · exact trace_four_pair_basis_7 a b c

end DesertOctavian.V133
