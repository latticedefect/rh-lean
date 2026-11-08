import ResidueData

set_option linter.unusedSimpArgs false

namespace DesertOctavian

theorem residueN_cast (c : VecZ) :
    residueN (fun i => (c i : ZMod 3)) = (latticeN c : ZMod 3) := by
  simp only [residueN, latticeN, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one]

theorem residueQ_cast (c : VecZ) :
    residueQ (fun i => (c i : ZMod 3)) = (latticeQ c : ZMod 3) := by
  simp only [residueQ, latticeQ, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one]

theorem residueC_cast (c : VecZ) :
    residueC (fun i => (c i : ZMod 3)) = (latticeC c : ZMod 3) := by
  simp only [residueC, latticeC, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one]

theorem residueE_cast (c : VecZ) :
    residueE (fun i => (c i : ZMod 3)) = (latticeE c : ZMod 3) := by
  simp only [residueE, latticeE, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one]

theorem residueProduct_cast (c d : VecZ) :
    residueProduct (fun i => (c i : ZMod 3)) (fun i => (d i : ZMod 3)) =
      fun a => (latticeProduct c d a : ZMod 3) := by
  funext a
  simp only [residueProduct, latticeProduct, Int.cast_sum, Int.cast_mul]

theorem residueProduct_basis (c : Vec3) (j a : Fin 8) :
    residueProduct c (fun i => (coefficientBasis j i : ZMod 3)) a =
      ∑ i : Fin 8, c i * (Generations.octC i j a : ZMod 3) := by
  simp [residueProduct, coefficientBasis]

def residueBasis0 (c : Vec3) : Vec3 := ![2 * c 0 + 2 * c 2 + 1 * c 3, 2 * c 1 + 1 * c 2, 2 * c 2, 2 * c 3, 2 * c 2 + 2 * c 4, 2 * c 3 + 2 * c 5, 1 * c 0 + 1 * c 1 + 2 * c 3 + 1 * c 5 + 2 * c 6, 2 * c 1 + 1 * c 3 + 2 * c 4 + 2 * c 7]

theorem residueBasis0_eq (c : Vec3) : residueBasis0 c =
    residueProduct c (fun i => (coefficientBasis 0 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis0, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] ; ring

def residueBasis1 (c : Vec3) : Vec3 := ![1 * c 1 + 1 * c 2 + 2 * c 5, 2 * c 0 + 1 * c 2 + 2 * c 3 + 1 * c 4, 1 * c 3, 2 * c 2, 2 * c 3 + 2 * c 5, 1 * c 2 + 1 * c 4, 2 * c 0 + 1 * c 1 + 2 * c 2 + 1 * c 3 + 2 * c 5 + 1 * c 6 + 2 * c 7, 1 * c 0 + 2 * c 3 + 2 * c 6 + 2 * c 7]

theorem residueBasis1_eq (c : Vec3) : residueBasis1 c =
    residueProduct c (fun i => (coefficientBasis 1 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis1, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] ; ring

def residueBasis2 (c : Vec3) : Vec3 := ![2 * c 0 + 1 * c 1 + 1 * c 2 + 1 * c 3 + 2 * c 4 + 2 * c 5 + 1 * c 6 + 2 * c 7, 2 * c 0 + 2 * c 1 + 2 * c 3 + 1 * c 6 + 2 * c 7, 2 * c 0 + 2 * c 4 + 2 * c 5, 1 * c 1 + 2 * c 3 + 1 * c 4 + 1 * c 5, 1 * c 0 + 2 * c 4 + 1 * c 5 + 2 * c 6 + 2 * c 7, 2 * c 1 + 2 * c 3 + 2 * c 4 + 2 * c 7, 1 * c 0 + 1 * c 2 + 1 * c 3 + 2 * c 5 + 2 * c 6, 2 * c 3 + 2 * c 5 + 2 * c 7]

theorem residueBasis2_eq (c : Vec3) : residueBasis2 c =
    residueProduct c (fun i => (coefficientBasis 2 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis2, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] ; ring

def residueBasis3 (c : Vec3) : Vec3 := ![1 * c 0 + 1 * c 2 + 1 * c 3 + 2 * c 5 + 2 * c 6, 1 * c 1 + 1 * c 2 + 1 * c 4 + 1 * c 5 + 1 * c 7, 2 * c 1 + 1 * c 4, 2 * c 0 + 1 * c 2 + 1 * c 4 + 1 * c 5, 1 * c 1 + 1 * c 4 + 1 * c 5 + 1 * c 7, 1 * c 0 + 1 * c 2 + 1 * c 4 + 1 * c 5 + 2 * c 6 + 2 * c 7, 2 * c 1 + 1 * c 2 + 1 * c 3 + 1 * c 4 + 2 * c 5 + 1 * c 7, 2 * c 0 + 1 * c 1 + 1 * c 2 + 2 * c 4 + 1 * c 6 + 2 * c 7]

theorem residueBasis3_eq (c : Vec3) : residueBasis3 c =
    residueProduct c (fun i => (coefficientBasis 3 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis3, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] ; ring

def residueBasis4 (c : Vec3) : Vec3 := ![2 * c 2 + 1 * c 4, 2 * c 1 + 2 * c 3 + 2 * c 5, 1 * c 2 + 2 * c 3, 2 * c 2 + 2 * c 3, 2 * c 0 + 1 * c 2 + 2 * c 3, 2 * c 1 + 1 * c 2 + 2 * c 3 + 1 * c 5, 1 * c 2 + 2 * c 3 + 1 * c 4 + 1 * c 7, 1 * c 0 + 1 * c 3 + 2 * c 6]

theorem residueBasis4_eq (c : Vec3) : residueBasis4 c =
    residueProduct c (fun i => (coefficientBasis 4 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis4, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] ; ring

def residueBasis5 (c : Vec3) : Vec3 := ![2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * c 5, 2 * c 3 + 1 * c 4, 1 * c 2, 2 * c 2 + 2 * c 3, 1 * c 1 + 2 * c 2 + 2 * c 3, 2 * c 0 + 2 * c 3 + 2 * c 4, 2 * c 0 + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * c 5 + 1 * c 6, 1 * c 2 + 2 * c 7]

theorem residueBasis5_eq (c : Vec3) : residueBasis5 c =
    residueProduct c (fun i => (coefficientBasis 5 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis5, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] ; ring

def residueBasis6 (c : Vec3) : Vec3 := ![1 * c 2 + 2 * c 3, 2 * c 2, 0, 0, 1 * c 2, 1 * c 3, 2 * c 0 + 2 * c 1 + 1 * c 3 + 2 * c 5, 1 * c 1 + 2 * c 3 + 1 * c 4]

theorem residueBasis6_eq (c : Vec3) : residueBasis6 c =
    residueProduct c (fun i => (coefficientBasis 6 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis6, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] <;> ring

def residueBasis7 (c : Vec3) : Vec3 := ![2 * c 2, 1 * c 2 + 2 * c 3, 0, 0, 1 * c 2 + 2 * c 3, 1 * c 2 + 1 * c 3, 1 * c 1 + 1 * c 2 + 2 * c 3 + 2 * c 4, 2 * c 0 + 1 * c 1 + 1 * c 2 + 1 * c 3 + 1 * c 5]

theorem residueBasis7_eq (c : Vec3) : residueBasis7 c =
    residueProduct c (fun i => (coefficientBasis 7 i : ZMod 3)) := by
  funext a
  fin_cases a <;>
    simp only [residueBasis7, residueProduct_basis, Fin.sum_univ_eight, Generations.octC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk,
      Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  all_goals
    simp only [show (3 : ZMod 3) = 0 by decide,
    show (4 : ZMod 3) = 1 by decide,
    show (5 : ZMod 3) = 2 by decide,
    show (6 : ZMod 3) = 0 by decide,
    show (7 : ZMod 3) = 1 by decide,
    show (8 : ZMod 3) = 2 by decide,
    show (9 : ZMod 3) = 0 by decide,
    show (10 : ZMod 3) = 1 by decide,
    show (12 : ZMod 3) = 0 by decide,
    show (13 : ZMod 3) = 1 by decide,
    show (14 : ZMod 3) = 2 by decide,
    show (15 : ZMod 3) = 0 by decide,
    show (16 : ZMod 3) = 1 by decide,
    show (17 : ZMod 3) = 2 by decide,
    show (18 : ZMod 3) = 0 by decide,
    show (20 : ZMod 3) = 2 by decide,
    show (22 : ZMod 3) = 1 by decide,
    show (23 : ZMod 3) = 2 by decide,
    show (24 : ZMod 3) = 0 by decide,
    show (25 : ZMod 3) = 1 by decide,
    show (26 : ZMod 3) = 2 by decide,
    show (28 : ZMod 3) = 1 by decide,
    show (30 : ZMod 3) = 0 by decide,
    show (31 : ZMod 3) = 1 by decide,
    show (32 : ZMod 3) = 2 by decide,
    show (36 : ZMod 3) = 0 by decide,
    show (38 : ZMod 3) = 2 by decide,
    show (39 : ZMod 3) = 0 by decide,
    show (44 : ZMod 3) = 2 by decide,
    show (45 : ZMod 3) = 0 by decide,
    show (48 : ZMod 3) = 0 by decide,
    show (50 : ZMod 3) = 2 by decide,
    show (51 : ZMod 3) = 0 by decide,
    show (56 : ZMod 3) = 2 by decide,
    show (57 : ZMod 3) = 0 by decide,
    show (60 : ZMod 3) = 0 by decide,
    show (62 : ZMod 3) = 2 by decide,
    show (63 : ZMod 3) = 0 by decide,
    show (64 : ZMod 3) = 1 by decide,
    show (65 : ZMod 3) = 2 by decide,
    show (70 : ZMod 3) = 1 by decide,
    show (78 : ZMod 3) = 0 by decide,
    show (79 : ZMod 3) = 1 by decide,
    show (80 : ZMod 3) = 2 by decide,
    show (96 : ZMod 3) = 0 by decide,
    show (104 : ZMod 3) = 2 by decide,
    show (109 : ZMod 3) = 1 by decide,
    show (115 : ZMod 3) = 1 by decide,
    show (160 : ZMod 3) = 1 by decide,
    show (164 : ZMod 3) = 2 by decide,
    show (176 : ZMod 3) = 2 by decide,
    show (187 : ZMod 3) = 1 by decide,
    show (200 : ZMod 3) = 2 by decide,
    show (284 : ZMod 3) = 2 by decide,
    show (320 : ZMod 3) = 2 by decide,
    show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, neg_zero, mul_zero, mul_one, zero_add, add_zero] <;> ring

theorem residueNorm_reduced (c : Vec3) : residueNorm c = residueN c := by
  calc
    residueNorm c = residueN c + (3 : ZMod 3) * ((-2) * c 2 ^ 2 + (-10) * c 3 ^ 2 + (-1) * c 6 ^ 2 + (-2) * c 7 ^ 2 + (1) * c 0 * c 2 + (-2) * c 0 * c 3 + (-1) * c 0 * c 6 + (2) * c 1 * c 2 + (1) * c 1 * c 5 + (-1) * c 1 * c 7 + (6) * c 2 * c 3 + (-1) * c 2 * c 5 + (2) * c 2 * c 6 + (3) * c 2 * c 7 + (-5) * c 3 * c 6 + (-2) * c 3 * c 7 + (2) * c 5 * c 7) := by
      simp only [residueNorm, residueN,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueN c := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ0_reduced (c : Vec3) : basisQ0 c = residueQ (residueBasis0 c) := by
  calc
    basisQ0 c = residueQ (residueBasis0 c) + (3 : ZMod 3) * ((-10) * c 1 ^ 2 + (1) * c 2 ^ 2 + (-31) * c 3 ^ 2 + (4) * c 5 ^ 2 + (-20) * c 0 * c 1 + (9) * c 0 * c 2 + (-8) * c 0 * c 3 + (-16) * c 0 * c 4 + (8) * c 0 * c 5 + (-16) * c 0 * c 7 + (9) * c 1 * c 2 + (-82) * c 1 * c 3 + (-6) * c 1 * c 4 + (-6) * c 1 * c 5 + (-20) * c 1 * c 6 + (-8) * c 1 * c 7 + (15) * c 2 * c 3 + (4) * c 2 * c 4 + (-1) * c 2 * c 5 + (9) * c 2 * c 6 + (3) * c 2 * c 7 + (-76) * c 3 * c 4 + (28) * c 3 * c 5 + (-8) * c 3 * c 6 + (-62) * c 3 * c 7 + (-10) * c 4 * c 5 + (-16) * c 4 * c 6 + (8) * c 5 * c 6 + (-8) * c 5 * c 7 + (-16) * c 6 * c 7) := by
      simp only [basisQ0, residueQ, residueBasis0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis0 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ0_eq (c : Vec3) : basisQ0 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 0 i : ZMod 3))) := by
  rw [basisQ0_reduced, residueBasis0_eq]

theorem basisC0_reduced (c : Vec3) : basisC0 c = residueC (residueBasis0 c) := by
  calc
    basisC0 c = residueC (residueBasis0 c) + (3 : ZMod 3) * ((4) * c 1 ^ 2 + (2) * c 2 ^ 2 + (-20) * c 3 ^ 2 + (4) * c 5 ^ 2 + (-12) * c 0 * c 2 + (-8) * c 0 * c 4 + (-4) * c 1 * c 2 + (-48) * c 1 * c 3 + (-12) * c 1 * c 5 + (4) * c 1 * c 7 + (-25) * c 2 * c 3 + (4) * c 2 * c 4 + (-2) * c 2 * c 5 + (-12) * c 2 * c 6 + (2) * c 2 * c 7 + (-71) * c 3 * c 4 + (16) * c 3 * c 5 + (-40) * c 3 * c 7 + (-12) * c 4 * c 5 + (-8) * c 4 * c 6 + (-8) * c 5 * c 7) := by
      simp only [basisC0, residueC, residueBasis0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis0 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC0_eq (c : Vec3) : basisC0 c =
    residueC (residueProduct c (fun i => (coefficientBasis 0 i : ZMod 3))) := by
  rw [basisC0_reduced, residueBasis0_eq]

theorem basisE0_reduced (c : Vec3) : basisE0 c = residueE (residueBasis0 c) := by
  calc
    basisE0 c = residueE (residueBasis0 c) + (3 : ZMod 3) * ((-6) * c 1 ^ 2 + (-8) * c 2 ^ 2 + (63) * c 3 ^ 2 + (8) * c 4 ^ 2 + (4) * c 5 ^ 2 + (-11) * c 0 * c 1 + (1) * c 0 * c 2 + (17) * c 0 * c 3 + (-8) * c 0 * c 4 + (8) * c 0 * c 5 + (-8) * c 0 * c 7 + (21) * c 1 * c 2 + (-38) * c 1 * c 3 + (7) * c 1 * c 4 + (-2) * c 1 * c 5 + (-12) * c 1 * c 6 + (-4) * c 1 * c 7 + (6) * c 2 * c 3 + (10) * c 2 * c 4 + (-7) * c 2 * c 5 + (4) * c 2 * c 6 + (14) * c 2 * c 7 + (-34) * c 3 * c 4 + (40) * c 3 * c 5 + (16) * c 3 * c 6 + (-31) * c 3 * c 7 + (-9) * c 4 * c 5 + (-8) * c 4 * c 6 + (8) * c 4 * c 7 + (8) * c 5 * c 6 + (-4) * c 5 * c 7 + (-8) * c 6 * c 7) := by
      simp only [basisE0, residueE, residueBasis0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis0 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE0_eq (c : Vec3) : basisE0 c =
    residueE (residueProduct c (fun i => (coefficientBasis 0 i : ZMod 3))) := by
  rw [basisE0_reduced, residueBasis0_eq]

theorem basisQ1_reduced (c : Vec3) : basisQ1 c = residueQ (residueBasis1 c) := by
  calc
    basisQ1 c = residueQ (residueBasis1 c) + (3 : ZMod 3) * ((-12) * c 0 ^ 2 + (-23) * c 2 ^ 2 + (-8) * c 6 ^ 2 + (-16) * c 7 ^ 2 + (-9) * c 0 * c 1 + (-53) * c 0 * c 2 + (-15) * c 0 * c 3 + (2) * c 0 * c 4 + (-17) * c 0 * c 5 + (-22) * c 0 * c 6 + (-28) * c 0 * c 7 + (-4) * c 1 * c 2 + (-11) * c 1 * c 3 + (2) * c 1 * c 4 + (-12) * c 1 * c 6 + (-12) * c 1 * c 7 + (-73) * c 2 * c 3 + (8) * c 2 * c 4 + (-20) * c 2 * c 5 + (-65) * c 2 * c 6 + (-68) * c 2 * c 7 + (-21) * c 3 * c 5 + (-10) * c 3 * c 6 + (-17) * c 3 * c 7 + (2) * c 4 * c 5 + (1) * c 4 * c 6 + (2) * c 4 * c 7 + (-24) * c 5 * c 6 + (-24) * c 5 * c 7 + (-24) * c 6 * c 7) := by
      simp only [basisQ1, residueQ, residueBasis1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis1 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ1_eq (c : Vec3) : basisQ1 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 1 i : ZMod 3))) := by
  rw [basisQ1_reduced, residueBasis1_eq]

theorem basisC1_reduced (c : Vec3) : basisC1 c = residueC (residueBasis1 c) := by
  calc
    basisC1 c = residueC (residueBasis1 c) + (3 : ZMod 3) * ((2) * c 0 ^ 2 + (-13) * c 2 ^ 2 + (3) * c 3 ^ 2 + (-12) * c 5 ^ 2 + (-25) * c 0 * c 2 + (-4) * c 0 * c 3 + (-3) * c 0 * c 4 + (-8) * c 0 * c 5 + (4) * c 0 * c 6 + (4) * c 0 * c 7 + (-7) * c 1 * c 3 + (-6) * c 1 * c 5 + (-70) * c 2 * c 3 + (3) * c 2 * c 4 + (-31) * c 2 * c 5 + (-34) * c 2 * c 6 + (-34) * c 2 * c 7 + (-2) * c 3 * c 4 + (-16) * c 3 * c 5 + (-1) * c 3 * c 6 + (-6) * c 3 * c 7 + (-2) * c 4 * c 6 + (-2) * c 4 * c 7 + (-4) * c 5 * c 6 + (-8) * c 5 * c 7) := by
      simp only [basisC1, residueC, residueBasis1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis1 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC1_eq (c : Vec3) : basisC1 c =
    residueC (residueProduct c (fun i => (coefficientBasis 1 i : ZMod 3))) := by
  rw [basisC1_reduced, residueBasis1_eq]

theorem basisE1_reduced (c : Vec3) : basisE1 c = residueE (residueBasis1 c) := by
  calc
    basisE1 c = residueE (residueBasis1 c) + (3 : ZMod 3) * ((-8) * c 0 ^ 2 + (56) * c 2 ^ 2 + (9) * c 3 ^ 2 + (-4) * c 6 ^ 2 + (-8) * c 7 ^ 2 + (-5) * c 0 * c 1 + (-17) * c 0 * c 2 + (-2) * c 0 * c 3 + (2) * c 0 * c 4 + (-4) * c 0 * c 5 + (-12) * c 0 * c 6 + (-16) * c 0 * c 7 + (11) * c 1 * c 2 + (-7) * c 1 * c 3 + (2) * c 1 * c 4 + (-6) * c 1 * c 6 + (-6) * c 1 * c 7 + (-38) * c 2 * c 3 + (8) * c 2 * c 4 + (20) * c 2 * c 5 + (-24) * c 2 * c 6 + (-17) * c 2 * c 7 + (-1) * c 3 * c 4 + (-6) * c 3 * c 5 + (4) * c 3 * c 6 + (2) * c 4 * c 5 + (1) * c 4 * c 6 + (2) * c 4 * c 7 + (-4) * c 5 * c 6 + (-4) * c 5 * c 7 + (-12) * c 6 * c 7) := by
      simp only [basisE1, residueE, residueBasis1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis1 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE1_eq (c : Vec3) : basisE1 c =
    residueE (residueProduct c (fun i => (coefficientBasis 1 i : ZMod 3))) := by
  rw [basisE1_reduced, residueBasis1_eq]

theorem basisQ2_reduced (c : Vec3) : basisQ2 c = residueQ (residueBasis2 c) := by
  calc
    basisQ2 c = residueQ (residueBasis2 c) + (3 : ZMod 3) * ((4) * c 0 ^ 2 + (-68) * c 3 ^ 2 + (7) * c 4 ^ 2 + (-24) * c 5 ^ 2 + (-2) * c 6 ^ 2 + (-8) * c 7 ^ 2 + (2) * c 0 * c 1 + (5) * c 0 * c 2 + (2) * c 0 * c 3 + (9) * c 0 * c 4 + (10) * c 0 * c 5 + (9) * c 0 * c 6 + (-2) * c 0 * c 7 + (-32) * c 1 * c 3 + (12) * c 1 * c 4 + (-23) * c 1 * c 5 + (-10) * c 1 * c 6 + (-26) * c 1 * c 7 + (-15) * c 2 * c 3 + (11) * c 2 * c 4 + (-7) * c 2 * c 5 + (-1) * c 2 * c 6 + (-9) * c 2 * c 7 + (7) * c 3 * c 4 + (-89) * c 3 * c 5 + (-44) * c 3 * c 6 + (-64) * c 3 * c 7 + (8) * c 4 * c 5 + (9) * c 4 * c 6 + (-18) * c 4 * c 7 + (-21) * c 5 * c 6 + (-38) * c 5 * c 7 + (-17) * c 6 * c 7) := by
      simp only [basisQ2, residueQ, residueBasis2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis2 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ2_eq (c : Vec3) : basisQ2 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 2 i : ZMod 3))) := by
  rw [basisQ2_reduced, residueBasis2_eq]

theorem basisC2_reduced (c : Vec3) : basisC2 c = residueC (residueBasis2 c) := by
  calc
    basisC2 c = residueC (residueBasis2 c) + (3 : ZMod 3) * ((-3) * c 0 ^ 2 + (-1) * c 1 ^ 2 + (-46) * c 3 ^ 2 + (8) * c 4 ^ 2 + (-27) * c 5 ^ 2 + (-10) * c 6 ^ 2 + (-8) * c 7 ^ 2 + (-4) * c 0 * c 1 + (-6) * c 0 * c 2 + (-7) * c 0 * c 3 + (-6) * c 0 * c 4 + (-10) * c 0 * c 5 + (-13) * c 0 * c 6 + (-2) * c 0 * c 7 + (-28) * c 1 * c 3 + (2) * c 1 * c 4 + (-22) * c 1 * c 5 + (-16) * c 1 * c 6 + (-30) * c 1 * c 7 + (-9) * c 2 * c 4 + (-6) * c 2 * c 5 + (-6) * c 2 * c 6 + (-6) * c 2 * c 7 + (-36) * c 3 * c 4 + (-66) * c 3 * c 5 + (-30) * c 3 * c 6 + (-62) * c 3 * c 7 + (-36) * c 4 * c 5 + (-28) * c 4 * c 6 + (-28) * c 4 * c 7 + (-27) * c 5 * c 6 + (-34) * c 5 * c 7 + (-14) * c 6 * c 7) := by
      simp only [basisC2, residueC, residueBasis2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis2 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC2_eq (c : Vec3) : basisC2 c =
    residueC (residueProduct c (fun i => (coefficientBasis 2 i : ZMod 3))) := by
  rw [basisC2_reduced, residueBasis2_eq]

theorem basisE2_reduced (c : Vec3) : basisE2 c = residueE (residueBasis2 c) := by
  calc
    basisE2 c = residueE (residueBasis2 c) + (3 : ZMod 3) * ((-3) * c 0 ^ 2 + (17) * c 1 ^ 2 + (28) * c 3 ^ 2 + (4) * c 4 ^ 2 + (8) * c 5 ^ 2 + (-1) * c 6 ^ 2 + (4) * c 7 ^ 2 + (2) * c 0 * c 1 + (12) * c 0 * c 3 + (-10) * c 0 * c 4 + (1) * c 0 * c 5 + (-1) * c 0 * c 6 + (1) * c 0 * c 7 + (8) * c 1 * c 2 + (48) * c 1 * c 3 + (37) * c 1 * c 4 + (24) * c 1 * c 5 + (7) * c 1 * c 6 + (-3) * c 1 * c 7 + (7) * c 2 * c 3 + (14) * c 2 * c 4 + (2) * c 2 * c 5 + (-1) * c 2 * c 6 + (-2) * c 2 * c 7 + (82) * c 3 * c 4 + (33) * c 3 * c 5 + (8) * c 3 * c 6 + (-4) * c 3 * c 7 + (35) * c 4 * c 5 + (12) * c 4 * c 6 + (3) * c 5 * c 6 + (-1) * c 5 * c 7 + (2) * c 6 * c 7) := by
      simp only [basisE2, residueE, residueBasis2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis2 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE2_eq (c : Vec3) : basisE2 c =
    residueE (residueProduct c (fun i => (coefficientBasis 2 i : ZMod 3))) := by
  rw [basisE2_reduced, residueBasis2_eq]

theorem basisQ3_reduced (c : Vec3) : basisQ3 c = residueQ (residueBasis3 c) := by
  calc
    basisQ3 c = residueQ (residueBasis3 c) + (3 : ZMod 3) * ((-58) * c 0 ^ 2 + (3) * c 1 ^ 2 + (-21) * c 2 ^ 2 + (-23) * c 4 ^ 2 + (-9) * c 5 ^ 2 + (-6) * c 7 ^ 2 + (-17) * c 0 * c 1 + (-71) * c 0 * c 2 + (-15) * c 0 * c 3 + (-76) * c 0 * c 4 + (-68) * c 0 * c 5 + (-10) * c 0 * c 6 + (-45) * c 0 * c 7 + (-8) * c 1 * c 2 + (1) * c 1 * c 3 + (-7) * c 1 * c 4 + (-5) * c 1 * c 5 + (-2) * c 1 * c 6 + (-5) * c 1 * c 7 + (-7) * c 2 * c 3 + (-46) * c 2 * c 4 + (-36) * c 2 * c 5 + (-5) * c 2 * c 6 + (-29) * c 2 * c 7 + (-9) * c 3 * c 4 + (-1) * c 3 * c 5 + (-7) * c 3 * c 7 + (-47) * c 4 * c 5 + (-8) * c 4 * c 6 + (-26) * c 4 * c 7 + (-2) * c 5 * c 6 + (-33) * c 5 * c 7 + (-6) * c 6 * c 7) := by
      simp only [basisQ3, residueQ, residueBasis3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis3 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ3_eq (c : Vec3) : basisQ3 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 3 i : ZMod 3))) := by
  rw [basisQ3_reduced, residueBasis3_eq]

theorem basisC3_reduced (c : Vec3) : basisC3 c = residueC (residueBasis3 c) := by
  calc
    basisC3 c = residueC (residueBasis3 c) + (3 : ZMod 3) * ((-45) * c 0 ^ 2 + (-1) * c 1 ^ 2 + (-11) * c 2 ^ 2 + (-23) * c 4 ^ 2 + (-14) * c 5 ^ 2 + (-6) * c 7 ^ 2 + (-20) * c 0 * c 1 + (-45) * c 0 * c 2 + (-69) * c 0 * c 4 + (-39) * c 0 * c 5 + (-10) * c 0 * c 6 + (-42) * c 0 * c 7 + (-14) * c 1 * c 2 + (-6) * c 1 * c 3 + (-10) * c 1 * c 4 + (-23) * c 1 * c 5 + (-4) * c 1 * c 6 + (-3) * c 1 * c 7 + (-38) * c 2 * c 4 + (-22) * c 2 * c 5 + (-5) * c 2 * c 6 + (-24) * c 2 * c 7 + (-4) * c 3 * c 4 + (-3) * c 3 * c 5 + (-3) * c 3 * c 7 + (-40) * c 4 * c 5 + (-9) * c 4 * c 6 + (-25) * c 4 * c 7 + (-3) * c 5 * c 6 + (-26) * c 5 * c 7 + (-7) * c 6 * c 7) := by
      simp only [basisC3, residueC, residueBasis3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis3 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC3_eq (c : Vec3) : basisC3 c =
    residueC (residueProduct c (fun i => (coefficientBasis 3 i : ZMod 3))) := by
  rw [basisC3_reduced, residueBasis3_eq]

theorem basisE3_reduced (c : Vec3) : basisE3 c = residueE (residueBasis3 c) := by
  calc
    basisE3 c = residueE (residueBasis3 c) + (3 : ZMod 3) * ((24) * c 0 ^ 2 + (1) * c 1 ^ 2 + (9) * c 2 ^ 2 + (7) * c 4 ^ 2 + (23) * c 5 ^ 2 + (2) * c 6 ^ 2 + (1) * c 7 ^ 2 + (4) * c 0 * c 1 + (29) * c 0 * c 2 + (7) * c 0 * c 3 + (23) * c 0 * c 4 + (49) * c 0 * c 5 + (17) * c 0 * c 6 + (1) * c 0 * c 7 + (1) * c 1 * c 2 + (-1) * c 1 * c 3 + (4) * c 1 * c 4 + (-3) * c 1 * c 5 + (-2) * c 1 * c 6 + (3) * c 1 * c 7 + (4) * c 2 * c 3 + (13) * c 2 * c 4 + (30) * c 2 * c 5 + (11) * c 2 * c 6 + (-1) * c 2 * c 7 + (2) * c 3 * c 4 + (7) * c 3 * c 5 + (3) * c 3 * c 6 + (-1) * c 3 * c 7 + (19) * c 4 * c 5 + (6) * c 4 * c 6 + (3) * c 4 * c 7 + (16) * c 5 * c 6 + (1) * c 6 * c 7) := by
      simp only [basisE3, residueE, residueBasis3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis3 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE3_eq (c : Vec3) : basisE3 c =
    residueE (residueProduct c (fun i => (coefficientBasis 3 i : ZMod 3))) := by
  rw [basisE3_reduced, residueBasis3_eq]

theorem basisQ4_reduced (c : Vec3) : basisQ4 c = residueQ (residueBasis4 c) := by
  calc
    basisQ4 c = residueQ (residueBasis4 c) + (3 : ZMod 3) * ((-4) * c 2 ^ 2 + (-21) * c 3 ^ 2 + (-1) * c 0 * c 1 + (-38) * c 0 * c 2 + (-36) * c 0 * c 3 + (-6) * c 0 * c 4 + (-4) * c 0 * c 7 + (12) * c 1 * c 2 + (10) * c 1 * c 3 + (3) * c 1 * c 4 + (2) * c 1 * c 7 + (-27) * c 2 * c 3 + (1) * c 2 * c 4 + (-1) * c 2 * c 5 + (-53) * c 2 * c 6 + (1) * c 2 * c 7 + (-1) * c 3 * c 4 + (-48) * c 3 * c 6 + (-12) * c 4 * c 6 + (-8) * c 6 * c 7) := by
      simp only [basisQ4, residueQ, residueBasis4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis4 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ4_eq (c : Vec3) : basisQ4 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 4 i : ZMod 3))) := by
  rw [basisQ4_reduced, residueBasis4_eq]

theorem basisC4_reduced (c : Vec3) : basisC4 c = residueC (residueBasis4 c) := by
  calc
    basisC4 c = residueC (residueBasis4 c) + (3 : ZMod 3) * ((-17) * c 2 ^ 2 + (-38) * c 3 ^ 2 + (-1) * c 5 ^ 2 + (-2) * c 0 * c 1 + (-44) * c 0 * c 2 + (-42) * c 0 * c 3 + (-6) * c 0 * c 4 + (-4) * c 0 * c 7 + (10) * c 1 * c 2 + (9) * c 1 * c 3 + (-2) * c 1 * c 5 + (-4) * c 1 * c 6 + (-58) * c 2 * c 3 + (-4) * c 2 * c 4 + (1) * c 2 * c 5 + (-36) * c 2 * c 6 + (-3) * c 2 * c 7 + (-9) * c 3 * c 4 + (-36) * c 3 * c 6 + (-6) * c 3 * c 7) := by
      simp only [basisC4, residueC, residueBasis4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis4 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC4_eq (c : Vec3) : basisC4 c =
    residueC (residueProduct c (fun i => (coefficientBasis 4 i : ZMod 3))) := by
  rw [basisC4_reduced, residueBasis4_eq]

theorem basisE4_reduced (c : Vec3) : basisE4 c = residueE (residueBasis4 c) := by
  calc
    basisE4 c = residueE (residueBasis4 c) + (3 : ZMod 3) * ((4) * c 0 ^ 2 + (57) * c 2 ^ 2 + (45) * c 3 ^ 2 + (-2) * c 0 * c 1 + (-17) * c 0 * c 2 + (-11) * c 0 * c 3 + (-3) * c 0 * c 4 + (8) * c 0 * c 6 + (-2) * c 0 * c 7 + (12) * c 1 * c 2 + (8) * c 1 * c 3 + (4) * c 1 * c 4 + (2) * c 1 * c 7 + (99) * c 2 * c 3 + (14) * c 2 * c 4 + (1) * c 2 * c 5 + (-20) * c 2 * c 6 + (10) * c 2 * c 7 + (13) * c 3 * c 4 + (-12) * c 3 * c 6 + (9) * c 3 * c 7 + (1) * c 4 * c 5 + (-6) * c 4 * c 6 + (-4) * c 6 * c 7) := by
      simp only [basisE4, residueE, residueBasis4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis4 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE4_eq (c : Vec3) : basisE4 c =
    residueE (residueProduct c (fun i => (coefficientBasis 4 i : ZMod 3))) := by
  rw [basisE4_reduced, residueBasis4_eq]

theorem basisQ5_reduced (c : Vec3) : basisQ5 c = residueQ (residueBasis5 c) := by
  calc
    basisQ5 c = residueQ (residueBasis5 c) + (3 : ZMod 3) * ((8) * c 0 ^ 2 + (-54) * c 2 ^ 2 + (-29) * c 3 ^ 2 + (11) * c 0 * c 1 + (17) * c 0 * c 2 + (27) * c 0 * c 3 + (6) * c 0 * c 4 + (12) * c 0 * c 5 + (4) * c 0 * c 6 + (-16) * c 0 * c 7 + (-21) * c 1 * c 2 + (-12) * c 1 * c 3 + (8) * c 1 * c 4 + (-24) * c 1 * c 7 + (-86) * c 2 * c 3 + (20) * c 2 * c 4 + (-16) * c 2 * c 5 + (-5) * c 2 * c 6 + (-61) * c 2 * c 7 + (23) * c 3 * c 4 + (-6) * c 3 * c 5 + (-2) * c 3 * c 6 + (-66) * c 3 * c 7 + (9) * c 4 * c 5 + (3) * c 4 * c 6 + (-24) * c 5 * c 7 + (-8) * c 6 * c 7) := by
      simp only [basisQ5, residueQ, residueBasis5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis5 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ5_eq (c : Vec3) : basisQ5 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 5 i : ZMod 3))) := by
  rw [basisQ5_reduced, residueBasis5_eq]

theorem basisC5_reduced (c : Vec3) : basisC5 c = residueC (residueBasis5 c) := by
  calc
    basisC5 c = residueC (residueBasis5 c) + (3 : ZMod 3) * ((4) * c 0 ^ 2 + (-6) * c 1 ^ 2 + (-60) * c 2 ^ 2 + (-44) * c 3 ^ 2 + (2) * c 4 ^ 2 + (-4) * c 0 * c 1 + (1) * c 0 * c 2 + (8) * c 0 * c 3 + (6) * c 0 * c 4 + (-8) * c 0 * c 7 + (-30) * c 1 * c 2 + (-28) * c 1 * c 3 + (-6) * c 1 * c 5 + (-2) * c 1 * c 6 + (-104) * c 2 * c 3 + (9) * c 2 * c 4 + (-15) * c 2 * c 5 + (-5) * c 2 * c 6 + (-32) * c 2 * c 7 + (11) * c 3 * c 4 + (-12) * c 3 * c 5 + (-4) * c 3 * c 6 + (-36) * c 3 * c 7 + (-6) * c 4 * c 7) := by
      simp only [basisC5, residueC, residueBasis5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis5 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC5_eq (c : Vec3) : basisC5 c =
    residueC (residueProduct c (fun i => (coefficientBasis 5 i : ZMod 3))) := by
  rw [basisC5_reduced, residueBasis5_eq]

theorem basisE5_reduced (c : Vec3) : basisE5 c = residueE (residueBasis5 c) := by
  calc
    basisE5 c = residueE (residueBasis5 c) + (3 : ZMod 3) * ((8) * c 0 ^ 2 + (41) * c 2 ^ 2 + (64) * c 3 ^ 2 + (10) * c 0 * c 1 + (35) * c 0 * c 2 + (44) * c 0 * c 3 + (6) * c 0 * c 4 + (12) * c 0 * c 5 + (4) * c 0 * c 6 + (-8) * c 0 * c 7 + (16) * c 1 * c 2 + (24) * c 1 * c 3 + (8) * c 1 * c 4 + (-8) * c 1 * c 7 + (102) * c 2 * c 3 + (19) * c 2 * c 4 + (16) * c 2 * c 5 + (6) * c 2 * c 6 + (-20) * c 2 * c 7 + (22) * c 3 * c 4 + (26) * c 3 * c 5 + (8) * c 3 * c 6 + (-25) * c 3 * c 7 + (10) * c 4 * c 5 + (3) * c 4 * c 6 + (-12) * c 5 * c 7 + (-4) * c 6 * c 7) := by
      simp only [basisE5, residueE, residueBasis5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis5 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE5_eq (c : Vec3) : basisE5 c =
    residueE (residueProduct c (fun i => (coefficientBasis 5 i : ZMod 3))) := by
  rw [basisE5_reduced, residueBasis5_eq]

theorem basisQ6_reduced (c : Vec3) : basisQ6 c = residueQ (residueBasis6 c) := by
  calc
    basisQ6 c = residueQ (residueBasis6 c) + (3 : ZMod 3) * ((-8) * c 1 ^ 2 + (-12) * c 3 ^ 2 + (-8) * c 0 * c 1 + (-4) * c 0 * c 2 + (-12) * c 0 * c 3 + (-8) * c 0 * c 4 + (-6) * c 1 * c 2 + (-20) * c 1 * c 3 + (-8) * c 1 * c 4 + (-8) * c 1 * c 5 + (-8) * c 2 * c 3 + (-2) * c 2 * c 4 + (-4) * c 2 * c 5 + (-8) * c 3 * c 4 + (-12) * c 3 * c 5 + (-8) * c 4 * c 5) := by
      simp only [basisQ6, residueQ, residueBasis6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis6 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ6_eq (c : Vec3) : basisQ6 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 6 i : ZMod 3))) := by
  rw [basisQ6_reduced, residueBasis6_eq]

theorem basisC6_reduced (c : Vec3) : basisC6 c = residueC (residueBasis6 c) := by
  calc
    basisC6 c = residueC (residueBasis6 c) + (3 : ZMod 3) * ((-1) * c 2 ^ 2 + (-3) * c 3 ^ 2 + (-4) * c 0 * c 2 + (-2) * c 1 * c 2 + (-2) * c 1 * c 3 + (-2) * c 2 * c 3 + (2) * c 2 * c 4 + (-4) * c 2 * c 5 + (-2) * c 3 * c 4) := by
      simp only [basisC6, residueC, residueBasis6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis6 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC6_eq (c : Vec3) : basisC6 c =
    residueC (residueProduct c (fun i => (coefficientBasis 6 i : ZMod 3))) := by
  rw [basisC6_reduced, residueBasis6_eq]

theorem basisE6_reduced (c : Vec3) : basisE6 c = residueE (residueBasis6 c) := by
  calc
    basisE6 c = residueE (residueBasis6 c) + (3 : ZMod 3) * ((-4) * c 1 ^ 2 + (1) * c 2 ^ 2 + (-4) * c 3 ^ 2 + (-4) * c 0 * c 1 + (-4) * c 0 * c 2 + (-4) * c 0 * c 3 + (-4) * c 0 * c 4 + (-3) * c 1 * c 2 + (-8) * c 1 * c 3 + (-4) * c 1 * c 4 + (-4) * c 1 * c 5 + (-1) * c 2 * c 3 + (1) * c 2 * c 4 + (-4) * c 2 * c 5 + (-4) * c 3 * c 4 + (-4) * c 3 * c 5 + (-4) * c 4 * c 5) := by
      simp only [basisE6, residueE, residueBasis6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis6 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE6_eq (c : Vec3) : basisE6 c =
    residueE (residueProduct c (fun i => (coefficientBasis 6 i : ZMod 3))) := by
  rw [basisE6_reduced, residueBasis6_eq]

theorem basisQ7_reduced (c : Vec3) : basisQ7 c = residueQ (residueBasis7 c) := by
  calc
    basisQ7 c = residueQ (residueBasis7 c) + (3 : ZMod 3) * ((-4) * c 1 ^ 2 + (-6) * c 2 ^ 2 + (-8) * c 3 ^ 2 + (-8) * c 0 * c 1 + (-16) * c 0 * c 2 + (-16) * c 0 * c 3 + (-16) * c 0 * c 4 + (-11) * c 1 * c 2 + (-12) * c 1 * c 3 + (-8) * c 1 * c 4 + (-4) * c 1 * c 5 + (-15) * c 2 * c 3 + (-6) * c 2 * c 4 + (-8) * c 2 * c 5 + (-8) * c 3 * c 4 + (-8) * c 3 * c 5 + (-8) * c 4 * c 5) := by
      simp only [basisQ7, residueQ, residueBasis7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueQ (residueBasis7 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisQ7_eq (c : Vec3) : basisQ7 c =
    residueQ (residueProduct c (fun i => (coefficientBasis 7 i : ZMod 3))) := by
  rw [basisQ7_reduced, residueBasis7_eq]

theorem basisC7_reduced (c : Vec3) : basisC7 c = residueC (residueBasis7 c) := by
  calc
    basisC7 c = residueC (residueBasis7 c) + (3 : ZMod 3) * ((-5) * c 2 ^ 2 + (-9) * c 3 ^ 2 + (-2) * c 0 * c 2 + (-3) * c 1 * c 2 + (-4) * c 1 * c 3 + (-14) * c 2 * c 3 + (-4) * c 2 * c 4 + (-1) * c 2 * c 5 + (-8) * c 3 * c 4) := by
      simp only [basisC7, residueC, residueBasis7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueC (residueBasis7 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisC7_eq (c : Vec3) : basisC7 c =
    residueC (residueProduct c (fun i => (coefficientBasis 7 i : ZMod 3))) := by
  rw [basisC7_reduced, residueBasis7_eq]

theorem basisE7_reduced (c : Vec3) : basisE7 c = residueE (residueBasis7 c) := by
  calc
    basisE7 c = residueE (residueBasis7 c) + (3 : ZMod 3) * ((-2) * c 1 ^ 2 + (-4) * c 0 * c 1 + (-4) * c 0 * c 2 + (-8) * c 0 * c 4 + (-3) * c 1 * c 2 + (-2) * c 1 * c 3 + (-4) * c 1 * c 4 + (-2) * c 1 * c 5 + (-2) * c 2 * c 4 + (-2) * c 2 * c 5 + (-4) * c 3 * c 4 + (-4) * c 4 * c 5) := by
      simp only [basisE7, residueE, residueBasis7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    _ = residueE (residueBasis7 c) := by rw [show (3 : ZMod 3) = 0 by decide]; ring

theorem basisE7_eq (c : Vec3) : basisE7 c =
    residueE (residueProduct c (fun i => (coefficientBasis 7 i : ZMod 3))) := by
  rw [basisE7_reduced, residueBasis7_eq]

end DesertOctavian
