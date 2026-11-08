import PrimeCore

-- Generated certificates share a fixed simplification vocabulary. Only stylistic tactic linters are disabled; proof limits are unchanged.

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unnecessarySeqFocus false



namespace PrimeProgram

open PrimeLang DesertOctavian



def context_height : ℚ := ((1001 : ℚ) / 2)

def context_cutoff : ℕ := 100000000000000000

def s_p2 : ℚ := ((2 : ℚ) / 1)

def s_p3 : ℚ := ((3 : ℚ) / 1)

def v_x2 : Expr := (Expr.lattice (![2, 0, 0, 0, 1, 0, -1, 0] : VecZ))

def v_z3 : Expr := (Expr.lattice (![0, 4, 0, -6, 1, 26, 16, 15] : VecZ))

def v_yunit : Expr := (Expr.lattice (![1, 0, 0, 0, 0, 0, 0, 0] : VecZ))

def v_radical2 : Expr := (Expr.literal ![((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)])

def v_radical3 : Expr := (Expr.literal ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)])

def v_radical6 : Expr := (Expr.literal ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)])

def v_imag : Expr := (Expr.literal ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)])

def v_one : Expr := (Expr.literal ![((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)])

def v_assoc_left : Expr := (Expr.oct (Expr.oct v_radical2 v_radical3) v_imag)

def v_assoc_right : Expr := (Expr.oct v_radical2 (Expr.oct v_radical3 v_imag))

def v_zeta24 : Expr := (Expr.literal ![((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4)])

def v_fused_unit : Expr := (Expr.add v_one (Expr.scale (-1) v_zeta24))

def v_energy2 : Expr := (Expr.add v_one v_radical2)

def v_energy3half : Expr := (Expr.scale (((1 : ℚ) / 1) / ((2 : ℚ) / 1)) (Expr.add v_radical2 v_radical6))

def v_energy6half : Expr := (Expr.add v_radical2 v_radical3)

def v_energy_product : Expr := (Expr.field (Expr.field v_energy2 v_energy3half) v_energy6half)

def v_fusion_result : Expr := (Expr.field (Expr.field v_fused_unit v_fused_unit) v_energy_product)

def v_fused_coordinates : Expr := v_fusion_result

def v_energy_modulus : Expr := (Expr.field v_energy_product (Expr.fieldConj v_energy_product))

def v_forward_endpoint : Expr := (Expr.oct v_z3 (Expr.oct v_x2 v_yunit))

def v_reverse_endpoint : Expr := (Expr.oct v_x2 (Expr.oct v_z3 v_yunit))

def s_forward_profile : ℚ := (PrimeLang.profile9 (Expr.evalQ (v_x2)) (Expr.evalQ (v_z3)) (Expr.evalQ (v_yunit)))

def s_reverse_profile : ℚ := (PrimeLang.profile9 (Expr.evalQ (v_z3)) (Expr.evalQ (v_x2)) (Expr.evalQ (v_yunit)))

def path_mixed_forward : SignedPath := ⟨"mixed_forward", true, ((1 : ℚ) / 1), (Expr.oct v_z3 (Expr.oct v_x2 v_yunit))⟩

def path_mixed_reverse : SignedPath := ⟨"mixed_reverse", false, ((1 : ℚ) / 1), (Expr.oct v_x2 (Expr.oct v_z3 v_yunit))⟩



theorem value_p2 : s_p2 = ((2 : ℚ) / 1) := by
  (try simp only [s_p2, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem prime_p2 : Nat.Prime 2 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_p3 : s_p3 = ((3 : ℚ) / 1) := by
  (try simp only [s_p3, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem prime_p3 : Nat.Prime 3 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_x2 : (Expr.evalQ (v_x2)) = ![((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_x2, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem lift_norm_x2 : Generations.normZ (latticeVec (![2, 0, 0, 0, 1, 0, -1, 0] : VecZ)) = 144 * 2 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem lift_shell_x2 : latticeVec (![2, 0, 0, 0, 1, 0, -1, 0] : VecZ) ∈ shell 2 := by
  rw [mem_shell]
  exact ⟨⟨(![2, 0, 0, 0, 1, 0, -1, 0] : VecZ), rfl⟩, lift_norm_x2⟩

theorem value_z3 : (Expr.evalQ (v_z3)) = ![((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_z3, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem lift_norm_z3 : Generations.normZ (latticeVec (![0, 4, 0, -6, 1, 26, 16, 15] : VecZ)) = 144 * 3 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem lift_shell_z3 : latticeVec (![0, 4, 0, -6, 1, 26, 16, 15] : VecZ) ∈ shell 3 := by
  rw [mem_shell]
  exact ⟨⟨(![0, 4, 0, -6, 1, 26, 16, 15] : VecZ), rfl⟩, lift_norm_z3⟩

theorem value_yunit : (Expr.evalQ (v_yunit)) = ![((1 : ℚ) / 2), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 2), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_yunit, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_x2_coordinates : (Expr.evalQ (v_x2)) = (Expr.evalQ ((Expr.literal ![((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)]))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_x2, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_z3_coordinates : (Expr.evalQ (v_z3)) = (Expr.evalQ ((Expr.literal ![((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)]))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_z3, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_witness_coordinates : (Expr.evalQ (v_yunit)) = (Expr.evalQ ((Expr.literal ![((1 : ℚ) / 2), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 2), ((0 : ℚ) / 1)]))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_witness_unit : (normSq (Expr.evalQ (v_yunit))) = ((1 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_radical2 : (Expr.evalQ (v_radical2)) = ![((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_radical2, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_radical3 : (Expr.evalQ (v_radical3)) = ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_radical3, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_radical6 : (Expr.evalQ (v_radical6)) = ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_radical6, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_imag : (Expr.evalQ (v_imag)) = ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_imag, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_one : (Expr.evalQ (v_one)) = ![((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_one, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_field_square : (Expr.evalQ ((Expr.field v_radical2 v_radical2))) = (Expr.evalQ ((Expr.scale ((2 : ℚ) / 1) v_one))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_radical2, value_one, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_octavian_square : (Expr.evalQ ((Expr.oct v_radical2 v_radical2))) = (Expr.evalQ ((Expr.scale (-((2 : ℚ) / 1)) v_one))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_radical2, value_one, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_assoc_left : (Expr.evalQ (v_assoc_left)) = ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((-1 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_assoc_left, Expr.evalQ, value_radical2, value_radical3, value_imag, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_assoc_right : (Expr.evalQ (v_assoc_right)) = ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_assoc_right, Expr.evalQ, value_radical2, value_radical3, value_imag, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_order_not_associative : (Expr.evalQ (v_assoc_left)) ≠ (Expr.evalQ (v_assoc_right)) := by
  intro h
  have hc := congrFun h (7 : Fin 8)
  (try simp only [Expr.evalQ, value_assoc_left, value_assoc_right, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk] at hc) <;> norm_num at hc

theorem check_associator_value : (Expr.evalQ ((Expr.add v_assoc_left (Expr.scale (-1) v_assoc_right)))) = (Expr.evalQ ((Expr.scale (-((2 : ℚ) / 1)) (Expr.literal ![((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((1 : ℚ) / 1)])))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_assoc_left, value_assoc_right, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_octavian_norm_rule : (normSq (Expr.evalQ ((Expr.oct v_x2 v_z3)))) = ((normSq (Expr.evalQ (v_x2))) * (normSq (Expr.evalQ (v_z3)))) := by
  (try simp only [Expr.evalQ, value_x2, value_z3, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_zeta24 : (Expr.evalQ (v_zeta24)) = ![((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4)] := by
  funext i
  fin_cases i <;> (try simp only [v_zeta24, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_fused_unit : (Expr.evalQ (v_fused_unit)) = ![((1 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4)] := by
  funext i
  fin_cases i <;> (try simp only [v_fused_unit, Expr.evalQ, value_one, value_zeta24, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_energy2 : (Expr.evalQ (v_energy2)) = ![((1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_energy2, Expr.evalQ, value_radical2, value_one, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_energy3half : (Expr.evalQ (v_energy3half)) = ![((0 : ℚ) / 1), ((1 : ℚ) / 2), ((0 : ℚ) / 1), ((1 : ℚ) / 2), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_energy3half, Expr.evalQ, value_radical2, value_radical6, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_energy6half : (Expr.evalQ (v_energy6half)) = ![((0 : ℚ) / 1), ((1 : ℚ) / 1), ((1 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_energy6half, Expr.evalQ, value_radical2, value_radical3, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_energy_product : (Expr.evalQ (v_energy_product)) = ![((4 : ℚ) / 1), ((5 : ℚ) / 2), ((2 : ℚ) / 1), ((3 : ℚ) / 2), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_energy_product, Expr.evalQ, value_energy2, value_energy3half, value_energy6half, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_fusion_result : (Expr.evalQ (v_fusion_result)) = ![((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4)] := by
  funext i
  fin_cases i <;> (try simp only [v_fusion_result, Expr.evalQ, value_fused_unit, value_energy_product, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_fusion_identity : (Expr.evalQ (v_fusion_result)) = (Expr.evalQ ((Expr.scale (-((1 : ℚ) / 1)) v_zeta24))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_zeta24, value_fusion_result, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_energy_product_coordinates : (Expr.evalQ (v_energy_product)) = (Expr.evalQ ((Expr.literal ![((4 : ℚ) / 1), ((5 : ℚ) / 2), ((2 : ℚ) / 1), ((3 : ℚ) / 2), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)]))) := by
  funext i
  fin_cases i <;> (try simp only [Expr.evalQ, value_energy_product, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_energy_product_norm : (normSq (Expr.evalQ (v_energy_product))) = ((54 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_energy_product, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_energy_product_field_norm : (fieldNormPoly (Expr.evalQ (v_energy_product))) = ((1 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_energy_product, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_field_norm_is_different : (normSq (Expr.evalQ (v_energy_product))) ≠ (((normSq (Expr.evalQ (v_energy2))) * (normSq (Expr.evalQ (v_energy3half)))) * (normSq (Expr.evalQ (v_energy6half)))) := by
  (try simp only [Expr.evalQ, value_energy2, value_energy3half, value_energy6half, value_energy_product, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_fused_norm : (normSq (Expr.evalQ (v_fusion_result))) = ((1 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_fusion_result, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_fused_coordinates : (Expr.evalQ (v_fused_coordinates)) = ![((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4), ((0 : ℚ) / 1), ((1 : ℚ) / 4), ((0 : ℚ) / 1), ((-1 : ℚ) / 4)] := by
  funext i
  fin_cases i <;> (try simp only [v_fused_coordinates, Expr.evalQ, value_fusion_result, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_energy_modulus : (Expr.evalQ (v_energy_modulus)) = ![((54 : ℚ) / 1), ((38 : ℚ) / 1), ((31 : ℚ) / 1), ((22 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1), ((0 : ℚ) / 1)] := by
  funext i
  fin_cases i <;> (try simp only [v_energy_modulus, Expr.evalQ, value_energy_product, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_forward_endpoint : (Expr.evalQ (v_forward_endpoint)) = ![((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((1 : ℚ) / 2)] := by
  funext i
  fin_cases i <;> (try simp only [v_forward_endpoint, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_reverse_endpoint : (Expr.evalQ (v_reverse_endpoint)) = ![((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((1 : ℚ) / 2)] := by
  funext i
  fin_cases i <;> (try simp only [v_reverse_endpoint, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_forward_norm : (normSq (Expr.evalQ (v_forward_endpoint))) = ((6 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_forward_endpoint, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_reverse_norm : (normSq (Expr.evalQ (v_reverse_endpoint))) = ((6 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_reverse_endpoint, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_forward_field_norm : (fieldNormPoly (Expr.evalQ (v_forward_endpoint))) = ((1 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_forward_endpoint, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_reverse_field_norm : (fieldNormPoly (Expr.evalQ (v_reverse_endpoint))) = ((1089 : ℚ) / 1) := by
  (try simp only [Expr.evalQ, value_reverse_endpoint, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem profile_domain_1 : 0 < normSq (Expr.evalQ (v_x2)) ∧ 0 < normSq (Expr.evalQ (v_z3)) ∧ normSq (Expr.evalQ (v_yunit)) = 1 := by
  (try simp only [Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_forward_profile_value : (PrimeLang.profile9 (Expr.evalQ (v_x2)) (Expr.evalQ (v_z3)) (Expr.evalQ (v_yunit))) = (((1 : ℚ) / 1) / ((144 : ℚ) / 1)) := by
  (try simp only [Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem profile_domain_2 : 0 < normSq (Expr.evalQ (v_z3)) ∧ 0 < normSq (Expr.evalQ (v_x2)) ∧ normSq (Expr.evalQ (v_yunit)) = 1 := by
  (try simp only [Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem check_reverse_profile_value : (PrimeLang.profile9 (Expr.evalQ (v_z3)) (Expr.evalQ (v_x2)) (Expr.evalQ (v_yunit))) = (((121 : ℚ) / 1) / ((16 : ℚ) / 1)) := by
  (try simp only [Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem profile_domain_3 : 0 < normSq (Expr.evalQ (v_x2)) ∧ 0 < normSq (Expr.evalQ (v_z3)) ∧ normSq (Expr.evalQ (v_yunit)) = 1 := by
  (try simp only [Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_forward_profile : s_forward_profile = ((1 : ℚ) / 144) := by
  (try simp only [s_forward_profile, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem profile_domain_4 : 0 < normSq (Expr.evalQ (v_z3)) ∧ 0 < normSq (Expr.evalQ (v_x2)) ∧ normSq (Expr.evalQ (v_yunit)) = 1 := by
  (try simp only [Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem value_reverse_profile : s_reverse_profile = ((121 : ℚ) / 16) := by
  (try simp only [s_reverse_profile, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem path_weight_mixed_forward : 0 < path_mixed_forward.weight := by
  (try simp only [path_mixed_forward, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem path_value_mixed_forward : Expr.evalQ path_mixed_forward.expr = ![((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((-1 : ℚ) / 2), ((1 : ℚ) / 2)] := by
  funext i
  fin_cases i <;> (try simp only [path_mixed_forward, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem path_weight_mixed_reverse : 0 < path_mixed_reverse.weight := by
  (try simp only [path_mixed_reverse, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem path_value_mixed_reverse : Expr.evalQ path_mixed_reverse.expr = ![((-1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((1 : ℚ) / 2), ((-1 : ℚ) / 2), ((1 : ℚ) / 2)] := by
  funext i
  fin_cases i <;> (try simp only [path_mixed_reverse, Expr.evalQ, value_x2, value_z3, value_yunit, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level2_digit_2 : Nat.Prime 2 ∧ 25 = 1 + 2 * 12 ∧ 1 < 2 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level2_digit_3 : Nat.Prime 3 ∧ 17 = 1 + 2 * 8 ∧ 1 < 2 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level2_reconstruct : (4333224817852416 : ℕ) = 6 * 26873856 ^ 2 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level2_cut : ((6 * 26873856^2 : ℕ) ≤ 100000000000000000) ↔ (26873856^2 ≤ 100000000000000000 / 6) := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level2_height : context_height / 2 = ((1001 : ℚ) / 4) := by
  (try simp only [context_height, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level4_digit_2 : Nat.Prime 2 ∧ 25 = 1 + 4 * 6 ∧ 1 < 4 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level4_digit_3 : Nat.Prime 3 ∧ 17 = 1 + 4 * 4 ∧ 1 < 4 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level4_reconstruct : (4333224817852416 : ℕ) = 6 * 5184 ^ 4 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level4_cut : ((6 * 5184^4 : ℕ) ≤ 100000000000000000) ↔ (5184^4 ≤ 100000000000000000 / 6) := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level4_height : context_height / 4 = ((1001 : ℚ) / 8) := by
  (try simp only [context_height, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level8_digit_2 : Nat.Prime 2 ∧ 25 = 1 + 8 * 3 ∧ 1 < 8 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level8_digit_3 : Nat.Prime 3 ∧ 17 = 1 + 8 * 2 ∧ 1 < 8 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level8_reconstruct : (4333224817852416 : ℕ) = 6 * 72 ^ 8 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level8_cut : ((6 * 72^8 : ℕ) ≤ 100000000000000000) ↔ (72^8 ≤ 100000000000000000 / 6) := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level8_height : context_height / 8 = ((1001 : ℚ) / 16) := by
  (try simp only [context_height, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level16_digit_2 : Nat.Prime 2 ∧ 25 = 9 + 16 * 1 ∧ 9 < 16 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level16_digit_3 : Nat.Prime 3 ∧ 17 = 1 + 16 * 1 ∧ 1 < 16 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level16_reconstruct : (4333224817852416 : ℕ) = 1536 * 6 ^ 16 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level16_cut : ((1536 * 6^16 : ℕ) ≤ 100000000000000000) ↔ (6^16 ≤ 100000000000000000 / 1536) := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level16_height : context_height / 16 = ((1001 : ℚ) / 32) := by
  (try simp only [context_height, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level24_digit_2 : Nat.Prime 2 ∧ 25 = 1 + 24 * 1 ∧ 1 < 24 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level24_digit_3 : Nat.Prime 3 ∧ 17 = 17 + 24 * 0 ∧ 17 < 24 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level24_reconstruct : (4333224817852416 : ℕ) = 258280326 * 2 ^ 24 := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level24_cut : ((258280326 * 2^24 : ℕ) ≤ 100000000000000000) ↔ (2^24 ≤ 100000000000000000 / 258280326) := by
  (try simp only [Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num

theorem root_level24_height : context_height / 24 = ((1001 : ℚ) / 48) := by
  (try simp only [context_height, Expr.evalQ, PrimeLang.profile9, PrimeLang.latticeQ, latticeVec_apply, Generations.octB, Generations.normZ, normSq, fieldNormPoly, cm2, cm3, cm6, DesertOctavian.star, fieldMul, octConj, fieldConj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]) <;> norm_num



end PrimeProgram



#print axioms PrimeProgram.context_height

#print axioms PrimeProgram.context_cutoff

#print axioms PrimeProgram.s_p2

#print axioms PrimeProgram.s_p3

#print axioms PrimeProgram.v_x2

#print axioms PrimeProgram.v_z3

#print axioms PrimeProgram.v_yunit

#print axioms PrimeProgram.v_radical2

#print axioms PrimeProgram.v_radical3

#print axioms PrimeProgram.v_radical6

#print axioms PrimeProgram.v_imag

#print axioms PrimeProgram.v_one

#print axioms PrimeProgram.v_assoc_left

#print axioms PrimeProgram.v_assoc_right

#print axioms PrimeProgram.v_zeta24

#print axioms PrimeProgram.v_fused_unit

#print axioms PrimeProgram.v_energy2

#print axioms PrimeProgram.v_energy3half

#print axioms PrimeProgram.v_energy6half

#print axioms PrimeProgram.v_energy_product

#print axioms PrimeProgram.v_fusion_result

#print axioms PrimeProgram.v_fused_coordinates

#print axioms PrimeProgram.v_energy_modulus

#print axioms PrimeProgram.v_forward_endpoint

#print axioms PrimeProgram.v_reverse_endpoint

#print axioms PrimeProgram.s_forward_profile

#print axioms PrimeProgram.s_reverse_profile

#print axioms PrimeProgram.path_mixed_forward

#print axioms PrimeProgram.path_mixed_reverse

#print axioms PrimeProgram.value_p2

#print axioms PrimeProgram.prime_p2

#print axioms PrimeProgram.value_p3

#print axioms PrimeProgram.prime_p3

#print axioms PrimeProgram.value_x2

#print axioms PrimeProgram.lift_norm_x2

#print axioms PrimeProgram.lift_shell_x2

#print axioms PrimeProgram.value_z3

#print axioms PrimeProgram.lift_norm_z3

#print axioms PrimeProgram.lift_shell_z3

#print axioms PrimeProgram.value_yunit

#print axioms PrimeProgram.check_x2_coordinates

#print axioms PrimeProgram.check_z3_coordinates

#print axioms PrimeProgram.check_witness_coordinates

#print axioms PrimeProgram.check_witness_unit

#print axioms PrimeProgram.value_radical2

#print axioms PrimeProgram.value_radical3

#print axioms PrimeProgram.value_radical6

#print axioms PrimeProgram.value_imag

#print axioms PrimeProgram.value_one

#print axioms PrimeProgram.check_field_square

#print axioms PrimeProgram.check_octavian_square

#print axioms PrimeProgram.value_assoc_left

#print axioms PrimeProgram.value_assoc_right

#print axioms PrimeProgram.check_order_not_associative

#print axioms PrimeProgram.check_associator_value

#print axioms PrimeProgram.check_octavian_norm_rule

#print axioms PrimeProgram.value_zeta24

#print axioms PrimeProgram.value_fused_unit

#print axioms PrimeProgram.value_energy2

#print axioms PrimeProgram.value_energy3half

#print axioms PrimeProgram.value_energy6half

#print axioms PrimeProgram.value_energy_product

#print axioms PrimeProgram.value_fusion_result

#print axioms PrimeProgram.check_fusion_identity

#print axioms PrimeProgram.check_energy_product_coordinates

#print axioms PrimeProgram.check_energy_product_norm

#print axioms PrimeProgram.check_energy_product_field_norm

#print axioms PrimeProgram.check_field_norm_is_different

#print axioms PrimeProgram.check_fused_norm

#print axioms PrimeProgram.value_fused_coordinates

#print axioms PrimeProgram.value_energy_modulus

#print axioms PrimeProgram.value_forward_endpoint

#print axioms PrimeProgram.value_reverse_endpoint

#print axioms PrimeProgram.check_forward_norm

#print axioms PrimeProgram.check_reverse_norm

#print axioms PrimeProgram.check_forward_field_norm

#print axioms PrimeProgram.check_reverse_field_norm

#print axioms PrimeProgram.profile_domain_1

#print axioms PrimeProgram.check_forward_profile_value

#print axioms PrimeProgram.profile_domain_2

#print axioms PrimeProgram.check_reverse_profile_value

#print axioms PrimeProgram.profile_domain_3

#print axioms PrimeProgram.value_forward_profile

#print axioms PrimeProgram.profile_domain_4

#print axioms PrimeProgram.value_reverse_profile

#print axioms PrimeProgram.path_weight_mixed_forward

#print axioms PrimeProgram.path_value_mixed_forward

#print axioms PrimeProgram.path_weight_mixed_reverse

#print axioms PrimeProgram.path_value_mixed_reverse

#print axioms PrimeProgram.root_level2_digit_2

#print axioms PrimeProgram.root_level2_digit_3

#print axioms PrimeProgram.root_level2_reconstruct

#print axioms PrimeProgram.root_level2_cut

#print axioms PrimeProgram.root_level2_height

#print axioms PrimeProgram.root_level4_digit_2

#print axioms PrimeProgram.root_level4_digit_3

#print axioms PrimeProgram.root_level4_reconstruct

#print axioms PrimeProgram.root_level4_cut

#print axioms PrimeProgram.root_level4_height

#print axioms PrimeProgram.root_level8_digit_2

#print axioms PrimeProgram.root_level8_digit_3

#print axioms PrimeProgram.root_level8_reconstruct

#print axioms PrimeProgram.root_level8_cut

#print axioms PrimeProgram.root_level8_height

#print axioms PrimeProgram.root_level16_digit_2

#print axioms PrimeProgram.root_level16_digit_3

#print axioms PrimeProgram.root_level16_reconstruct

#print axioms PrimeProgram.root_level16_cut

#print axioms PrimeProgram.root_level16_height

#print axioms PrimeProgram.root_level24_digit_2

#print axioms PrimeProgram.root_level24_digit_3

#print axioms PrimeProgram.root_level24_reconstruct

#print axioms PrimeProgram.root_level24_cut

#print axioms PrimeProgram.root_level24_height
