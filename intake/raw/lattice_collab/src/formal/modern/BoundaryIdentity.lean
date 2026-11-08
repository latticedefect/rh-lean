import OuterKernel

/-! Complete division-free identity boundary kernel on b₄=0, b₀b₂≠0.
The raw symmetric formula is polynomial over every commutative ring. The iff
uses only characteristic zero and the two stated nonzero outer coordinates.
No radial imbalance or transverse sum is assumed nonzero. -/
namespace DesertOctavian.V153
open V134 V138 V133 V152
variable {R : Type*} [CommRing R]

/-- All zero strata and their intersections are retained as product equations. -/
def BoundaryConstraints (b a : Fin 8 → R) : Prop :=
  a 4=0 ∧ a 5=0 ∧ a 7=0 ∧
  a 1*b 1=0 ∧ a 1*b 3=0 ∧ a 1*b 5=0 ∧ a 1*b 6=0 ∧
  a 2*radialImbalance b=0 ∧ a 2*b 3=0 ∧ a 2*b 6=0 ∧ a 2*b 7=0 ∧
  a 3*radialImbalance b=0 ∧ a 3*b 1=0 ∧ a 3*b 5=0 ∧ a 3*b 7=0

private theorem reduced_entry_06 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 6 = -24*a 1*b 0*b 3 - 6*a 2*radialImbalance b + 24*a 3*b 0*b 1 := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb, ha4, ha5, ha7]
  ring

private theorem reduced_entry_17 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 1 7 = 24*a 1*b 0*b 3 - 6*a 2*radialImbalance b - 24*a 3*b 0*b 1 := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb, ha4, ha5, ha7]
  ring

private theorem reduced_entry_24 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 2 4 = 8*a 1*b 0*b 3 + 2*a 2*radialImbalance b + 8*a 3*b 0*b 1 := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb, ha4, ha5, ha7]
  ring

private theorem reduced_entry_35 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 3 5 = -8*a 1*b 0*b 3 + 2*a 2*radialImbalance b - 8*a 3*b 0*b 1 := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb, ha4, ha5, ha7]
  ring

private theorem reduced_04 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 4 = (8*b 0)*(a 1*b 1) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_mixed1 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    -rawIdentityConstraint b a 0 6+rawIdentityConstraint b a 1 7+
      3*rawIdentityConstraint b a 2 4-3*rawIdentityConstraint b a 3 5 = (96*b 0)*(a 1*b 3) := by
  rw [reduced_entry_06 b a hb ha4 ha5 ha7, reduced_entry_17 b a hb ha4 ha5 ha7,
    reduced_entry_24 b a hb ha4 ha5 ha7, reduced_entry_35 b a hb ha4 ha5 ha7]
  ring

private theorem reduced_44 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 4 4 = (16*b 0)*(a 1*b 5) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_03 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 3 = (24*b 0)*(a 1*b 6) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_alpha2 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 6+rawIdentityConstraint b a 1 7 = (-12)*(a 2*radialImbalance b) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb, ha4, ha5, ha7]
  ring

private theorem reduced_05 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 5 = (-24*b 0)*(a 2*b 3) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_55 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 5 5 = (-24*b 0)*(a 2*b 6) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_01 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 1 = (24*b 0)*(a 2*b 7) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_alpha3 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 7 = (-12)*(a 3*radialImbalance b) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, radialImbalance, hb, ha4, ha5, ha7]
  ring

private theorem reduced_mixed3 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 6-rawIdentityConstraint b a 1 7+
      3*rawIdentityConstraint b a 2 4-3*rawIdentityConstraint b a 3 5 = (96*b 0)*(a 3*b 1) := by
  rw [reduced_entry_06 b a hb ha4 ha5 ha7, reduced_entry_17 b a hb ha4 ha5 ha7,
    reduced_entry_24 b a hb ha4 ha5 ha7, reduced_entry_35 b a hb ha4 ha5 ha7]
  ring

private theorem reduced_02 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 0 2 = (-24*b 0)*(a 3*b 5) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem reduced_77 (b a : Fin 8 → R) (hb : b 4=0)
    (ha4 : a 4=0) (ha5 : a 5=0) (ha7 : a 7=0) :
    rawIdentityConstraint b a 7 7 = (-48*b 0)*(a 3*b 7) := by
  simp [rawIdentityConstraint, rawIdentitySym, coordinateBasis, outer, h,
    fieldMul, fieldConj, star, octConj, hb, ha4, ha5, ha7]
  ring

private theorem boundary_sym_0 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 0 = (12*a 6*b 0*b 2)*v 0 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (8*b 0*v 4) * h1 + (-24*b 0*v 6) * h2 + (-8*b 0*v 0) * h3 + (24*b 0*v 3) * h4 + (-6*v 6) * h5 + (-24*b 0*v 5) * h6 + (12*b 0*v 0) * h7 + (24*b 0*v 1) * h8 + (-12*v 7) * h9 + (24*b 0*v 6) * h10 + (-24*b 0*v 2) * h11 + (24*b 0*v 0) * h12

private theorem boundary_sym_1 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 1 = (12*a 6*b 0*b 2)*v 1 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (-8*b 0*v 5) * h1 + (24*b 0*v 7) * h2 + (8*b 0*v 1) * h3 + (-12*b 0*v 2) * h4 + (-6*v 7) * h5 + (12*b 0*v 4) * h6 + (-12*b 0*v 1) * h7 + (12*b 0*v 0) * h8 + (-6*v 6) * h9 + (-24*b 0*v 7) * h10 + (24*b 0*v 3) * h11 + (24*b 0*v 1) * h12

private theorem boundary_sym_2 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 2 = (12*a 6*b 0*b 2)*v 2 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (8*b 0*v 6) * h1 + (8*b 0*v 4) * h2 + (-8*b 0*v 2) * h3 + (-8*b 0*v 1) * h4 + (2*v 4) * h5 + (24*b 0*v 7) * h6 + (-12*b 0*v 2) * h7 + (-24*b 0*v 3) * h8 + (4*v 5) * h9 + (8*b 0*v 4) * h10 + (-8*b 0*v 0) * h11 + (-24*b 0*v 2) * h12

private theorem boundary_sym_3 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 3 = (12*a 6*b 0*b 2)*v 3 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (-8*b 0*v 7) * h1 + (-8*b 0*v 5) * h2 + (8*b 0*v 3) * h3 + (4*b 0*v 0) * h4 + (2*v 5) * h5 + (-12*b 0*v 6) * h6 + (12*b 0*v 3) * h7 + (-12*b 0*v 2) * h8 + (2*v 4) * h9 + (-8*b 0*v 5) * h10 + (8*b 0*v 1) * h11 + (-24*b 0*v 3) * h12

private theorem boundary_sym_4 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 4 = (12*a 6*b 0*b 2)*v 4 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (8*b 0*v 0) * h1 + (24*b 0*v 2) * h2 + (8*b 0*v 4) * h3 + (24*b 0*v 7) * h4 + (6*v 2) * h5 + (24*b 0*v 1) * h6 + (12*b 0*v 4) * h7 + (24*b 0*v 5) * h8 + (12*v 3) * h9 + (24*b 0*v 2) * h10 + (24*b 0*v 6) * h11 + (24*b 0*v 4) * h12

private theorem boundary_sym_5 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 5 = (12*a 6*b 0*b 2)*v 5 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (-8*b 0*v 1) * h1 + (-24*b 0*v 3) * h2 + (-8*b 0*v 5) * h3 + (-12*b 0*v 6) * h4 + (6*v 3) * h5 + (-12*b 0*v 0) * h6 + (-12*b 0*v 5) * h7 + (12*b 0*v 4) * h8 + (6*v 2) * h9 + (-24*b 0*v 3) * h10 + (-24*b 0*v 7) * h11 + (24*b 0*v 5) * h12

private theorem boundary_sym_6 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 6 = (12*a 6*b 0*b 2)*v 6 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (8*b 0*v 2) * h1 + (-8*b 0*v 0) * h2 + (8*b 0*v 6) * h3 + (-8*b 0*v 5) * h4 + (-2*v 0) * h5 + (-24*b 0*v 3) * h6 + (-12*b 0*v 6) * h7 + (-24*b 0*v 7) * h8 + (-4*v 1) * h9 + (8*b 0*v 0) * h10 + (8*b 0*v 4) * h11 + (-24*b 0*v 6) * h12

private theorem boundary_sym_7 (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v 7 = (12*a 6*b 0*b 2)*v 7 := by
  rcases ha with ⟨ha4,ha5,ha7,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    hb, ha4, ha5, ha7]
  simp only [radialImbalance, hb] at h5 h9
  linear_combination (-8*b 0*v 3) * h1 + (8*b 0*v 1) * h2 + (-8*b 0*v 7) * h3 + (4*b 0*v 4) * h4 + (-2*v 1) * h5 + (12*b 0*v 2) * h6 + (12*b 0*v 7) * h7 + (-12*b 0*v 6) * h8 + (-2*v 0) * h9 + (-8*b 0*v 1) * h10 + (-8*b 0*v 5) * h11 + (-24*b 0*v 7) * h12

/-- Exact complete raw symmetric part; valid even over rings with zero divisors. -/
theorem raw_boundary_sym (b a v : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    rawIdentitySym b a v = (12*a 6*b 0*b 2) • v := by
  funext i
  fin_cases i
  · exact boundary_sym_0 b a v hb ha
  · exact boundary_sym_1 b a v hb ha
  · exact boundary_sym_2 b a v hb ha
  · exact boundary_sym_3 b a v hb ha
  · exact boundary_sym_4 b a v hb ha
  · exact boundary_sym_5 b a v hb ha
  · exact boundary_sym_6 b a v hb ha
  · exact boundary_sym_7 b a v hb ha

/-- The exact signed scalar for the literal unnormalized operator. -/
theorem raw_boundary_symmetric_formula (b a v z : Fin 8 → R)
    (hb : b 4=0) (ha : BoundaryConstraints b a) :
    weightedInner (rawIdentityOperator b a v) z+
      weightedInner v (rawIdentityOperator b a z)=
      (12*a 6*b 0*b 2)*weightedInner v z := by
  rw [← rawIdentitySym_inner, raw_boundary_sym b a z hb ha, weightedInner_smul_right]

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Necessity for an arbitrary full eight-coordinate multiplier. -/
theorem raw_boundary_necessity (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0)
    (hs : ScalarSymmetric (rawIdentityOperator b a)) : BoundaryConstraints b a := by
  have hc := raw_constraints_of_scalar b a hs
  rcases identity_constraint_certificate b a hb with ⟨e4,e5,e7,_⟩
  simp only [hc, add_zero, mul_zero] at e4 e5 e7
  have ha4 : a 4=0 := (mul_eq_zero.mp e4.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2)
  have ha5 : a 5=0 := (mul_eq_zero.mp e5.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2)
  have ha7 : a 7=0 := (mul_eq_zero.mp e7.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h0) h2)
  have e1 := reduced_04 b a hb ha4 ha5 ha7
  simp only [hc] at e1
  have p1 : a 1*b 1=0 := (mul_eq_zero.mp e1.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e2 := reduced_mixed1 b a hb ha4 ha5 ha7
  simp only [hc, add_zero, sub_zero, neg_zero, mul_zero] at e2
  have p2 : a 1*b 3=0 := (mul_eq_zero.mp e2.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e3 := reduced_44 b a hb ha4 ha5 ha7
  simp only [hc] at e3
  have p3 : a 1*b 5=0 := (mul_eq_zero.mp e3.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e4 := reduced_03 b a hb ha4 ha5 ha7
  simp only [hc] at e4
  have p4 : a 1*b 6=0 := (mul_eq_zero.mp e4.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e5 := reduced_alpha2 b a hb ha4 ha5 ha7
  simp only [hc, add_zero] at e5
  have p5 : a 2*radialImbalance b=0 := (mul_eq_zero.mp e5.symm).resolve_left (by norm_num)
  have e6 := reduced_05 b a hb ha4 ha5 ha7
  simp only [hc] at e6
  have p6 : a 2*b 3=0 := (mul_eq_zero.mp e6.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e7 := reduced_55 b a hb ha4 ha5 ha7
  simp only [hc] at e7
  have p7 : a 2*b 6=0 := (mul_eq_zero.mp e7.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e8 := reduced_01 b a hb ha4 ha5 ha7
  simp only [hc] at e8
  have p8 : a 2*b 7=0 := (mul_eq_zero.mp e8.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e9 := reduced_alpha3 b a hb ha4 ha5 ha7
  simp only [hc] at e9
  have p9 : a 3*radialImbalance b=0 := (mul_eq_zero.mp e9.symm).resolve_left (by norm_num)
  have e10 := reduced_mixed3 b a hb ha4 ha5 ha7
  simp only [hc, add_zero, sub_zero, mul_zero] at e10
  have p10 : a 3*b 1=0 := (mul_eq_zero.mp e10.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e11 := reduced_02 b a hb ha4 ha5 ha7
  simp only [hc] at e11
  have p11 : a 3*b 5=0 := (mul_eq_zero.mp e11.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e12 := reduced_77 b a hb ha4 ha5 ha7
  simp only [hc] at e12
  have p12 : a 3*b 7=0 := (mul_eq_zero.mp e12.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  exact ⟨ha4,ha5,ha7,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩

/-- Complete division-free kernel, retaining all radial/transverse zero strata. -/
theorem raw_boundary_scalar_iff (b a : Fin 8 → K)
    (hb : b 4=0) (h0 : b 0≠0) (h2 : b 2≠0) :
    ScalarSymmetric (rawIdentityOperator b a) ↔ BoundaryConstraints b a := by
  constructor
  · exact raw_boundary_necessity b a hb h0 h2
  · intro ha
    exact ⟨12*a 6*b 0*b 2,fun v z => raw_boundary_symmetric_formula b a v z hb ha⟩

end Field
end DesertOctavian.V153
