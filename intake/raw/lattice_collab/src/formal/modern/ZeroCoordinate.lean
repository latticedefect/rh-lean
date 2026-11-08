import OuterKernel

/-! Complete raw identity kernel on b₂=b₄=0 with arbitrary full eight-coordinate
multipliers. The twelve equations are division-free; their sufficiency and the
zero symmetric formula hold over every commutative ring. Necessity uses only
characteristic zero and b₀≠0, and makes no norm or other coordinate assumption. -/
namespace DesertOctavian.V154
open V134 V138 V133 V152
variable {R : Type*} [CommRing R]

/-- The twelve coupled equations, in the fixed discovery-certificate order. -/
def ZeroPaired (b a : Fin 8 → R) : Prop :=
  a 1*b 1-a 5*b 5=0 ∧
  a 1*b 5+a 5*b 1=0 ∧
  a 3*b 5+a 7*b 1=0 ∧
  a 3*b 1-a 7*b 5=0 ∧
  a 1*b 6+a 4*b 3=0 ∧
  2*a 1*b 3-a 4*b 6=0 ∧
  a 2*b 3-a 7*b 6=0 ∧
  a 2*b 6+2*a 7*b 3=0 ∧
  radialImbalance b*a 5+6*b 0*b 7*a 2=0 ∧
  radialImbalance b*a 2-4*b 0*b 7*a 5=0 ∧
  radialImbalance b*a 3-2*b 0*b 7*a 4=0 ∧
  radialImbalance b*a 4+12*b 0*b 7*a 3=0

private theorem zero_row_0 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 0 =
      (8*b 0*v 4)*(a 1*b 1-a 5*b 5) +
      (-8*b 0*v 0)*(a 1*b 5+a 5*b 1) +
      (-24*b 0*v 2)*(a 3*b 5+a 7*b 1) +
      (24*b 0*v 6)*(a 3*b 1-a 7*b 5) +
      (24*b 0*v 3)*(a 1*b 6+a 4*b 3) +
      (-12*b 0*v 6)*(2*a 1*b 3-a 4*b 6) +
      (-24*b 0*v 5)*(a 2*b 3-a 7*b 6) +
      (12*b 0*v 0)*(a 2*b 6+2*a 7*b 3) +
      (4*v 1)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (-6*v 6)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (-12*v 7)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (2*v 0)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_1 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 1 =
      (-8*b 0*v 5)*(a 1*b 1-a 5*b 5) +
      (8*b 0*v 1)*(a 1*b 5+a 5*b 1) +
      (24*b 0*v 3)*(a 3*b 5+a 7*b 1) +
      (-24*b 0*v 7)*(a 3*b 1-a 7*b 5) +
      (-12*b 0*v 2)*(a 1*b 6+a 4*b 3) +
      (12*b 0*v 7)*(2*a 1*b 3-a 4*b 6) +
      (12*b 0*v 4)*(a 2*b 3-a 7*b 6) +
      (-12*b 0*v 1)*(a 2*b 6+2*a 7*b 3) +
      (2*v 0)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (-6*v 7)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (-6*v 6)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (2*v 1)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_2 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 2 =
      (8*b 0*v 6)*(a 1*b 1-a 5*b 5) +
      (-8*b 0*v 2)*(a 1*b 5+a 5*b 1) +
      (-8*b 0*v 0)*(a 3*b 5+a 7*b 1) +
      (8*b 0*v 4)*(a 3*b 1-a 7*b 5) +
      (-8*b 0*v 1)*(a 1*b 6+a 4*b 3) +
      (4*b 0*v 4)*(2*a 1*b 3-a 4*b 6) +
      (24*b 0*v 7)*(a 2*b 3-a 7*b 6) +
      (-12*b 0*v 2)*(a 2*b 6+2*a 7*b 3) +
      (-4*v 3)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (2*v 4)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (4*v 5)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (-2*v 2)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_3 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 3 =
      (-8*b 0*v 7)*(a 1*b 1-a 5*b 5) +
      (8*b 0*v 3)*(a 1*b 5+a 5*b 1) +
      (8*b 0*v 1)*(a 3*b 5+a 7*b 1) +
      (-8*b 0*v 5)*(a 3*b 1-a 7*b 5) +
      (4*b 0*v 0)*(a 1*b 6+a 4*b 3) +
      (-4*b 0*v 5)*(2*a 1*b 3-a 4*b 6) +
      (-12*b 0*v 6)*(a 2*b 3-a 7*b 6) +
      (12*b 0*v 3)*(a 2*b 6+2*a 7*b 3) +
      (-2*v 2)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (2*v 5)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (2*v 4)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (-2*v 3)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_4 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 4 =
      (8*b 0*v 0)*(a 1*b 1-a 5*b 5) +
      (8*b 0*v 4)*(a 1*b 5+a 5*b 1) +
      (24*b 0*v 6)*(a 3*b 5+a 7*b 1) +
      (24*b 0*v 2)*(a 3*b 1-a 7*b 5) +
      (24*b 0*v 7)*(a 1*b 6+a 4*b 3) +
      (12*b 0*v 2)*(2*a 1*b 3-a 4*b 6) +
      (24*b 0*v 1)*(a 2*b 3-a 7*b 6) +
      (12*b 0*v 4)*(a 2*b 6+2*a 7*b 3) +
      (4*v 5)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (6*v 2)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (12*v 3)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (2*v 4)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_5 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 5 =
      (-8*b 0*v 1)*(a 1*b 1-a 5*b 5) +
      (-8*b 0*v 5)*(a 1*b 5+a 5*b 1) +
      (-24*b 0*v 7)*(a 3*b 5+a 7*b 1) +
      (-24*b 0*v 3)*(a 3*b 1-a 7*b 5) +
      (-12*b 0*v 6)*(a 1*b 6+a 4*b 3) +
      (-12*b 0*v 3)*(2*a 1*b 3-a 4*b 6) +
      (-12*b 0*v 0)*(a 2*b 3-a 7*b 6) +
      (-12*b 0*v 5)*(a 2*b 6+2*a 7*b 3) +
      (2*v 4)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (6*v 3)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (6*v 2)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (2*v 5)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_6 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 6 =
      (8*b 0*v 2)*(a 1*b 1-a 5*b 5) +
      (8*b 0*v 6)*(a 1*b 5+a 5*b 1) +
      (8*b 0*v 4)*(a 3*b 5+a 7*b 1) +
      (8*b 0*v 0)*(a 3*b 1-a 7*b 5) +
      (-8*b 0*v 5)*(a 1*b 6+a 4*b 3) +
      (-4*b 0*v 0)*(2*a 1*b 3-a 4*b 6) +
      (-24*b 0*v 3)*(a 2*b 3-a 7*b 6) +
      (-12*b 0*v 6)*(a 2*b 6+2*a 7*b 3) +
      (-4*v 7)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (-2*v 0)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (-4*v 1)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (-2*v 6)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_row_7 (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a v 7 =
      (-8*b 0*v 3)*(a 1*b 1-a 5*b 5) +
      (-8*b 0*v 7)*(a 1*b 5+a 5*b 1) +
      (-8*b 0*v 5)*(a 3*b 5+a 7*b 1) +
      (-8*b 0*v 1)*(a 3*b 1-a 7*b 5) +
      (4*b 0*v 4)*(a 1*b 6+a 4*b 3) +
      (4*b 0*v 1)*(2*a 1*b 3-a 4*b 6) +
      (12*b 0*v 2)*(a 2*b 3-a 7*b 6) +
      (12*b 0*v 7)*(a 2*b 6+2*a 7*b 3) +
      (-2*v 6)*(radialImbalance b*a 5+6*b 0*b 7*a 2) +
      (-2*v 1)*(radialImbalance b*a 2-4*b 0*b 7*a 5) +
      (-2*v 0)*(radialImbalance b*a 3-2*b 0*b 7*a 4) +
      (-2*v 7)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp [rawIdentitySym, outer, h, fieldMul, fieldConj, star, octConj,
    radialImbalance, h2, h4]
  ring

private theorem zero_extract_g1 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 4 = (8*b 0)*(a 1*b 1-a 5*b 5) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]

private theorem zero_extract_g2 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 4 4 = (16*b 0)*(a 1*b 5+a 5*b 1) := by
  simp only [rawIdentityConstraint, zero_row_4 b a _ h2 h4, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_extract_g3 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 2 = (-24*b 0)*(a 3*b 5+a 7*b 1) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]

private theorem zero_extract_g4 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 6-rawIdentityConstraint b a 1 7+3*rawIdentityConstraint b a 2 4-3*rawIdentityConstraint b a 3 5 = (96*b 0)*(a 3*b 1-a 7*b 5) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4, zero_row_1 b a _ h2 h4, zero_row_2 b a _ h2 h4, zero_row_3 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_extract_g5 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 3 = (24*b 0)*(a 1*b 6+a 4*b 3) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]

private theorem zero_extract_g6 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    -rawIdentityConstraint b a 0 6+rawIdentityConstraint b a 1 7+3*rawIdentityConstraint b a 2 4-3*rawIdentityConstraint b a 3 5 = (48*b 0)*(2*a 1*b 3-a 4*b 6) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4, zero_row_1 b a _ h2 h4, zero_row_2 b a _ h2 h4, zero_row_3 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_extract_g7 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 5 = (-24*b 0)*(a 2*b 3-a 7*b 6) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]

private theorem zero_extract_g8 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 5 5 = (-24*b 0)*(a 2*b 6+2*a 7*b 3) := by
  simp only [rawIdentityConstraint, zero_row_5 b a _ h2 h4, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_extract_g9 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 1 = (4)*(radialImbalance b*a 5+6*b 0*b 7*a 2) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]

private theorem zero_extract_g10 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 6+rawIdentityConstraint b a 1 7 = (-12)*(radialImbalance b*a 2-4*b 0*b 7*a 5) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4, zero_row_1 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_extract_g11 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 0 7 = (-12)*(radialImbalance b*a 3-2*b 0*b 7*a 4) := by
  simp only [rawIdentityConstraint, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]

private theorem zero_extract_g12 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentityConstraint b a 7 7 = (-4)*(radialImbalance b*a 4+12*b 0*b 7*a 3) := by
  simp only [rawIdentityConstraint, zero_row_7 b a _ h2 h4, zero_row_0 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_diagonal_pair_06 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a (coordinateBasis 0) 0+
      rawIdentitySym b a (coordinateBasis 6) 6=0 := by
  rw [zero_row_0 b a _ h2 h4, zero_row_6 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_diagonal_pair_17 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a (coordinateBasis 1) 1+
      rawIdentitySym b a (coordinateBasis 7) 7=0 := by
  rw [zero_row_1 b a _ h2 h4, zero_row_7 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_diagonal_pair_24 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a (coordinateBasis 2) 2+
      rawIdentitySym b a (coordinateBasis 4) 4=0 := by
  rw [zero_row_2 b a _ h2 h4, zero_row_4 b a _ h2 h4]
  simp [coordinateBasis]
  ring

private theorem zero_diagonal_pair_35 (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    rawIdentitySym b a (coordinateBasis 3) 3+
      rawIdentitySym b a (coordinateBasis 5) 5=0 := by
  rw [zero_row_3 b a _ h2 h4, zero_row_5 b a _ h2 h4]
  simp [coordinateBasis]
  ring

/-- The raw trace is identically zero on the face, before imposing the kernel. -/
theorem raw_zero_trace (b a : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) :
    ∑ i : Fin 8, rawIdentitySym b a (coordinateBasis i) i=0 := by
  have h06 := zero_diagonal_pair_06 b a h2 h4
  have h17 := zero_diagonal_pair_17 b a h2 h4
  have h24 := zero_diagonal_pair_24 b a h2 h4
  have h35 := zero_diagonal_pair_35 b a h2 h4
  simp [Fin.sum_univ_succ]
  change rawIdentitySym b a (coordinateBasis 0) 0+(rawIdentitySym b a (coordinateBasis 1) 1+(rawIdentitySym b a (coordinateBasis 2) 2+(rawIdentitySym b a (coordinateBasis 3) 3+(rawIdentitySym b a (coordinateBasis 4) 4+(rawIdentitySym b a (coordinateBasis 5) 5+(rawIdentitySym b a (coordinateBasis 6) 6+(rawIdentitySym b a (coordinateBasis 7) 7)))))))=0
  linear_combination h06+h17+h24+h35

/-- Exact full raw symmetric part, including every remaining zero stratum. -/
theorem raw_zero_sym (b a v : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) (ha : ZeroPaired b a) :
    rawIdentitySym b a v=0 := by
  rcases ha with ⟨h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12⟩
  funext i
  fin_cases i
  · change rawIdentitySym b a v 0=0
    rw [zero_row_0 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 1=0
    rw [zero_row_1 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 2=0
    rw [zero_row_2 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 3=0
    rw [zero_row_3 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 4=0
    rw [zero_row_4 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 5=0
    rw [zero_row_5 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 6=0
    rw [zero_row_6 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]
  · change rawIdentitySym b a v 7=0
    rw [zero_row_7 b a v h2 h4]
    simp [h1,h2a,h3,h4a,h5,h6,h7,h8,h9,h10,h11,h12]

/-- Exact signed scalar zero for the literal unnormalized operator. -/
theorem raw_zero_symmetric_formula (b a v z : Fin 8 → R)
    (h2 : b 2=0) (h4 : b 4=0) (ha : ZeroPaired b a) :
    weightedInner (rawIdentityOperator b a v) z+
      weightedInner v (rawIdentityOperator b a z)=0 := by
  rw [← rawIdentitySym_inner, raw_zero_sym b a z h2 h4 ha]
  simp [weightedInner]

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Necessity for arbitrary full eight-coordinate multipliers, without a norm premise. -/
theorem raw_zero_necessity (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (h0 : b 0≠0)
    (hs : ScalarSymmetric (rawIdentityOperator b a)) : ZeroPaired b a := by
  have hc := raw_constraints_of_scalar b a hs
  have e1 := zero_extract_g1 b a h2 h4
  simp only [hc] at e1
  have p1 : a 1*b 1-a 5*b 5=0 := (mul_eq_zero.mp e1.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e2 := zero_extract_g2 b a h2 h4
  simp only [hc] at e2
  have p2 : a 1*b 5+a 5*b 1=0 := (mul_eq_zero.mp e2.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e3 := zero_extract_g3 b a h2 h4
  simp only [hc] at e3
  have p3 : a 3*b 5+a 7*b 1=0 := (mul_eq_zero.mp e3.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e4 := zero_extract_g4 b a h2 h4
  simp only [hc, add_zero, sub_zero, mul_zero] at e4
  have p4 : a 3*b 1-a 7*b 5=0 := (mul_eq_zero.mp e4.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e5 := zero_extract_g5 b a h2 h4
  simp only [hc] at e5
  have p5 : a 1*b 6+a 4*b 3=0 := (mul_eq_zero.mp e5.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e6 := zero_extract_g6 b a h2 h4
  simp only [hc, add_zero, sub_zero, neg_zero, mul_zero] at e6
  have p6 : 2*a 1*b 3-a 4*b 6=0 := (mul_eq_zero.mp e6.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e7 := zero_extract_g7 b a h2 h4
  simp only [hc] at e7
  have p7 : a 2*b 3-a 7*b 6=0 := (mul_eq_zero.mp e7.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e8 := zero_extract_g8 b a h2 h4
  simp only [hc] at e8
  have p8 : a 2*b 6+2*a 7*b 3=0 := (mul_eq_zero.mp e8.symm).resolve_left (mul_ne_zero (by norm_num) h0)
  have e9 := zero_extract_g9 b a h2 h4
  simp only [hc] at e9
  have p9 : radialImbalance b*a 5+6*b 0*b 7*a 2=0 := (mul_eq_zero.mp e9.symm).resolve_left (by norm_num)
  have e10 := zero_extract_g10 b a h2 h4
  simp only [hc, add_zero] at e10
  have p10 : radialImbalance b*a 2-4*b 0*b 7*a 5=0 := (mul_eq_zero.mp e10.symm).resolve_left (by norm_num)
  have e11 := zero_extract_g11 b a h2 h4
  simp only [hc] at e11
  have p11 : radialImbalance b*a 3-2*b 0*b 7*a 4=0 := (mul_eq_zero.mp e11.symm).resolve_left (by norm_num)
  have e12 := zero_extract_g12 b a h2 h4
  simp only [hc] at e12
  have p12 : radialImbalance b*a 4+12*b 0*b 7*a 3=0 := (mul_eq_zero.mp e12.symm).resolve_left (by norm_num)
  exact ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩

/-- Complete coupled kernel, retaining every coordinate and all zero intersections. -/
theorem raw_zero_scalar_iff (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (h0 : b 0≠0) :
    ScalarSymmetric (rawIdentityOperator b a) ↔ ZeroPaired b a := by
  constructor
  · exact raw_zero_necessity b a h2 h4 h0
  · intro ha
    refine ⟨0,?_⟩
    intro v z
    rw [zero_mul]
    exact raw_zero_symmetric_formula b a v z h2 h4 ha

end Field
end DesertOctavian.V154
