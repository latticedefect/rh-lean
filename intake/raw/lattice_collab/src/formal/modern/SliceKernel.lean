import HyperplaneIdentity

/-! Complete raw identity kernel for the remaining supported outer slice.
Necessity begins with an arbitrary eight-coordinate multiplier and uses only
b₄ ≠ 0 and its actual nonzero norm. The polynomial converse holds in any
commutative ring; no radial determinant or positivity assumption is made. -/
namespace DesertOctavian.V156
open V133 V134 V138 V152

section Ring
variable {R : Type*} [CommRing R]

/-- The outer has exactly the permitted coordinate support, without nonzero guards. -/
def SliceOuter (b : Fin 8 → R) : Prop :=
  b 1=0 ∧ b 3=0 ∧ b 5=0 ∧ b 6=0 ∧ b 7=0

/-- Complete surviving support and its one remaining coupled equation. -/
def SliceKernel (b a : Fin 8 → R) : Prop :=
  V155.PureSupport a ∧ a 7*b 2*b 0=0

/-- The original physical norm on this outer slice. -/
theorem slice_normSq (b : Fin 8 → R) (hb : SliceOuter b) :
    normSq b=(b 0)^2+3*(b 2)^2+(b 4)^2 := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [normSq,h1,h3,h5,h6,h7]

private theorem slice_extract_g1 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 0 6=(-6)*(((b 0)^2+(b 4)^2-3*(b 2)^2)*a 2+2*b 2*b 4*a 4) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_extract_g2 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 2 2=(4)*(6*b 2*b 4*a 2-((b 0)^2+(b 4)^2-3*(b 2)^2)*a 4) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_extract_g3 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 0 7=(-12)*(((b 0)^2+(b 4)^2-3*(b 2)^2)*a 3+2*b 2*b 4*a 5) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_extract_g4 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 2 3-rawIdentityConstraint b a 0 1=(8)*(6*b 2*b 4*a 3-((b 0)^2+(b 4)^2-3*(b 2)^2)*a 5) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_extract_g5 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 0 2=(12)*(a 4*b 2*b 0) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_extract_g6 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 0 3=(24)*(a 5*b 2*b 0) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_extract_g7 (b a : Fin 8 → R) (hb : SliceOuter b) :
    rawIdentityConstraint b a 0 1+rawIdentityConstraint b a 2 3=(48)*(a 7*b 2*b 0) := by
  rcases hb with ⟨h1,h3,h5,h6,h7⟩
  simp [rawIdentityConstraint,rawIdentitySym,coordinateBasis,outer,h,
    fieldMul,fieldConj,star,octConj,h1,h3,h5,h6,h7]
  ring

private theorem slice_sym_row_0 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 0=(12*a 6*b 0*b 2)*v 0 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 24*v 1*ha7

private theorem slice_sym_row_1 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 1=(12*a 6*b 0*b 2)*v 1 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 12*v 0*ha7

private theorem slice_sym_row_2 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 2=(12*a 6*b 0*b 2)*v 2 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 24*v 3*ha7

private theorem slice_sym_row_3 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 3=(12*a 6*b 0*b 2)*v 3 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 12*v 2*ha7

private theorem slice_sym_row_4 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 4=(12*a 6*b 0*b 2)*v 4 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 24*v 5*ha7

private theorem slice_sym_row_5 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 5=(12*a 6*b 0*b 2)*v 5 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 12*v 4*ha7

private theorem slice_sym_row_6 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 6=(12*a 6*b 0*b 2)*v 6 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 24*v 7*ha7

private theorem slice_sym_row_7 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v 7=(12*a 6*b 0*b 2)*v 7 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨⟨ha2,ha3,ha4,ha5⟩,ha7⟩
  simp [rawIdentitySym,outer,h,fieldMul,fieldConj,star,octConj,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination 12*v 6*ha7

/-- The exact symmetric part before normalization, including every zero intersection. -/
theorem raw_slice_sym (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    rawIdentitySym b a v=(12*a 6*b 0*b 2) • v := by
  funext i
  fin_cases i
  · exact slice_sym_row_0 b a v hb ha
  · exact slice_sym_row_1 b a v hb ha
  · exact slice_sym_row_2 b a v hb ha
  · exact slice_sym_row_3 b a v hb ha
  · exact slice_sym_row_4 b a v hb ha
  · exact slice_sym_row_5 b a v hb ha
  · exact slice_sym_row_6 b a v hb ha
  · exact slice_sym_row_7 b a v hb ha

/-- Exact signed bilinear scalar for the original unnormalized identity operator. -/
theorem raw_slice_symmetric_formula (b a v z : Fin 8 → R)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    weightedInner (rawIdentityOperator b a v) z+
      weightedInner v (rawIdentityOperator b a z)=
      (12*a 6*b 0*b 2)*weightedInner v z := by
  rw [← rawIdentitySym_inner,raw_slice_sym b a z hb ha,weightedInner_smul_right]

end Ring

section Field
variable {K : Type*} [Field K]

/-- Polynomial elimination retains all zero and determinant-degenerate intersections. -/
private theorem slice_pair_vanish (s r t x y : K)
    (ht : t≠0) (hq : s^2+3*r^2+t^2≠0)
    (h1 : (s^2+t^2-3*r^2)*x+2*r*t*y=0)
    (h2 : 6*r*t*x-(s^2+t^2-3*r^2)*y=0)
    (h5 : y*r*s=0) : x=0 ∧ y=0 := by
  have hx : t*(s^2+3*r^2+t^2)^2*x=0 := by
    linear_combination t*(s^2+t^2-3*r^2)*h1+
      (2*r*(s^2+t^2))*h2+(2*(s^2+t^2-3*r^2)*s)*h5
  have hy : (s^2+3*r^2+t^2)^2*y=0 := by
    linear_combination (6*r*t)*h1-(s^2+t^2-3*r^2)*h2+(12*r*s)*h5
  exact ⟨(mul_eq_zero.mp hx).resolve_left (mul_ne_zero ht (pow_ne_zero 2 hq)),
    (mul_eq_zero.mp hy).resolve_left (pow_ne_zero 2 hq)⟩

variable [CharZero K]

/-- Necessity extracts actual entries before imposing any multiplier support. -/
theorem raw_slice_necessity (b a : Fin 8 → K)
    (hb : SliceOuter b) (h4 : b 4≠0) (hq : normSq b≠0)
    (hs : ScalarSymmetric (rawIdentityOperator b a)) : SliceKernel b a := by
  have hc := raw_constraints_of_scalar b a hs
  have e1 := slice_extract_g1 b a hb
  simp only [hc] at e1
  have p1 : ((b 0)^2+(b 4)^2-3*(b 2)^2)*a 2+2*b 2*b 4*a 4=0 :=
    (mul_eq_zero.mp e1.symm).resolve_left (by norm_num)
  have e2 := slice_extract_g2 b a hb
  simp only [hc] at e2
  have p2 : 6*b 2*b 4*a 2-((b 0)^2+(b 4)^2-3*(b 2)^2)*a 4=0 :=
    (mul_eq_zero.mp e2.symm).resolve_left (by norm_num)
  have e3 := slice_extract_g3 b a hb
  simp only [hc] at e3
  have p3 : ((b 0)^2+(b 4)^2-3*(b 2)^2)*a 3+2*b 2*b 4*a 5=0 :=
    (mul_eq_zero.mp e3.symm).resolve_left (by norm_num)
  have e4 := slice_extract_g4 b a hb
  simp only [hc,sub_zero] at e4
  have p4 : 6*b 2*b 4*a 3-((b 0)^2+(b 4)^2-3*(b 2)^2)*a 5=0 :=
    (mul_eq_zero.mp e4.symm).resolve_left (by norm_num)
  have e5 := slice_extract_g5 b a hb
  simp only [hc] at e5
  have p5 : a 4*b 2*b 0=0 :=
    (mul_eq_zero.mp e5.symm).resolve_left (by norm_num)
  have e6 := slice_extract_g6 b a hb
  simp only [hc] at e6
  have p6 : a 5*b 2*b 0=0 :=
    (mul_eq_zero.mp e6.symm).resolve_left (by norm_num)
  have e7 := slice_extract_g7 b a hb
  simp only [hc,add_zero] at e7
  have p7 : a 7*b 2*b 0=0 :=
    (mul_eq_zero.mp e7.symm).resolve_left (by norm_num)
  have hqn : (b 0)^2+3*(b 2)^2+(b 4)^2≠0 := by
    rwa [slice_normSq b hb] at hq
  rcases slice_pair_vanish (b 0) (b 2) (b 4) (a 2) (a 4) h4 hqn p1 p2 p5 with ⟨ha2,ha4⟩
  rcases slice_pair_vanish (b 0) (b 2) (b 4) (a 3) (a 5) h4 hqn p3 p4 p6 with ⟨ha3,ha5⟩
  exact ⟨⟨ha2,ha3,ha4,ha5⟩,p7⟩

/-- Complete raw kernel over characteristic-zero fields, with all multiplier coordinates free. -/
theorem raw_slice_scalar_iff (b a : Fin 8 → K)
    (hb : SliceOuter b) (h4 : b 4≠0) (hq : normSq b≠0) :
    ScalarSymmetric (rawIdentityOperator b a) ↔ SliceKernel b a := by
  constructor
  · exact raw_slice_necessity b a hb h4 hq
  · intro ha
    exact ⟨12*a 6*b 0*b 2,fun v z => raw_slice_symmetric_formula b a v z hb ha⟩

end Field
end DesertOctavian.V156
