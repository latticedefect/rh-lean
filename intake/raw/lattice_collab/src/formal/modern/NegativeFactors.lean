import NegativeAdmission

namespace DesertOctavian.V147
open V133 V134 V138 V146

variable {R : Type*} [CommRing R]

/-- The conic tag is true for the 3-conic and false for the 6-conic. -/
def conicWeight (b : Bool) : R := if b then 3 else 6

/-- Signed alpha labels; zero parameters and the overlap of the conics remain included. -/
def conicAlpha (d b : Bool) (c z : R) : Fin 8 → R :=
  negativeInterior d (if b then c else 0) (if b then 0 else c) z

/-- The right factor, in the same coefficient ring as the original operator. -/
def negativeI (d b : Bool) (s t : R) : Fin 8 → R :=
  if d == b then ![t,0,0,0,s,0,0,0] else ![-s,0,0,0,t,0,0,0]

/-- The left factor; the delta and conic signs are retained literally. -/
def negativeJ (d b : Bool) (c z : R) : Fin 8 → R :=
  if b then ![0,0,-c,0,(if d then -z else z),0,0,0]
  else ![-z,0,0,0,0,0,0,(if d then c else -c)]

private theorem conicAlpha_operator_false_false_0 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 0 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 0 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_1 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 1 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 1 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_2 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 2 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 2 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_3 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 3 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 3 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_4 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 4 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 4 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_5 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 5 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 5 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_6 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 6 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 6 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_false_7 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false false c z) v 7 =
      ((2:R) • star (negativeJ false false c z) (star (negativeI false false s t) v)) 7 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_0 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 0 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 0 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_1 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 1 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 1 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_2 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 2 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 2 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_3 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 3 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 3 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_4 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 4 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 4 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_5 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 5 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 5 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_6 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 6 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 6 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_false_true_7 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator false false s t (conicAlpha false true c z) v 7 =
      ((2:R) • star (negativeJ false true c z) (star (negativeI false true s t) v)) 7 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_0 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 0 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 0 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_1 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 1 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 1 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_2 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 2 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 2 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_3 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 3 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 3 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_4 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 4 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 4 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_5 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 5 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 5 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_6 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 6 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 6 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_false_7 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true false c z) v 7 =
      ((2:R) • star (negativeJ true false c z) (star (negativeI true false s t) v)) 7 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_0 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 0 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 0 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_1 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 1 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 1 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_2 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 2 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 2 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_3 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 3 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 3 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_4 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 4 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 4 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_5 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 5 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 5 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_6 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 6 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 6 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

private theorem conicAlpha_operator_true_true_7 (s t c z : R) (v : Fin 8 → R) :
    alphaOperator true false s t (conicAlpha true true c z) v 7 =
      ((2:R) • star (negativeJ true true c z) (star (negativeI true true s t) v)) 7 := by
  simp [alphaOperator,conicAlpha,negativeInterior,negativeI,negativeJ,
    fieldMul,galoisMap,galoisSign,h,star]
  ring

/-- Polynomial ordered-factor identity, valid even when an outer coordinate is zero. -/
theorem conicAlpha_operator (d b : Bool) (s t c z : R) (v : Fin 8 → R) :
    alphaOperator d false s t (conicAlpha d b c z) v =
      (2:R) • star (negativeJ d b c z) (star (negativeI d b s t) v) := by
  funext n
  cases d <;> cases b <;> fin_cases n
  · exact conicAlpha_operator_false_false_0 s t c z v
  · exact conicAlpha_operator_false_false_1 s t c z v
  · exact conicAlpha_operator_false_false_2 s t c z v
  · exact conicAlpha_operator_false_false_3 s t c z v
  · exact conicAlpha_operator_false_false_4 s t c z v
  · exact conicAlpha_operator_false_false_5 s t c z v
  · exact conicAlpha_operator_false_false_6 s t c z v
  · exact conicAlpha_operator_false_false_7 s t c z v
  · exact conicAlpha_operator_false_true_0 s t c z v
  · exact conicAlpha_operator_false_true_1 s t c z v
  · exact conicAlpha_operator_false_true_2 s t c z v
  · exact conicAlpha_operator_false_true_3 s t c z v
  · exact conicAlpha_operator_false_true_4 s t c z v
  · exact conicAlpha_operator_false_true_5 s t c z v
  · exact conicAlpha_operator_false_true_6 s t c z v
  · exact conicAlpha_operator_false_true_7 s t c z v
  · exact conicAlpha_operator_true_false_0 s t c z v
  · exact conicAlpha_operator_true_false_1 s t c z v
  · exact conicAlpha_operator_true_false_2 s t c z v
  · exact conicAlpha_operator_true_false_3 s t c z v
  · exact conicAlpha_operator_true_false_4 s t c z v
  · exact conicAlpha_operator_true_false_5 s t c z v
  · exact conicAlpha_operator_true_false_6 s t c z v
  · exact conicAlpha_operator_true_false_7 s t c z v
  · exact conicAlpha_operator_true_true_0 s t c z v
  · exact conicAlpha_operator_true_true_1 s t c z v
  · exact conicAlpha_operator_true_true_2 s t c z v
  · exact conicAlpha_operator_true_true_3 s t c z v
  · exact conicAlpha_operator_true_true_4 s t c z v
  · exact conicAlpha_operator_true_true_5 s t c z v
  · exact conicAlpha_operator_true_true_6 s t c z v
  · exact conicAlpha_operator_true_true_7 s t c z v

theorem negativeI_norm (d b : Bool) (s t : R) :
    normSq (negativeI d b s t) = s^2+t^2 := by
  cases d <;> cases b <;> simp [negativeI,normSq] <;> ring

theorem negativeJ_norm (d b : Bool) (c z : R) :
    normSq (negativeJ d b c z) = z^2+conicWeight b*c^2 := by
  cases d <;> cases b <;> simp [negativeJ,conicWeight,normSq] <;> ring

theorem negative_factors_equal_norm (d b : Bool) (s t c z : R)
    (hc : z^2+conicWeight b*c^2=s^2+t^2) :
    normSq (negativeI d b s t)=s^2+t^2 ∧
      normSq (negativeJ d b c z)=s^2+t^2 := by
  exact ⟨negativeI_norm d b s t,(negativeJ_norm d b c z).trans hc⟩

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Literal normalized negative-epsilon operator, with its original outer and multiplier. -/
theorem negative_operator_factors (d b : Bool) (s u t w c z : K)
    (a v : Fin 8 → K) (hb : s^2+t^2=2*(u^2+w^2))
    (hQ : s^2+t^2≠0) (ha : alphaCoordinates d false u w a=conicAlpha d b c z) :
    negativeOperator d false (quaternion s u t w) a v =
      (s^2+t^2)⁻¹ • star (negativeJ d b c z) (star (negativeI d b s t) v) := by
  unfold negativeOperator
  rw [rawNegativeOperator_balanced d false s u t w a v hb,ha,
    conicAlpha_operator,smul_smul,normSq_quaternion]
  have hn : s^2+t^2+2*(u^2+w^2)=2*(s^2+t^2) := by
    linear_combination -hb
  rw [hn]
  congr 1
  field_simp [hQ]

/-- All admitted interior multipliers have signed conic labels over the same field. -/
theorem negative_actual_conic_labels (d : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0) (hs : s≠0) (ht : t≠0)
    (ha : FieldUnit a ∧ ScalarSymmetric (negativeOperator d false (quaternion s u t w) a)) :
    ∃ (b : Bool) (c z : K), alphaCoordinates d false u w a=conicAlpha d b c z ∧
      z^2+conicWeight b*c^2=s^2+t^2 := by
  obtain ⟨x,y,z,hα,hn,hxy⟩ :=
    (negative_interior_actual_units_iff d s u t w a hb hU hs ht).mp ha
  rcases mul_eq_zero.mp hxy with hx | hy
  · refine ⟨false,y,z,?_,?_⟩
    · simpa [conicAlpha,hx] using hα
    · simpa [conicWeight,hx,← hb] using hn
  · refine ⟨true,x,z,?_,?_⟩
    · simpa [conicAlpha,hy] using hα
    · simpa [conicWeight,hy,← hb] using hn

/-- Every signed conic label is a full actual unit and satisfies the scalar-adjoint condition. -/
theorem negative_conic_actual_unit (d b : Bool) (s u t w c z : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0)
    (ha : alphaCoordinates d false u w a=conicAlpha d b c z)
    (hc : z^2+conicWeight b*c^2=s^2+t^2) :
    FieldUnit a ∧ ScalarSymmetric (negativeOperator d false (quaternion s u t w) a) := by
  apply (negative_actual_unit_iff_alpha d false s u t w a hb hU).mpr
  rw [ha]
  refine ⟨?_,negativeInterior_constraints d s t _ _ z⟩
  apply (negativeInterior_unit_iff d (u^2+w^2) _ _ z).mpr
  cases b <;> simp_all [conicAlpha,conicWeight]

/-- Complete actual-unit classification by the two signed conics; no root extension is used. -/
theorem negative_actual_conic_iff (d : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0) (hs : s≠0) (ht : t≠0) :
    (FieldUnit a ∧ ScalarSymmetric (negativeOperator d false (quaternion s u t w) a)) ↔
    ∃ (b : Bool) (c z : K), alphaCoordinates d false u w a=conicAlpha d b c z ∧
      z^2+conicWeight b*c^2=s^2+t^2 := by
  constructor
  · exact negative_actual_conic_labels d s u t w a hb hU hs ht
  · rintro ⟨b,c,z,ha,hc⟩
    exact negative_conic_actual_unit d b s u t w c z a hb hU ha hc

/-- The positive kappa sign is excluded for every actual admitted interior multiplier. -/
theorem negative_interior_kappa (d k : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0) (hs : s≠0) (ht : t≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) :
    k=false := by
  cases k
  · rfl
  · have hh := (negative_admission_iff d true s u t w hb hU).mp ⟨a,hu,hk⟩
    cases d <;> simp_all

/-- Same-field explicit witnesses for every admitted interior multiplier. -/
theorem negative_actual_factorization (d : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0) (hs : s≠0) (ht : t≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d false (quaternion s u t w) a)) :
    ∃ (b : Bool) (c z : K), alphaCoordinates d false u w a=conicAlpha d b c z ∧
      z^2+conicWeight b*c^2=s^2+t^2 ∧
      normSq (negativeI d b s t)=s^2+t^2 ∧ normSq (negativeJ d b c z)=s^2+t^2 ∧
      ∀ v, (normSq (negativeI d b s t))⁻¹ •
        star (negativeJ d b c z) (star (negativeI d b s t) v)=
        negativeOperator d false (quaternion s u t w) a v := by
  obtain ⟨b,c,z,ha,hc⟩ := negative_actual_conic_labels d s u t w a hb hU hs ht ⟨hu,hk⟩
  have hQ : s^2+t^2≠0 := by rw [hb]; exact mul_ne_zero (by norm_num) hU
  obtain ⟨hi,hj⟩ := negative_factors_equal_norm d b s t c z hc
  refine ⟨b,c,z,ha,hc,hi,hj,?_⟩
  intro v
  rw [hi,negative_operator_factors d b s u t w c z a v hb hQ ha]

/-- Rational actual multipliers have rational ordered factors, without adjoining square roots. -/
theorem negative_rational_factorization (d : Bool) (s u t w : ℚ) (a : Fin 8 → ℚ)
    (hb : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d false (quaternion s u t w) a)) :
    ∃ (b : Bool) (c z : ℚ), alphaCoordinates d false u w a=conicAlpha d b c z ∧
      z^2+conicWeight b*c^2=s^2+t^2 ∧
      normSq (negativeI d b s t)=s^2+t^2 ∧ normSq (negativeJ d b c z)=s^2+t^2 ∧
      ∀ v, (normSq (negativeI d b s t))⁻¹ •
        star (negativeJ d b c z) (star (negativeI d b s t) v)=
        negativeOperator d false (quaternion s u t w) a v := by
  have hU : u^2+w^2≠0 := by
    intro hh
    rw [hh] at hb
    nlinarith [sq_pos_of_ne_zero hs,sq_nonneg t]
  exact negative_actual_factorization d s u t w a hb hU hs ht hu hk

end Field
end DesertOctavian.V147
