import ZeroDecoupling

namespace DesertOctavian.V154
open V133 V134 V138

/-- Repackage the preserved full field-product theorem, with every coordinate retained. -/
theorem fieldUnit_iff_modulus {R : Type*} [Field R] (a : Fin 8 → R) :
    FieldUnit a ↔ normSq a=1 ∧ cm2 a=0 ∧ cm3 a=0 ∧ cm6 a=0 := by
  unfold FieldUnit
  rw [fieldModulus_coordinates]
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩
    rw [h0,h1,h2,h3]

section Field
variable {K : Type*} [Field K]

private theorem scalar_smul_iff (r : K) (hr : r≠0)
    (T : (Fin 8 → K) → (Fin 8 → K)) :
    ScalarSymmetric (fun v => r • T v) ↔ ScalarSymmetric T := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c/r,?_⟩
    intro v z
    have hh := hc v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add] at hh
    apply mul_left_cancel₀ hr
    rw [hh]
    field_simp
  · rintro ⟨c,hc⟩
    refine ⟨r*c,?_⟩
    intro v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add, hc]
    ring

/-- Preserve the explicit nonzero norm when passing to the actual normalized operator. -/
theorem actual_identity_scalar_iff_raw (b a : Fin 8 → K) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔
      ScalarSymmetric (V152.rawIdentityOperator b a) := by
  have hop : V151.admissionOperator b a true true true =
      fun v => (normSq b)⁻¹ • V152.rawIdentityOperator b a v :=
    funext (V152.admissionOperator_identity b a)
  rw [hop, scalar_smul_iff _ (inv_ne_zero hq)]

end Field

/-- The original three modulus readers simplify because cross-group products vanish. -/
theorem zero_cross_moduli {R : Type*} [CommRing R] (a : Fin 8 → R)
    (ha : ZeroCrossProducts a) :
    cm2 a=2*(a 0*a 1+3*a 6*a 7) ∧
    cm3 a=2*(a 0*a 2+a 4*a 6) ∧
    cm6 a=2*(a 0*a 3+a 5*a 6) := by
  rcases ha with ⟨h12,h14,h72,h74,h13,h15,h73,h75,h23,h25,h43,h45⟩
  refine ⟨?_,?_,?_⟩
  · unfold cm2
    linear_combination 6*h23+2*h45
  · unfold cm3
    linear_combination 4*h13+4*h75
  · unfold cm6
    linear_combination 2*h12+2*h74

section CharacteristicZero
variable {K : Type*} [Field K] [CharZero K]

/-- Complete actual identity kernel on the zero-coordinate face. -/
theorem actual_zero_scalar_iff (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (h0 : b 0≠0) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔ ZeroProducts b a := by
  rw [actual_identity_scalar_iff_raw b a hq,raw_zero_scalar_iff b a h2 h4 h0,
    paired_iff_products b a h2 h4 hq]

/-- The full field-unit equations retain all surviving coordinates and cross terms. -/
theorem zero_fieldUnit_iff (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0) (ha : ZeroProducts b a) :
    FieldUnit a ↔ normSq a=1 ∧ a 0*a 1+3*a 6*a 7=0 ∧
      a 0*a 2+a 4*a 6=0 ∧ a 0*a 3+a 5*a 6=0 := by
  rcases zero_cross_moduli a (products_cross b a h2 h4 hq ha) with ⟨hc2,hc3,hc6⟩
  rw [fieldUnit_iff_modulus,hc2,hc3,hc6]
  have htwo : (2:K)≠0 := by norm_num
  simp only [mul_eq_zero,htwo,false_or]

/-- Scalar-adjoint and full field-unit admission, with no chosen-support premise. -/
theorem actual_zero_fieldUnit_iff (b a : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (h0 : b 0≠0) (hq : normSq b≠0) :
    (ScalarSymmetric (V151.admissionOperator b a true true true) ∧ FieldUnit a) ↔
      ZeroProducts b a ∧ normSq a=1 ∧ a 0*a 1+3*a 6*a 7=0 ∧
      a 0*a 2+a 4*a 6=0 ∧ a 0*a 3+a 5*a 6=0 := by
  rw [actual_zero_scalar_iff b a h2 h4 h0 hq]
  constructor
  · rintro ⟨hp,hu⟩
    exact ⟨hp,(zero_fieldUnit_iff b a h2 h4 hq hp).mp hu⟩
  · rintro ⟨hp,hu⟩
    exact ⟨hp,(zero_fieldUnit_iff b a h2 h4 hq hp).mpr hu⟩

/-- Every admitted actual operator on this face has zero symmetric part. -/
theorem actual_zero_symmetric_formula (b a v z : Fin 8 → K)
    (h2 : b 2=0) (h4 : b 4=0) (hq : normSq b≠0) (ha : ZeroProducts b a) :
    weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=0 := by
  rw [V152.admissionOperator_identity,V152.admissionOperator_identity,
    weightedInner_smul_left,weightedInner_smul_right,← mul_add,
    raw_zero_symmetric_formula b a v z h2 h4
      ((paired_iff_products b a h2 h4 hq).mpr ha),mul_zero]

end CharacteristicZero

/-- An outer in the new {3,5} multiplier sector. -/
def sector35Outer : VecQ := ![3,0,0,1,0,0,1,0]
def sector35Unit : VecQ := ![1/3,0,0,0,0,2/3,0,0]

/-- An outer in the {1,7} multiplier sector, with b0 nonzero. -/
def sector17Outer : VecQ := ![1,0,0,0,0,0,0,1]
def sector17Unit : VecQ := ![5/7,0,0,0,0,0,0,2/7]

private theorem sector35_values :
    sector35Outer 0=3 ∧ sector35Outer 1=0 ∧ sector35Outer 2=0 ∧ sector35Outer 3=1 ∧
    sector35Outer 4=0 ∧ sector35Outer 5=0 ∧ sector35Outer 6=1 ∧ sector35Outer 7=0 ∧
    sector35Unit 0=1/3 ∧ sector35Unit 1=0 ∧ sector35Unit 2=0 ∧ sector35Unit 3=0 ∧
    sector35Unit 4=0 ∧ sector35Unit 5=2/3 ∧ sector35Unit 6=0 ∧ sector35Unit 7=0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem sector17_values :
    sector17Outer 0=1 ∧ sector17Outer 1=0 ∧ sector17Outer 2=0 ∧ sector17Outer 3=0 ∧
    sector17Outer 4=0 ∧ sector17Outer 5=0 ∧ sector17Outer 6=0 ∧ sector17Outer 7=1 ∧
    sector17Unit 0=5/7 ∧ sector17Unit 1=0 ∧ sector17Unit 2=0 ∧ sector17Unit 3=0 ∧
    sector17Unit 4=0 ∧ sector17Unit 5=0 ∧ sector17Unit 6=0 ∧ sector17Unit 7=2/7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sector35_geometry : normSq sector35Outer=18 ∧ radialImbalance sector35Outer=0 := by
  rcases sector35_values with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_⟩
  norm_num [normSq,radialImbalance,b0,b1,b2,b3,b4,b5,b6,b7]

theorem sector17_geometry : normSq sector17Outer=7 ∧ radialImbalance sector17Outer= -5 := by
  rcases sector17_values with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_⟩
  norm_num [normSq,radialImbalance,b0,b1,b2,b3,b4,b5,b6,b7]

theorem sector35_products : ZeroProducts sector35Outer sector35Unit := by
  rcases sector35_values with ⟨b0,b1,b2,b3,b4,b5,b6,b7,a0,a1,a2,a3,a4,a5,a6,a7⟩
  norm_num [ZeroProducts,sector35_geometry.2,b1,b3,b5,b6,b7,a1,a2,a3,a4,a5,a7]

theorem sector17_products : ZeroProducts sector17Outer sector17Unit := by
  rcases sector17_values with ⟨b0,b1,b2,b3,b4,b5,b6,b7,a0,a1,a2,a3,a4,a5,a6,a7⟩
  norm_num [ZeroProducts,sector17_geometry.2,b1,b3,b5,b6,b7,a1,a2,a3,a4,a5,a7]

theorem sector35_admission :
    ScalarSymmetric (V151.admissionOperator sector35Outer sector35Unit true true true) ∧
      FieldUnit sector35Unit := by
  have h0 : sector35Outer 0≠0 := by change (3:ℚ)≠0; norm_num
  have hq : normSq sector35Outer≠0 := by rw [sector35_geometry.1]; norm_num
  apply (actual_zero_fieldUnit_iff _ _ rfl rfl h0 hq).mpr
  refine ⟨sector35_products,?_⟩
  rcases sector35_values with ⟨_,_,_,_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7⟩
  norm_num [normSq,a0,a1,a2,a3,a4,a5,a6,a7]

theorem sector17_admission :
    ScalarSymmetric (V151.admissionOperator sector17Outer sector17Unit true true true) ∧
      FieldUnit sector17Unit := by
  have h0 : sector17Outer 0≠0 := by change (1:ℚ)≠0; norm_num
  have hq : normSq sector17Outer≠0 := by rw [sector17_geometry.1]; norm_num
  apply (actual_zero_fieldUnit_iff _ _ rfl rfl h0 hq).mpr
  refine ⟨sector17_products,?_⟩
  rcases sector17_values with ⟨_,_,_,_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7⟩
  norm_num [normSq,a0,a1,a2,a3,a4,a5,a6,a7]

theorem sector35_beyond_generic : ¬∃ x y : ℚ, sector35Unit=V152.identityMultiplier x y := by
  rintro ⟨x,y,h⟩
  have hh := congrFun h 5
  change (2/3:ℚ)=0 at hh
  norm_num at hh

theorem sector17_beyond_generic : ¬∃ x y : ℚ, sector17Unit=V152.identityMultiplier x y := by
  rintro ⟨x,y,h⟩
  have hh := congrFun h 7
  change (2/7:ℚ)=0 at hh
  norm_num at hh

end DesertOctavian.V154
