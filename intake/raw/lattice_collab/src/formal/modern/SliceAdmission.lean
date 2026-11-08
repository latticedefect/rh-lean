import SliceKernel

namespace DesertOctavian.V156
open V133 V134 V138

/-- The complete kernel on the known fixed-e6 outer locus, with disjoint guards. -/
def KnownLocusKernel {R : Type*} [CommRing R] (b a : Fin 8 → R) : Prop :=
  (b 4=0 ∧ V155.HyperplaneKernel b a) ∨ (b 4≠0 ∧ SliceKernel b a)

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- Complete actual normalized identity kernel on the remaining slice. -/
theorem actual_slice_scalar_iff (b a : Fin 8 → K)
    (hb : SliceOuter b) (h4 : b 4≠0) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔ SliceKernel b a := by
  rw [V154.actual_identity_scalar_iff_raw b a hq,raw_slice_scalar_iff b a hb h4 hq]

/-- The full field product retains the cross equation as well as physical norm one. -/
theorem slice_fieldUnit_iff (b a : Fin 8 → K) (ha : SliceKernel b a) :
    FieldUnit a ↔ normSq a=1 ∧ a 0*a 1+3*a 6*a 7=0 :=
  V155.pure_fieldUnit_iff a ha.1

/-- Both admission requirements, for an arbitrary eight-coordinate multiplier. -/
theorem actual_slice_fieldUnit_iff (b a : Fin 8 → K)
    (hb : SliceOuter b) (h4 : b 4≠0) (hq : normSq b≠0) :
    (ScalarSymmetric (V151.admissionOperator b a true true true) ∧ FieldUnit a) ↔
      SliceKernel b a ∧ normSq a=1 ∧ a 0*a 1+3*a 6*a 7=0 := by
  rw [actual_slice_scalar_iff b a hb h4 hq]
  constructor
  · rintro ⟨hk,hu⟩
    exact ⟨hk,(slice_fieldUnit_iff b a hk).mp hu⟩
  · rintro ⟨hk,hu⟩
    exact ⟨hk,(slice_fieldUnit_iff b a hk).mpr hu⟩

omit [CharZero K] in
/-- Exact symmetric scalar; no full field-unit premise is required. -/
theorem actual_slice_symmetric_formula (b a v z : Fin 8 → K)
    (hb : SliceOuter b) (ha : SliceKernel b a) :
    weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=
      (12*a 6*b 0*b 2/normSq b)*weightedInner v z := by
  rw [V152.admissionOperator_identity,V152.admissionOperator_identity,
    weightedInner_smul_left,weightedInner_smul_right,← mul_add,
    raw_slice_symmetric_formula b a v z hb ha]
  simp only [div_eq_mul_inv]
  ring

/-- The actual identity forces this unique scalar, including s=0 and r=0. -/
theorem actual_slice_scalar_value (b a : Fin 8 → K) (c : K)
    (hb : SliceOuter b) (h4 : b 4≠0) (hq : normSq b≠0)
    (hc : ∀ v z, weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=c*weightedInner v z) :
    c=12*a 6*b 0*b 2/normSq b := by
  have hk := (actual_slice_scalar_iff b a hb h4 hq).mp ⟨c,hc⟩
  have hh := actual_slice_symmetric_formula b a (coordinateBasis 0) (coordinateBasis 0) hb hk
  rw [hc] at hh
  simpa [weightedInner,coordinateBasis] using hh

/-- Join the reviewed hyperplane law to the complete remaining slice law. -/
theorem actual_known_locus_scalar_iff (b a : Fin 8 → K)
    (hb : V152.Extra6Support b) (hq : normSq b≠0) :
    ScalarSymmetric (V151.admissionOperator b a true true true) ↔ KnownLocusKernel b a := by
  have hl := (V152.support_iff_hyperplane_or_slice b).mp hb
  by_cases h4 : b 4=0
  · simpa [KnownLocusKernel,h4] using V155.actual_hyperplane_scalar_iff b a h4 hq
  · have hs : SliceOuter b := hl.resolve_left h4
    simpa [KnownLocusKernel,h4] using actual_slice_scalar_iff b a hs h4 hq

/-- One full original unit system works on both pieces of the known locus. -/
theorem known_locus_fieldUnit_iff (b a : Fin 8 → K)
    (hq : normSq b≠0) (hk : KnownLocusKernel b a) :
    FieldUnit a ↔ V155.HyperplaneUnitEquations a := by
  rcases hk with ⟨h4,hk⟩ | ⟨_,hk⟩
  · exact V155.hyperplane_fieldUnit_iff b a h4 hq hk
  · rw [slice_fieldUnit_iff b a hk]
    rcases hk.1 with ⟨h2,h3,h4,h5⟩
    simp [V155.HyperplaneUnitEquations,h2,h3,h4,h5]

/-- Complete identity scalar and full-unit admission on the known fixed-e6 locus. -/
theorem actual_known_locus_fieldUnit_iff (b a : Fin 8 → K)
    (hb : V152.Extra6Support b) (hq : normSq b≠0) :
    (ScalarSymmetric (V151.admissionOperator b a true true true) ∧ FieldUnit a) ↔
      KnownLocusKernel b a ∧ V155.HyperplaneUnitEquations a := by
  rw [actual_known_locus_scalar_iff b a hb hq]
  constructor
  · rintro ⟨hk,hu⟩
    exact ⟨hk,(known_locus_fieldUnit_iff b a hq hk).mp hu⟩
  · rintro ⟨hk,hu⟩
    exact ⟨hk,(known_locus_fieldUnit_iff b a hq hk).mpr hu⟩

/-- The two pieces share the same actual scalar formula, without a unit premise. -/
theorem actual_known_locus_symmetric_formula (b a v z : Fin 8 → K)
    (hb : V152.Extra6Support b) (hq : normSq b≠0) (hk : KnownLocusKernel b a) :
    weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=
      (12*a 6*b 0*b 2/normSq b)*weightedInner v z := by
  rcases hk with ⟨h4,hk⟩ | ⟨h4,hk⟩
  · exact V155.actual_hyperplane_symmetric_formula b a v z h4 hq hk
  · have hs : SliceOuter b := ((V152.support_iff_hyperplane_or_slice b).mp hb).resolve_left h4
    exact actual_slice_symmetric_formula b a v z hs hk

/-- The actual scalar is uniquely determined throughout the known fixed-e6 locus. -/
theorem actual_known_locus_scalar_value (b a : Fin 8 → K) (c : K)
    (hb : V152.Extra6Support b) (hq : normSq b≠0)
    (hc : ∀ v z, weightedInner (V151.admissionOperator b a true true true v) z+
      weightedInner v (V151.admissionOperator b a true true true z)=c*weightedInner v z) :
    c=12*a 6*b 0*b 2/normSq b := by
  have hk := (actual_known_locus_scalar_iff b a hb hq).mp ⟨c,hc⟩
  have hh := actual_known_locus_symmetric_formula b a (coordinateBasis 0) (coordinateBasis 0) hb hq hk
  rw [hc] at hh
  simpa [weightedInner,coordinateBasis] using hh

end Field
end DesertOctavian.V156
