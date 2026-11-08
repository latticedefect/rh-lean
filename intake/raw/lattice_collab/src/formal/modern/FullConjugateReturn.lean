import FullOperator
import NormAdmission

namespace DesertOctavian.V138
open V134 V135 V137

/-- The actual full-family field-unit equation, with the original field product. -/
theorem full_unit_iff {R : Type*} [CommRing R] (u w x y : R) :
    fieldMul (fullMultiplier u w x y) (fieldConj (fullMultiplier u w x y)) =
        ![1,0,0,0,0,0,0,0] ↔ (u^2+w^2)*(6*x^2+3*y^2)=1 := by
  rw [full_field_product]
  constructor
  · intro he
    exact congrFun he 0
  · intro he
    rw [he]

/-- Exact rational admission for the constructed multiplier family. The generic
kernel converse is a separate theorem; no such converse is assumed here. -/
theorem rational_full_unit_admission_iff (u w : ℚ) (hU : u^2+w^2 ≠ 0) :
    (∃ x y : ℚ,
      fieldMul (fullMultiplier u w x y) (fieldConj (fullMultiplier u w x y)) =
        ![1,0,0,0,0,0,0,0]) ↔
      ∃ r z : ℚ, u^2+w^2=r^2+2*z^2 := by
  have hc : (∃ x y : ℚ, (u^2+w^2)*(6*x^2+3*y^2)=1) ↔
      (∃ x y : ℚ, 3*(u^2+w^2)*(2*x^2+y^2)=1) := by
    constructor <;> rintro ⟨x,y,h⟩ <;> refine ⟨x,y,?_⟩ <;> linear_combination h
  simp only [full_unit_iff]
  exact hc.trans (rational_conic_admission_iff _ hU)

/-- Literal original-lattice return restrictions; neither u nor w is rounded
or rotated away. IsInteger means an integer equals the displayed real value. -/
theorem full_pair_lattice_iff (s u t w x y l k : ℝ) :
    (InOriginalLattice (fullIn s u t w x y l k) ∧
      InOriginalLattice (fullOut s u t w x y l k)) ↔
    (IsInteger (2*(-l*s)) ∧ IsInteger (l*t) ∧
      IsInteger (3*(-k*(u^2+w^2)*y)) ∧
      IsInteger (2*k*(u^2+w^2)*x-(-l*s)-(-k*(u^2+w^2)*y))) ∧
    (IsInteger (2*(-k*s)) ∧ IsInteger (-k*t) ∧
      IsInteger (3*(-l*(u^2+w^2)*y)) ∧
      IsInteger (2*l*(u^2+w^2)*x-(-k*s)-(-l*(u^2+w^2)*y))) := by
  simp only [fullIn,fullOut,slice_lattice_iff]

/-- A nonsquare-U actual outer belongs to the original physical lattice. -/
theorem full68_outer_lattice : InOriginalLattice (quaternion (3:ℝ) 1 5 4) := by
  rw [quaternion_lattice_iff]
  exact ⟨⟨3,by norm_num⟩,⟨5,by norm_num⟩,⟨2,by norm_num⟩,⟨5,by norm_num⟩⟩

theorem full68_pair_lattice :
    InOriginalLattice (fullIn (3:ℝ) 1 5 4 (1/51) (7/51) 3 0) ∧
    InOriginalLattice (fullOut (3:ℝ) 1 5 4 (1/51) (7/51) 3 0) := by
  rw [full_pair_lattice_iff]
  refine ⟨⟨⟨-18,by norm_num⟩,⟨15,by norm_num⟩,⟨0,by norm_num⟩,⟨9,by norm_num⟩⟩,
    ⟨⟨0,by norm_num⟩,⟨0,by norm_num⟩,⟨-21,by norm_num⟩,⟨9,by norm_num⟩⟩⟩

/-- An actual, admitted nonzero full-w pair; the identity holds on every input. -/
theorem full68_actual_pair (v : VecR) :
    normSq (quaternion (3:ℝ) 1 5 4)=68 ∧
    normSq (fullIn (3:ℝ) 1 5 4 (1/51) (7/51) 3 0)=306 ∧
    normSq (fullOut (3:ℝ) 1 5 4 (1/51) (7/51) 3 0)=306 ∧
    fieldNormPoly ((normSq (fullIn (3:ℝ) 1 5 4 (1/51) (7/51) 3 0))⁻¹ •
      star (fullOut (3:ℝ) 1 5 4 (1/51) (7/51) 3 0)
        (star (fullIn (3:ℝ) 1 5 4 (1/51) (7/51) 3 0)
          (normalizedActualOuter (quaternion (3:ℝ) 1 5 4) v))) = fieldNormPoly v := by
  have hb : quaternion (3:ℝ) 1 5 4 ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    norm_num [quaternion] at h0
  have hbal : (3:ℝ)^2+5^2=2*(1^2+4^2) := by norm_num
  have hxy : ((1:ℝ)^2+4^2)*(6*(1/51)^2+3*(7/51)^2)=1 := by norm_num
  have hi : fullIn (3:ℝ) 1 5 4 (1/51) (7/51) 3 0 ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    norm_num [fullIn,slice] at h0
  refine ⟨by norm_num [normSq_quaternion],?_,?_,full_swap_profile _ _ _ _ _ _ _ _ hb hbal hxy hi v⟩
  · rw [full_input_norm _ _ _ _ _ _ _ _ hbal hxy]; norm_num
  · rw [full_output_norm _ _ _ _ _ _ _ _ hbal hxy]; norm_num

/-- The admitted example cannot have a rational balanced w=0 norm match. -/
theorem full68_no_rational_reduction :
    ¬ ∃ S U T : ℚ, S^2+T^2=2*U^2 ∧
      normSq (quaternion S U T 0)=normSq (quaternion (3:ℚ) 1 5 4) := by
  apply no_rational_balanced_norm_match
  · norm_num
  · convert seventeen_admission_not_square.2.2 using 1
    norm_num

end DesertOctavian.V138
