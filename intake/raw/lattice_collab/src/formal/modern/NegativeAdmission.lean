import NegativeUnit
import NegativeBridge

namespace DesertOctavian.V146
open V134 V138 V133

variable {K : Type*} [Field K]

/-- Every interior scalar-adjoint multiplier has exactly these three alpha coordinates. -/
theorem negative_interior_constraints_iff (d : Bool) (s t : K) (a : Fin 8 → K)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    negativeConstraints d false s t a ↔ ∃ x y z, a = negativeInterior d x y z := by
  cases d <;> constructor
  · intro h
    simp [negativeConstraints,mul_eq_zero,hs,ht] at h
    refine ⟨a 6,a 7,a 0,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeInterior]
  · rintro ⟨x,y,z,rfl⟩
    simp [negativeConstraints,negativeInterior]
  · intro h
    simp [negativeConstraints,mul_eq_zero,hs,ht] at h
    refine ⟨a 2,a 3,a 4,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeInterior]
  · rintro ⟨x,y,z,rfl⟩
    simp [negativeConstraints,negativeInterior]

/-- The interior plane always satisfies the constraints, even on either boundary. -/
theorem negativeInterior_constraints (d : Bool) (s t x y z : K) :
    negativeConstraints d false s t (negativeInterior d x y z) := by
  cases d <;> simp [negativeConstraints,negativeInterior]

/-- The kappa-positive branch vanishes unless its selected outer coordinate vanishes. -/
theorem negative_positive_zero_iff (d : Bool) (s t : K) (a : Fin 8 → K)
    (hc : (if d then s else t) ≠ 0) :
    negativeConstraints d true s t a ↔ a = 0 := by
  cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hc
  all_goals constructor
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    funext n
    fin_cases n <;> simp_all
  · rintro rfl
    simp [negativeConstraints]
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    funext n
    fin_cases n <;> simp_all
  · rintro rfl
    simp [negativeConstraints]

/-- Complete kappa-positive surviving boundary plane, for either delta sign. -/
theorem negative_W_constraints_iff (d : Bool) (c : K) (a : Fin 8 → K)
    (hc : c ≠ 0) :
    negativeConstraints d true (if d then 0 else c) (if d then c else 0) a ↔
      ∃ x y z r, a = negativeW x y z r := by
  cases d <;> constructor
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    refine ⟨a 2,a 3,a 6,a 7,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeW]
  · rintro ⟨x,y,z,r,rfl⟩
    simp [negativeConstraints,negativeW]
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    refine ⟨a 2,a 3,a 6,a 7,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeW]
  · rintro ⟨x,y,z,r,rfl⟩
    simp [negativeConstraints,negativeW]

/-- Complete four-coordinate kappa-negative boundary support. -/
theorem negative_B4_constraints_iff (d : Bool) (c : K) (a : Fin 8 → K)
    (hc : c ≠ 0) :
    negativeConstraints d false (if d then 0 else c) (if d then c else 0) a ↔
      ∃ x y z r, a = negativeB4 d x y z r := by
  cases d <;> constructor
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    refine ⟨a 6,a 7,a 0,a 1,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeB4]
  · rintro ⟨x,y,z,r,rfl⟩
    simp [negativeConstraints,negativeB4]
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    refine ⟨a 2,a 3,a 4,a 5,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeB4]
  · rintro ⟨x,y,z,r,rfl⟩
    simp [negativeConstraints,negativeB4]

/-- Complete five-coordinate kappa-negative boundary support. -/
theorem negative_B5_constraints_iff (d : Bool) (c : K) (a : Fin 8 → K)
    (hc : c ≠ 0) :
    negativeConstraints d false (if d then c else 0) (if d then 0 else c) a ↔
      ∃ p r x y z, a = negativeB5 d p r x y z := by
  cases d <;> constructor
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    refine ⟨a 4,a 5,a 6,a 7,a 0,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeB5]
  · rintro ⟨p,r,x,y,z,rfl⟩
    simp [negativeConstraints,negativeB5]
  · intro h
    simp [negativeConstraints,mul_eq_zero,hc] at h
    refine ⟨a 0,a 1,a 2,a 3,a 4,?_⟩
    funext n
    fin_cases n <;> simp_all [negativeB5]
  · rintro ⟨p,r,x,y,z,rfl⟩
    simp [negativeConstraints,negativeB5]

variable [CharZero K]

/-- Full boundary unit equation; the nonscalar coordinate is retained. -/
theorem negativeW_unit_iff (U x y z r : K) :
    ScalarFieldProduct (2*U) (negativeW x y z r) ↔
      3*(x^2+z^2)+6*(y^2+r^2)=2*U ∧ x*y+z*r=0 := by
  unfold ScalarFieldProduct
  rw [negativeW_product]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1
    exact ⟨h0,(mul_eq_zero.mp h1).resolve_left (by norm_num)⟩
  · rintro ⟨h0,h1⟩
    rw [h0,h1,mul_zero]

/-- Full four-coordinate boundary unit equation, including its cross equation. -/
theorem negativeB4_unit_iff (d : Bool) (U x y z r : K) :
    ScalarFieldProduct (2*U) (negativeB4 d x y z r) ↔
      z^2+2*r^2+3*x^2+6*y^2=2*U ∧ z*r+3*x*y=0 := by
  unfold ScalarFieldProduct
  rw [negativeB4_product]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1
    exact ⟨h0,(mul_eq_zero.mp h1).resolve_left (by norm_num)⟩
  · rintro ⟨h0,h1⟩
    rw [h0,h1,mul_zero]

/-- Full five-coordinate boundary equation, retaining all three nonscalar coordinates. -/
theorem negativeB5_unit_iff (d : Bool) (U p r x y z : K) :
    ScalarFieldProduct (2*U) (negativeB5 d p r x y z) ↔
      p^2+2*r^2+3*x^2+6*y^2+z^2=2*U ∧
      p*r+3*x*y=0 ∧ p*x+2*r*y=0 ∧ p*y+r*x=0 := by
  unfold ScalarFieldProduct
  rw [negativeB5_product]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨h0,(mul_eq_zero.mp h1).resolve_left (by norm_num),
      (mul_eq_zero.mp h2).resolve_left (by norm_num),
      (mul_eq_zero.mp h3).resolve_left (by norm_num)⟩
  · rintro ⟨h0,h1,h2,h3⟩
    rw [h0,h1,h2,h3,mul_zero]

/-- A uniform full-product witness which permits either u or w to be zero. -/
theorem negativeW_witness (u w : K) :
    ScalarFieldProduct (2*(u^2+w^2))
      (negativeW (2*u/3) (w/3) (2*w/3) (-u/3)) := by
  rw [negativeW_unit_iff]
  constructor <;> ring

/-- Complete interior units, with all zero labels and the cross equation retained. -/
theorem negative_interior_units_iff (d : Bool) (s t U : K) (a : Fin 8 → K)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (ScalarFieldProduct (2*U) a ∧ negativeConstraints d false s t a) ↔
      ∃ x y z, a = negativeInterior d x y z ∧
        z^2+3*x^2+6*y^2=2*U ∧ x*y=0 := by
  constructor
  · rintro ⟨hu,hc⟩
    obtain ⟨x,y,z,rfl⟩ := (negative_interior_constraints_iff d s t a hs ht).mp hc
    exact ⟨x,y,z,rfl,(negativeInterior_unit_iff d U x y z).mp hu⟩
  · rintro ⟨x,y,z,rfl,hu⟩
    exact ⟨(negativeInterior_unit_iff d U x y z).mpr hu,
      negativeInterior_constraints d s t x y z⟩

/-- Complete kappa-positive boundary units. -/
theorem negative_W_units_iff (d : Bool) (c U : K) (a : Fin 8 → K) (hc : c ≠ 0) :
    (ScalarFieldProduct (2*U) a ∧
      negativeConstraints d true (if d then 0 else c) (if d then c else 0) a) ↔
      ∃ x y z r, a = negativeW x y z r ∧
        3*(x^2+z^2)+6*(y^2+r^2)=2*U ∧ x*y+z*r=0 := by
  constructor
  · rintro ⟨hu,ha⟩
    obtain ⟨x,y,z,r,rfl⟩ := (negative_W_constraints_iff d c a hc).mp ha
    exact ⟨x,y,z,r,rfl,(negativeW_unit_iff U x y z r).mp hu⟩
  · rintro ⟨x,y,z,r,rfl,hu⟩
    exact ⟨(negativeW_unit_iff U x y z r).mpr hu,
      (negative_W_constraints_iff d c _ hc).mpr ⟨x,y,z,r,rfl⟩⟩

/-- Complete four-plane units, without division by any multiplier coordinate. -/
theorem negative_B4_units_iff (d : Bool) (c U : K) (a : Fin 8 → K) (hc : c ≠ 0) :
    (ScalarFieldProduct (2*U) a ∧
      negativeConstraints d false (if d then 0 else c) (if d then c else 0) a) ↔
      ∃ x y z r, a = negativeB4 d x y z r ∧
        z^2+2*r^2+3*x^2+6*y^2=2*U ∧ z*r+3*x*y=0 := by
  constructor
  · rintro ⟨hu,ha⟩
    obtain ⟨x,y,z,r,rfl⟩ := (negative_B4_constraints_iff d c a hc).mp ha
    exact ⟨x,y,z,r,rfl,(negativeB4_unit_iff d U x y z r).mp hu⟩
  · rintro ⟨x,y,z,r,rfl,hu⟩
    exact ⟨(negativeB4_unit_iff d U x y z r).mpr hu,
      (negative_B4_constraints_iff d c _ hc).mpr ⟨x,y,z,r,rfl⟩⟩

/-- Complete five-plane units, retaining all three nonscalar equations. -/
theorem negative_B5_units_iff (d : Bool) (c U : K) (a : Fin 8 → K) (hc : c ≠ 0) :
    (ScalarFieldProduct (2*U) a ∧
      negativeConstraints d false (if d then c else 0) (if d then 0 else c) a) ↔
      ∃ p r x y z, a = negativeB5 d p r x y z ∧
        p^2+2*r^2+3*x^2+6*y^2+z^2=2*U ∧
        p*r+3*x*y=0 ∧ p*x+2*r*y=0 ∧ p*y+r*x=0 := by
  constructor
  · rintro ⟨hu,ha⟩
    obtain ⟨p,r,x,y,z,rfl⟩ := (negative_B5_constraints_iff d c a hc).mp ha
    exact ⟨p,r,x,y,z,rfl,(negativeB5_unit_iff d U p r x y z).mp hu⟩
  · rintro ⟨p,r,x,y,z,rfl,hu⟩
    exact ⟨(negativeB5_unit_iff d U p r x y z).mpr hu,
      (negative_B5_constraints_iff d c _ hc).mpr ⟨p,r,x,y,z,rfl⟩⟩

private theorem scalarFieldProduct_ne_zero (U : K) (a : Fin 8 → K) (hU : U ≠ 0)
    (ha : ScalarFieldProduct (2*U) a) : a ≠ 0 := by
  intro h
  rw [h] at ha
  have hh := congrFun ha 0
  simp [fieldMul,fieldConj] at hh
  exact hU hh

/-- Universal kappa-positive alpha admission, including both u/w axes. -/
theorem negative_positive_alpha_admission_iff (d : Bool) (s u t w : K)
    (hU : u^2+w^2 ≠ 0) :
    (∃ a, ScalarFieldProduct (2*(u^2+w^2)) a ∧ negativeConstraints d true s t a) ↔
      if d then s=0 else t=0 := by
  constructor
  · rintro ⟨a,hu,hc⟩
    by_contra hn
    have hz : a=0 := (negative_positive_zero_iff d s t a (by
      cases d <;> simpa using hn)).mp hc
    exact scalarFieldProduct_ne_zero (u^2+w^2) a hU hu hz
  · intro hc
    refine ⟨negativeW (2*u/3) (w/3) (2*w/3) (-u/3),negativeW_witness u w,?_⟩
    cases d <;> simp_all [negativeConstraints,negativeW]

/-- Universal kappa-negative alpha admission; balance supplies every boundary witness. -/
theorem negative_negative_alpha_admission_iff (d : Bool) (s u t w : K)
    (hb : s^2+t^2=2*(u^2+w^2)) :
    (∃ a, ScalarFieldProduct (2*(u^2+w^2)) a ∧ negativeConstraints d false s t a) ↔
      s=0 ∨ t=0 ∨ (∃ z x : K,2*(u^2+w^2)=z^2+3*x^2) ∨
        (∃ z y : K,2*(u^2+w^2)=z^2+6*y^2) := by
  constructor
  · rintro ⟨a,hu,hc⟩
    by_cases hs : s=0
    · exact Or.inl hs
    by_cases ht : t=0
    · exact Or.inr (Or.inl ht)
    obtain ⟨x,y,z,rfl⟩ := (negative_interior_constraints_iff d s t a hs ht).mp hc
    exact Or.inr (Or.inr ((negativeInterior_admission_iff d (u^2+w^2)).mp ⟨x,y,z,hu⟩))
  · rintro (hs | ht | hf)
    · refine ⟨negativeInterior d 0 0 t,?_,negativeInterior_constraints d s t 0 0 t⟩
      apply (negativeInterior_unit_iff d (u^2+w^2) 0 0 t).mpr
      exact ⟨by simpa [hs] using hb,by simp⟩
    · refine ⟨negativeInterior d 0 0 s,?_,negativeInterior_constraints d s t 0 0 s⟩
      apply (negativeInterior_unit_iff d (u^2+w^2) 0 0 s).mpr
      exact ⟨by simpa [ht] using hb,by simp⟩
    · obtain ⟨x,y,z,hu⟩ := (negativeInterior_admission_iff d (u^2+w^2)).mpr hf
      exact ⟨negativeInterior d x y z,hu,negativeInterior_constraints d s t x y z⟩

/-- A nonzero balanced rational outer automatically lies in the invertible alpha domain. -/
theorem rational_balanced_U_ne_zero (s u t w : ℚ)
    (hb : s^2+t^2=2*(u^2+w^2)) (hn : quaternion s u t w ≠ 0) :
    u^2+w^2 ≠ 0 := by
  intro hU
  have hu : u=0 := sq_eq_zero_iff.mp (show u^2=0 by nlinarith [sq_nonneg u,sq_nonneg w])
  have hw : w=0 := sq_eq_zero_iff.mp (show w^2=0 by nlinarith [sq_nonneg u,sq_nonneg w])
  have hs : s=0 := sq_eq_zero_iff.mp (show s^2=0 by nlinarith [sq_nonneg s,sq_nonneg t])
  have ht : t=0 := sq_eq_zero_iff.mp (show t^2=0 by nlinarith [sq_nonneg s,sq_nonneg t])
  apply hn
  funext n
  fin_cases n <;> simp [quaternion,hu,hw,hs,ht]

/-- Pointwise equivalence for the literal normalized operator and the full field-unit equation. -/
theorem negative_actual_unit_iff_alpha (d k : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (FieldUnit a ∧ ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) ↔
      ScalarFieldProduct (2*(u^2+w^2)) (alphaCoordinates d k u w a) ∧
        negativeConstraints d k s t (alphaCoordinates d k u w a) := by
  rw [fieldUnit_iff_alpha d k u w a hU,negative_scalar_iff_constraints d k s u t w a hb hU]

/-- The invertible alpha change preserves and reflects existence of actual admissible units. -/
theorem negative_admission_iff_alpha (d k : Bool) (s u t w : K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (∃ a, FieldUnit a ∧ ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) ↔
      ∃ a, ScalarFieldProduct (2*(u^2+w^2)) a ∧ negativeConstraints d k s t a := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨alphaCoordinates d k u w a,(negative_actual_unit_iff_alpha d k s u t w a hb hU).mp ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨alphaInverse d k u w a,?_⟩
    apply (negative_actual_unit_iff_alpha d k s u t w _ hb hU).mpr
    simpa only [alphaCoordinates_alphaInverse d k u w a hU] using ha

/-- All four negative-epsilon actual admission laws on every balanced nonzero-U field input. -/
theorem negative_admission_iff (d k : Bool) (s u t w : K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (∃ a, FieldUnit a ∧ ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) ↔
      if k then (if d then s=0 else t=0) else
        s=0 ∨ t=0 ∨ (∃ z x : K,2*(u^2+w^2)=z^2+3*x^2) ∨
          (∃ z y : K,2*(u^2+w^2)=z^2+6*y^2) := by
  rw [negative_admission_iff_alpha d k s u t w hb hU]
  cases k
  · exact negative_negative_alpha_admission_iff d s u t w hb
  · exact negative_positive_alpha_admission_iff d s u t w hU

/-- Exact same-field rescaling of the two conics; the first branch exchanges with the second. -/
theorem negative_conic_rescaling_iff (U : K) :
    ((∃ z x : K,2*U=z^2+3*x^2) ∨ (∃ z y : K,2*U=z^2+6*y^2)) ↔
      ((∃ X Z : K,U=3*X^2+2*Z^2) ∨ (∃ Y Z : K,U=6*Y^2+2*Z^2)) := by
  constructor
  · rintro (⟨z,x,h⟩ | ⟨z,y,h⟩)
    · exact Or.inr ⟨x/2,z/2,by linear_combination (1/2:K)*h⟩
    · exact Or.inl ⟨y,z/2,by linear_combination (1/2:K)*h⟩
  · rintro (⟨X,Z,h⟩ | ⟨Y,Z,h⟩)
    · exact Or.inr ⟨2*Z,X,by linear_combination 2*h⟩
    · exact Or.inl ⟨2*Z,2*Y,by linear_combination 2*h⟩

/-- Intended rational domain: balance and a nonzero actual outer suffice; no u/w exclusions. -/
theorem negative_rational_admission_iff (d k : Bool) (s u t w : ℚ)
    (hb : s^2+t^2=2*(u^2+w^2)) (hn : quaternion s u t w ≠ 0) :
    (∃ a, FieldUnit a ∧ ScalarSymmetric (negativeOperator d k (quaternion s u t w) a)) ↔
      if k then (if d then s=0 else t=0) else
        s=0 ∨ t=0 ∨ (∃ z x : ℚ,2*(u^2+w^2)=z^2+3*x^2) ∨
          (∃ z y : ℚ,2*(u^2+w^2)=z^2+6*y^2) :=
  negative_admission_iff d k s u t w hb (rational_balanced_U_ne_zero s u t w hb hn)

/-- Complete actual interior units, with labels in the same field as the original multiplier. -/
theorem negative_interior_actual_units_iff (d : Bool) (s u t w : K) (a : Fin 8 → K)
    (hb : s^2+t^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    (FieldUnit a ∧ ScalarSymmetric (negativeOperator d false (quaternion s u t w) a)) ↔
      ∃ x y z, alphaCoordinates d false u w a = negativeInterior d x y z ∧
        z^2+3*x^2+6*y^2=2*(u^2+w^2) ∧ x*y=0 := by
  rw [negative_actual_unit_iff_alpha d false s u t w a hb hU]
  exact negative_interior_units_iff d s t (u^2+w^2) _ hs ht

private theorem boundary_active_ne_zero (c u w : K)
    (hb : c^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) : c ≠ 0 := by
  intro hc
  apply hU
  rw [hc] at hb
  linear_combination (-1/2:K)*hb

/-- Complete actual kappa-positive boundary units and their nonscalar unit equation. -/
theorem negative_W_actual_units_iff (d : Bool) (c u w : K) (a : Fin 8 → K)
    (hb : c^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (FieldUnit a ∧ ScalarSymmetric
      (negativeOperator d true (quaternion (if d then 0 else c) u (if d then c else 0) w) a)) ↔
      ∃ x y z r, alphaCoordinates d true u w a = negativeW x y z r ∧
        3*(x^2+z^2)+6*(y^2+r^2)=2*(u^2+w^2) ∧ x*y+z*r=0 := by
  rw [negative_actual_unit_iff_alpha d true _ u _ w a (by cases d <;> simpa using hb) hU]
  exact negative_W_units_iff d c (u^2+w^2) _ (boundary_active_ne_zero c u w hb hU)

/-- Complete actual four-plane boundary units. -/
theorem negative_B4_actual_units_iff (d : Bool) (c u w : K) (a : Fin 8 → K)
    (hb : c^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (FieldUnit a ∧ ScalarSymmetric
      (negativeOperator d false (quaternion (if d then 0 else c) u (if d then c else 0) w) a)) ↔
      ∃ x y z r, alphaCoordinates d false u w a = negativeB4 d x y z r ∧
        z^2+2*r^2+3*x^2+6*y^2=2*(u^2+w^2) ∧ z*r+3*x*y=0 := by
  rw [negative_actual_unit_iff_alpha d false _ u _ w a (by cases d <;> simpa using hb) hU]
  exact negative_B4_units_iff d c (u^2+w^2) _ (boundary_active_ne_zero c u w hb hU)

/-- Complete actual five-plane boundary units, keeping all three cross equations. -/
theorem negative_B5_actual_units_iff (d : Bool) (c u w : K) (a : Fin 8 → K)
    (hb : c^2=2*(u^2+w^2)) (hU : u^2+w^2 ≠ 0) :
    (FieldUnit a ∧ ScalarSymmetric
      (negativeOperator d false (quaternion (if d then c else 0) u (if d then 0 else c) w) a)) ↔
      ∃ p r x y z, alphaCoordinates d false u w a = negativeB5 d p r x y z ∧
        p^2+2*r^2+3*x^2+6*y^2+z^2=2*(u^2+w^2) ∧
        p*r+3*x*y=0 ∧ p*x+2*r*y=0 ∧ p*y+r*x=0 := by
  rw [negative_actual_unit_iff_alpha d false _ u _ w a (by cases d <;> simpa using hb) hU]
  exact negative_B5_units_iff d c (u^2+w^2) _ (boundary_active_ne_zero c u w hb hU)

end DesertOctavian.V146
