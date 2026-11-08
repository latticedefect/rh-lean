import GenericArithmetic
import GenericActual
import GenericMesh

namespace DesertOctavian.V141
open V134 V135 V137 V138

/-- Complete generic rational actual-unit return arithmetic. The primitive
content, integer norm forms and mesh are conclusions from the original
operator hypotheses. All real represented pairs and both signs are retained. -/
theorem generic_actual_return_law (s u t w : ℚ) (a : Fin 8 → ℚ)
    (hbal : s^2+t^2=2*(u^2+w^2)) (hs : s≠0) (ht : t≠0)
    (hscalar : ScalarSymmetric (normalizedConjugateOperator (quaternion s u t w) a))
    (hunit : FieldUnit a) :
    ∃ x y g : ℚ, g≠0 ∧ a=fullMultiplier u w x y ∧
    ∃ S B C D : ℤ,
      s=g*S ∧ t=g*B ∧ 3*(u^2+w^2)*y=g*C ∧ (u^2+w^2)*(2*x+y)=g*D ∧
      (∃ p q r v : ℤ, p*(2*S)+q*B+r*C+v*(2*D)=1) ∧
      S^2+B^2=(C-D)^2+2*D^2 ∧ 0<S^2+B^2 ∧
      (∀ i j : VecR, i≠0 →
        (((∀ v, (normSq i)⁻¹ • star j (star i v)=normalizedConjugateOperator
          (genericRatCast (quaternion s u t w)) (genericRatCast a) v) ∧
          InOriginalLattice i ∧ InOriginalLattice j) ↔
          ∃ m n : ℤ, i=genericMeshInput s u t w x y g m n ∧
            j=genericMeshOutput s u t w x y g m n)) ∧
      (∀ m n : ℤ,
        normSq (genericMeshInput s u t w x y g m n)=
          (S^2+B^2:ℤ)*((m:ℝ)^2+(n:ℝ)^2) ∧
        normSq (genericMeshOutput s u t w x y g m n)=
          (S^2+B^2:ℤ)*((m:ℝ)^2+(n:ℝ)^2)) ∧
      V139.IsReturnMinimum
        (normalizedConjugateOperator (genericRatCast (quaternion s u t w)) (genericRatCast a))
        (S^2+B^2:ℤ) := by
  obtain ⟨x,y,ha,hxy,hop⟩ := generic_actual_multiplier s u t w a hbal hs ht hscalar hunit
  obtain ⟨g,hg,S,B,C,D,hS,hB,hC,hD,hbez,hdual,hpos,hcoef,hmesh⟩ :=
    rational_generic_data s u t w x y hs hbal hxy
  have hgr : (g:ℝ)≠0 := by exact_mod_cast hg
  have hsr : (s:ℝ)≠0 := by exact_mod_cast hs
  have hbr : (s:ℝ)^2+(t:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by exact_mod_cast hbal
  have hxr : ((u:ℝ)^2+(w:ℝ)^2)*(6*(x:ℝ)^2+3*(y:ℝ)^2)=1 := by exact_mod_cast hxy
  have hb : quaternion (s:ℝ) (u:ℝ) (t:ℝ) (w:ℝ)≠0 := by
    intro hz
    have h0 := congrFun hz 0
    simp only [quaternion,Matrix.cons_val_zero,Pi.zero_apply] at h0
    exact hsr h0
  refine ⟨x,y,g,hg,ha,S,B,C,D,hS,hB,hC,hD,hbez,hdual,hpos,?_,?_,?_⟩
  · intro i j hi
    simpa only [hop] using generic_lattice_return_iff s u t w x y g hb hbr hxr hmesh i j hi
  · intro m n
    simpa only [hcoef] using generic_mesh_norms s u t w x y g m n hbr hxr
  · simpa only [V139.IsReturnMinimum,hop,hcoef] using
      generic_return_minimum s u t w x y g hgr hb hbr hxr hmesh

/-- The earlier norm-306 pair belongs to an operator with attained minimum 34. -/
theorem generic34_minimum :
    V139.IsReturnMinimum (fullOperator (quaternion (3:ℝ) 1 5 4) 1 4 (1/51) (7/51)) 34 := by
  have hb : quaternion (3:ℝ) 1 5 4≠0 := by
    intro hz
    have hh := congrFun hz 0
    norm_num [quaternion] at hh
  have hc (z : ℝ) :
      (IsInteger (2*3*z) ∧ IsInteger (5*z) ∧ IsInteger (3*(1^2+4^2)*(7/51)*z) ∧
        IsInteger (2*(1^2+4^2)*(2*(1/51)+7/51)*z)) ↔ IsInteger (1*z) := by
    have hh := bezout_four_integrality_iff 6 5 7 6 0 3 (-2) 0 (by norm_num) z
    convert hh using 1 <;> norm_num [mul_comm]
  have hm (l k : ℝ) := generic_square_mesh_iff 3 1 5 4 (1/51) (7/51) 1 l k
    (by norm_num) hc ⟨3,by norm_num⟩ ⟨3,by norm_num⟩
  have hh := generic_return_minimum 3 1 5 4 (1/51) (7/51) 1 (by norm_num) hb
    (by norm_num) (by norm_num) hm
  convert hh using 1; norm_num

/-- Half-integral outer coordinates admit an odd attained generic minimum. -/
theorem generic17_minimum :
    V139.IsReturnMinimum (fullOperator (quaternion (1:ℝ) (5/2) 4 (3/2))
      (5/2) (3/2) (1/51) (10/51)) 17 := by
  have hb : quaternion (1:ℝ) (5/2) 4 (3/2)≠0 := by
    intro hz
    have hh := congrFun hz 0
    norm_num [quaternion] at hh
  have hc (z : ℝ) :
      (IsInteger (2*1*z) ∧ IsInteger (4*z) ∧
        IsInteger (3*((5/2)^2+(3/2)^2)*(10/51)*z) ∧
        IsInteger (2*((5/2)^2+(3/2)^2)*(2*(1/51)+10/51)*z)) ↔ IsInteger (1*z) := by
    have hh := bezout_four_integrality_iff 2 4 5 4 0 (-1) 1 0 (by norm_num) z
    convert hh using 1 <;> norm_num [mul_comm]
  have hm (l k : ℝ) := generic_square_mesh_iff 1 (5/2) 4 (3/2) (1/51) (10/51) 1 l k
    (by norm_num) hc ⟨1,by norm_num⟩ ⟨2,by norm_num⟩
  have hh := generic_return_minimum 1 (5/2) 4 (3/2) (1/51) (10/51) 1 (by norm_num) hb
    (by norm_num) (by norm_num) hm
  convert hh using 1; norm_num

end DesertOctavian.V141
