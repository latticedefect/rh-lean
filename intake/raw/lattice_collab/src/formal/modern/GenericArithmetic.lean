import GenericNormalization
import GenericLattice
import ConicArithmetic

namespace DesertOctavian.V141
open V135 V137 V138

/-- Balance and the actual field-unit equation give the integral content
identity before any parity or primitivity is used. -/
theorem generic_content_identity (s t U x y g : ℚ) (A B C E : ℤ)
    (hg : g ≠ 0) (hbal : s^2+t^2=2*U) (hunit : U*(6*x^2+3*y^2)=1)
    (hs : 2*s=g*A) (ht : t=g*B) (hc : 3*U*y=g*C)
    (he : 2*U*(2*x+y)=g*E) :
    A^2+4*B^2=4*C^2-4*C*E+3*E^2 := by
  have hraw : (2*s)^2+4*t^2 =
      4*(3*U*y)^2-4*(3*U*y)*(2*U*(2*x+y))+3*(2*U*(2*x+y))^2 := by
    calc
      (2*s)^2+4*t^2 = 4*(s^2+t^2) := by ring
      _ = 8*U := by rw [hbal]; ring
      _ = 8*U*(U*(6*x^2+3*y^2)) := by rw [hunit,mul_one]
      _ = _ := by ring
  rw [hs,ht,hc,he] at hraw
  have hscaled : g^2*((A:ℚ)^2+4*B^2)=g^2*(4*C^2-4*C*E+3*E^2) := by
    nlinarith only [hraw]
  have hq := mul_left_cancel₀ (pow_ne_zero 2 hg) hscaled
  exact_mod_cast hq

/-- The unit identity excludes both parity-glued alternatives: the first and
fourth primitive content coordinates must be even. -/
theorem generic_content_even (A B C E : ℤ)
    (h : A^2+4*B^2=4*C^2-4*C*E+3*E^2) :
    ∃ a D : ℤ, A=2*a ∧ E=2*D := by
  have hm : A^2+4*B^2=4*(C^2-C*E)+3*E^2 := by nlinarith only [h]
  have hA2 := square_mod_four A
  have hE2 := square_mod_four E
  have hA : A%2=0 := by omega
  have hE : E%2=0 := by omega
  exact ⟨A/2,E/2,by omega,by omega⟩

/-- Rational generic data derive their own primitive integral labels and their
exact square return mesh for every real pair of return parameters. -/
theorem rational_generic_data (s u t w x y : ℚ) (hs : s≠0)
    (hbal : s^2+t^2=2*(u^2+w^2))
    (hunit : (u^2+w^2)*(6*x^2+3*y^2)=1) :
    ∃ g : ℚ, g≠0 ∧ ∃ a B C D : ℤ,
      s=g*a ∧ t=g*B ∧ 3*(u^2+w^2)*y=g*C ∧
      (u^2+w^2)*(2*x+y)=g*D ∧
      (∃ p q r v : ℤ, p*(2*a)+q*B+r*C+v*(2*D)=1) ∧
      a^2+B^2=(C-D)^2+2*D^2 ∧ 0<a^2+B^2 ∧
      2*((u:ℝ)^2+(w:ℝ)^2)/(g:ℝ)^2=((a^2+B^2:ℤ):ℝ) ∧
      ∀ l k : ℝ,
        (InOriginalLattice (fullIn s u t w x y l k) ∧
          InOriginalLattice (fullOut s u t w x y l k)) ↔
          ∃ m n : ℤ, l=(m:ℝ)/(g:ℝ) ∧ k=(n:ℝ)/(g:ℝ) := by
  obtain ⟨g,hg,A,B,C,E,p,q,r,v,hA,hB,hC,hE,hbez,hint⟩ :=
    rational_four_normalization (2*s) t (3*(u^2+w^2)*y)
      (2*(u^2+w^2)*(2*x+y)) (mul_ne_zero (by norm_num) hs)
  have hid := generic_content_identity s t (u^2+w^2) x y g A B C E
    hg hbal hunit hA hB hC hE
  obtain ⟨a,D,ha,hD⟩ := generic_content_even A B C E hid
  have hsa : s=g*a := by rw [ha] at hA; push_cast at hA; linarith
  have hdd : (u^2+w^2)*(2*x+y)=g*D := by
    rw [hD] at hE
    push_cast at hE
    linarith
  have hdual : a^2+B^2=(C-D)^2+2*D^2 := by
    rw [ha,hD] at hid
    nlinarith only [hid]
  have hane : a≠0 := by intro hz; simp [hz] at hsa; exact hs hsa
  have hpos : 0<a^2+B^2 := by nlinarith [sq_pos_of_ne_zero hane,sq_nonneg B]
  have hgR : (g:ℝ)≠0 := by exact_mod_cast hg
  have hsR : (s:ℝ)=(g:ℝ)*a := by exact_mod_cast hsa
  have htR : (t:ℝ)=(g:ℝ)*B := by exact_mod_cast hB
  have hdR : ((u:ℝ)^2+(w:ℝ)^2)*(2*(x:ℝ)+(y:ℝ))=(g:ℝ)*D := by
    exact_mod_cast hdd
  have hbR : (s:ℝ)^2+(t:ℝ)^2=2*((u:ℝ)^2+(w:ℝ)^2) := by
    exact_mod_cast hbal
  have hnorm : 2*((u:ℝ)^2+(w:ℝ)^2)/(g:ℝ)^2=((a^2+B^2:ℤ):ℝ) := by
    apply (div_eq_iff (pow_ne_zero 2 hgR)).mpr
    push_cast
    rw [hsR,htR] at hbR
    nlinarith only [hbR]
  refine ⟨g,hg,a,B,C,D,hsa,hB,hC,hdd,?_,hdual,hpos,hnorm,?_⟩
  · exact ⟨p,q,r,v,by simpa only [ha,hD] using hbez⟩
  · intro l k
    apply generic_square_mesh_iff s u t w x y g l k hgR
    · intro z
      simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat] using hint z
    · exact ⟨a,by rw [hsR]; field_simp⟩
    · exact ⟨D,by rw [hdR]; field_simp⟩

end DesertOctavian.V141
