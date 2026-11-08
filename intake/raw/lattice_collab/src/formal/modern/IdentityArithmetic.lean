import IdentityPrimitiveLattice
import TGluedMesh

namespace DesertOctavian.V145
open V135

private theorem primitive_not_both_even (A C : ℤ) (hAC : Int.gcd A C=1) :
    ¬(A%2=0 ∧ C%2=0) := by
  rintro ⟨hA,hC⟩
  have hb : (1:ℤ)=A*Int.gcdA A C+C*Int.gcdB A C := by
    simpa only [hAC,Int.natCast_one] using Int.gcd_eq_gcd_ab A C
  have hh := congrArg (fun z : ℤ => z%2) hb
  simp [Int.add_emod,Int.mul_emod,hA,hC] at hh

private theorem sq_emod (x d : ℤ) : x^2 % d=(x%d)^2%d := by
  simpa only [pow_two] using Int.mul_emod x x d

private theorem square_mod_four (x : ℤ) : x^2%4=if x%2=0 then 0 else 1 := by
  have hx := Int.emod_nonneg x (by omega : (4:ℤ)≠0)
  have hy := Int.emod_lt_of_pos x (by omega : (0:ℤ)<4)
  rw [sq_emod]
  interval_cases h : x%4 <;> norm_num [h] <;> omega

private theorem square_mod_two (x : ℤ) : x^2%2=x%2 := by
  rw [sq_emod]
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h | h <;> simp only [h] <;> norm_num

/-- The new S physical norm has 2-adic valuation at most one. -/
theorem s_pnorm_residue (A C : ℤ) (hAC : Int.gcd A C=1) :
    sPNorm A C%4≠0 ∧ sPNorm A C%2=A%2 := by
  have hn := primitive_not_both_even A C hAC
  have hA : A%2=0 ∨ A%2=1 := by omega
  have hC : C%2=0 ∨ C%2=1 := by omega
  rcases hA with hA | hA <;> rcases hC with hC | hC <;>
    simp only [sPNorm,Int.add_emod,Int.mul_emod,square_mod_four,square_mod_two,
      Int.emod_emod,hA,hC] <;> norm_num at *
  all_goals omega

/-- The common Q norm is odd for B odd and exactly twice odd for B even. -/
theorem qnorm_residue (B D : ℤ) (hBD : Int.gcd B D=1) :
    qNorm B D%4≠0 ∧ qNorm B D%2=B%2 := by
  have hn := primitive_not_both_even B D hBD
  have he : qNorm B D=(B-D)^2+D^2 := by unfold qNorm; ring
  have hB : B%2=0 ∨ B%2=1 := by omega
  have hD : D%2=0 ∨ D%2=1 := by omega
  rw [he]
  rcases hB with hB | hB <;> rcases hD with hD | hD <;>
    simp only [Int.add_emod,square_mod_four,square_mod_two,Int.sub_emod,Int.emod_emod,hB,hD] <;>
      norm_num at *
  all_goals omega

/-- Every primitive T P norm is odd; both primitive labels may be odd. -/
theorem t_pnorm_odd (A C : ℤ) (hAC : Int.gcd A C=1) :
    tPNorm A C%2=1 := by
  have hn := primitive_not_both_even A C hAC
  have hA : A%2=0 ∨ A%2=1 := by omega
  have hC : C%2=0 ∨ C%2=1 := by omega
  rcases hA with hA | hA <;> rcases hC with hC | hC <;>
    simp only [tPNorm,Int.sub_emod,Int.add_emod,Int.mul_emod,square_mod_two,Int.emod_emod,hA,hC] <;>
      norm_num at *
  all_goals omega

private theorem balance_odd (F G N d : ℤ) (hF : F%4≠0) (hG : G%4≠0)
    (hNd : Int.gcd N d=1) (hbal : F*d^2=G*N^2) : N%2=1 ∧ d%2=1 := by
  have hn := primitive_not_both_even N d hNd
  have he4 := congrArg (fun z : ℤ => z%4) hbal
  have hN : N%2=0 ∨ N%2=1 := by omega
  have hd : d%2=0 ∨ d%2=1 := by omega
  rcases hN with hN | hN <;> rcases hd with hd | hd <;>
    simp only [Int.mul_emod,square_mod_four,hN,hd,ite_true,Int.emod_emod] at he4 <;>
      norm_num at he4 <;> omega

/-- S reduced balance forces odd signed numerator and denominator, and the
same leading-label parity for the two newly derived physical axes. -/
theorem s_unit_parity (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (hNd : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    N%2=1 ∧ d%2=1 ∧ A%2=B%2 := by
  obtain ⟨hF,hFA⟩ := s_pnorm_residue A C hAC
  obtain ⟨hG,hGB⟩ := qnorm_residue B D hBD
  obtain ⟨hN,hd⟩ := balance_odd _ _ N d hF hG hNd hbal
  have he2 := congrArg (fun z : ℤ => z%2) hbal
  simp [Int.mul_emod,square_mod_two,hN,hd,hFA,hGB] at he2
  exact ⟨hN,hd,he2⟩

/-- T has no glued branch: its reduced numerator, denominator and Q leading
label are all odd, derived from its own primitive norm. -/
theorem t_unit_parity (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (hNd : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2) :
    N%2=1 ∧ d%2=1 ∧ B%2=1 := by
  have hF2 := t_pnorm_odd A C hAC
  have hF : tPNorm A C%4≠0 := by omega
  obtain ⟨hG,hGB⟩ := qnorm_residue B D hBD
  obtain ⟨hN,hd⟩ := balance_odd _ _ N d hF hG hNd hbal
  have he2 := congrArg (fun z : ℤ => z%2) hbal
  simp [Int.mul_emod,square_mod_two,hN,hd,hF2,hGB] at he2
  exact ⟨hN,hd,he2.symm⟩

/-- The S carrier glue is equivalent to even physical norm on the unit locus. -/
theorem s_unit_glue_iff (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (hNd : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    (A%2=0 ∧ B%2=0) ↔ sPNorm A C%2=0 := by
  obtain ⟨_,_,hAB⟩ := s_unit_parity A C B D N d hAC hBD hNd hbal
  rw [(s_pnorm_residue A C hAC).2]
  omega

/-- This new carrier's entire glued grid equals the generic half-grid. -/
theorem s_plane_glued_grid_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hg : A%2=0 ∧ B%2=0) (l k : ℝ) :
    InOriginalLattice (l • primitivePS A C+k • primitiveQ B D) ↔
      V140.tHalfGrid l k := by
  rw [s_primitive_plane_gluing_iff A C B D hAC hBD]
  unfold V140.tHalfGrid
  constructor
  · rintro ⟨M,L,hl,hk,h | h⟩ <;> exact ⟨M,L,hl,hk,by omega⟩
  · rintro ⟨M,L,hl,hk,h⟩
    refine ⟨M,L,hl,hk,?_⟩
    rcases (show M%2=0 ∨ M%2=1 by omega) with hm | hm
    · left; omega
    · right; exact ⟨hm,by omega,hg⟩

/-- Outside the S glue, the entire real-coordinate plane has integral labels. -/
theorem s_plane_unglued_grid_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hg : ¬(A%2=0 ∧ B%2=0)) (l k : ℝ) :
    InOriginalLattice (l • primitivePS A C+k • primitiveQ B D) ↔
      IsInteger l ∧ IsInteger k := by
  rw [s_primitive_plane_gluing_iff A C B D hAC hBD]
  constructor
  · rintro ⟨M,L,rfl,rfl,h | h⟩
    · exact ⟨(integer_half_iff M).mpr (Int.dvd_iff_emod_eq_zero.mpr h.1),
        (integer_half_iff L).mpr (Int.dvd_iff_emod_eq_zero.mpr h.2)⟩
    · exact False.elim (hg ⟨h.2.2.1,h.2.2.2⟩)
  · rintro ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩
    refine ⟨2*m,2*n,by push_cast; ring,by push_cast; ring,Or.inl ?_⟩
    constructor <;> omega

/-- The S lcm has exactly one factor of two in the glued branch. -/
theorem s_unit_lcm_residue (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : sPNorm A C*d^2=qNorm B D*N^2) :
    if sPNorm A C%2=0 then
      (Int.lcm (sPNorm A C) (qNorm B D):ℤ)%4=2
    else (Int.lcm (sPNorm A C) (qNorm B D):ℤ)%2=1 := by
  obtain ⟨_,hdo,_⟩ := s_unit_parity A C B D N d hAC hBD hcop hbal
  obtain ⟨he,_⟩ := V139.reduced_norm_lcm _ _ N d
    (sPNorm_positive A C hAC) (qNorm_positive B D hBD) hN hd hcop hbal
  have he4 := congrArg (fun z : ℤ => z%4) he
  norm_num [Int.mul_emod,square_mod_four,hdo] at he4
  have hf4 := (s_pnorm_residue A C hAC).1
  split_ifs with hf
  · omega
  · have he2 := congrArg (fun z : ℤ => z%2) he
    norm_num [Int.mul_emod,square_mod_two,hdo] at he2
    omega

/-- The T lcm is odd because both its primitive P norm and d are odd. -/
theorem t_unit_lcm_odd (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hbal : tPNorm A C*d^2=qNorm B D*N^2) :
    (Int.lcm (tPNorm A C) (qNorm B D):ℤ)%2=1 := by
  obtain ⟨_,hdo,_⟩ := t_unit_parity A C B D N d hAC hBD hcop hbal
  obtain ⟨he,_⟩ := V139.reduced_norm_lcm _ _ N d
    (tPNorm_positive A C hAC) (qNorm_positive B D hBD) hN hd hcop hbal
  have he2 := congrArg (fun z : ℤ => z%2) he
  norm_num [Int.mul_emod,square_mod_two,hdo,t_pnorm_odd A C hAC] at he2
  exact he2.symm

end DesertOctavian.V145
