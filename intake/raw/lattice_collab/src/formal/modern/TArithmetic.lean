import TLattice
import MeshArithmetic

namespace DesertOctavian.V140
open V135

private theorem sq_emod (x d : ℤ) : x^2 % d = (x % d)^2 % d := by
  simpa only [pow_two] using Int.mul_emod x x d

private theorem square_mod_four (x : ℤ) : x^2 % 4 = if x % 2 = 0 then 0 else 1 := by
  have hx := Int.emod_nonneg x (by omega : (4:ℤ) ≠ 0)
  have hy := Int.emod_lt_of_pos x (by omega : (0:ℤ) < 4)
  rw [sq_emod]
  interval_cases h : x % 4 <;> norm_num [h] <;> omega

private theorem odd_square_mod_eight (x : ℤ) (hx : x % 2 = 1) : x^2 % 8 = 1 := by
  have h0 := Int.emod_nonneg x (by omega : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by omega : (0:ℤ) < 8)
  rw [sq_emod]
  interval_cases h : x % 8 <;> norm_num [h] <;> omega

private theorem square_mod_two (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp only [h] <;> norm_num

private theorem pnorm_mod_four (A C : ℤ) (hcop : Int.gcd A C = 1) :
    tPNorm A C % 4 ≠ 0 ∧ (tPNorm A C % 2 = C % 2) := by
  have hn := t_primitive_not_both_even A C hcop
  have hA : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hC : C % 2 = 0 ∨ C % 2 = 1 := by omega
  rcases hA with hA | hA <;> rcases hC with hC | hC <;>
    simp only [tPNorm,Int.sub_emod,Int.add_emod,Int.mul_emod,square_mod_four,square_mod_two,Int.emod_emod,hA,hC] <;> norm_num at *
  all_goals omega

private theorem qnorm_mod_four (B D : ℤ) (hcop : Int.gcd B D = 1) :
    tQNorm B D % 4 ≠ 0 ∧ (tQNorm B D % 2 = B % 2) := by
  have hn := t_primitive_not_both_even B D hcop
  have hB : B % 2 = 0 ∨ B % 2 = 1 := by omega
  have hD : D % 2 = 0 ∨ D % 2 = 1 := by omega
  rcases hB with hB | hB <;> rcases hD with hD | hD <;>
    simp only [tQNorm,Int.add_emod,Int.mul_emod,square_mod_four,square_mod_two,Int.emod_emod,hB,hD] <;> norm_num at *
  all_goals omega

private theorem pnorm_odd_mod_eight (A C : ℤ) (hC : C % 2 = 1) :
    tPNorm A C % 8 = if A % 2 = 0 then 3 else 1 := by
  have hA0 := Int.emod_nonneg A (by omega : (8:ℤ) ≠ 0)
  have hA1 := Int.emod_lt_of_pos A (by omega : (0:ℤ) < 8)
  have hC0 := Int.emod_nonneg C (by omega : (8:ℤ) ≠ 0)
  have hC1 := Int.emod_lt_of_pos C (by omega : (0:ℤ) < 8)
  have hAs := sq_emod A 8
  have hCs := sq_emod C 8
  interval_cases hA : A % 8 <;> interval_cases hC8 : C % 8 <;>
    simp [tPNorm,Int.sub_emod,Int.add_emod,Int.mul_emod,hAs,hCs,hA,hC8] <;> omega

private theorem qnorm_odd_mod_eight (B D : ℤ) (hB : B % 2 = 1) :
    tQNorm B D % 8 = if D % 2 = 0 then 1 else 7 := by
  have hD0 := Int.emod_nonneg D (by omega : (8:ℤ) ≠ 0)
  have hD1 := Int.emod_lt_of_pos D (by omega : (0:ℤ) < 8)
  have hDs := sq_emod D 8
  interval_cases hD : D % 8 <;>
    simp [tQNorm,Int.add_emod,Int.mul_emod,odd_square_mod_eight B hB,hDs] <;> omega

/-- Reduced rational unit balance forces the signed numerator and positive
denominator odd and exactly one of the two primitive axis parity types. -/
theorem t_unit_parity (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hNd : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    N % 2 = 1 ∧ d % 2 = 1 ∧
      ((A % 2 = 1 ∧ C % 2 = 0 ∧ B % 2 = 0 ∧ D % 2 = 1) ∨
       (A % 2 = 1 ∧ C % 2 = 1 ∧ B % 2 = 1 ∧ D % 2 = 0)) := by
  obtain ⟨hF,hFC⟩ := pnorm_mod_four A C hAC
  obtain ⟨hG,hGB⟩ := qnorm_mod_four B D hBD
  have hn := t_primitive_not_both_even N d hNd
  have he4 := congrArg (fun z : ℤ => z % 4) hbal
  have hNo : N % 2 = 1 ∧ d % 2 = 1 := by
    have hN : N % 2 = 0 ∨ N % 2 = 1 := by omega
    have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hN with hN | hN <;> rcases hd with hd | hd <;>
      simp only [Int.mul_emod,square_mod_four,hN,hd,ite_true,Int.emod_emod] at he4 <;> norm_num at he4 <;> omega
  obtain ⟨hN,hd⟩ := hNo
  have he8 := congrArg (fun z : ℤ => z % 8) hbal
  simp only [Int.mul_emod,odd_square_mod_eight N hN,odd_square_mod_eight d hd,
    mul_one,Int.emod_emod] at he8
  have he2 := congrArg (fun z : ℤ => z % 2) hbal
  simp [Int.mul_emod,square_mod_two,hN,hd,hFC,hGB] at he2
  refine ⟨hN,hd,?_⟩
  have hnAC := t_primitive_not_both_even A C hAC
  have hnBD := t_primitive_not_both_even B D hBD
  have hC : C % 2 = 0 ∨ C % 2 = 1 := by omega
  rcases hC with hC | hC
  · left; omega
  · right
    have hB : B % 2 = 1 := by omega
    rw [pnorm_odd_mod_eight A C hC,qnorm_odd_mod_eight B D hB] at he8
    split_ifs at he8 <;> omega

/-- On the primitive rational unit locus, the original half-lattice glue
occurs exactly when the physical P norm is even. -/
theorem t_unit_glue_iff (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hNd : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    (A % 2 = D % 2 ∧ C % 2 = B % 2) ↔ tPNorm A C % 2 = 0 := by
  obtain ⟨_,_,h | h⟩ := t_unit_parity A C B D N d hAC hBD hNd hbal <;>
    obtain ⟨hA,hC,hB,hD⟩ := h <;>
    simp [hA,hC,hB,hD,(pnorm_mod_four A C hAC).2]

/-- The reduced common norm is twice an odd integer in the glued branch,
and odd in the unglued branch. -/
theorem t_unit_lcm_residue (A C B D N d : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1)
    (hF : 0 < tPNorm A C) (hG : 0 < tQNorm B D)
    (hN : N ≠ 0) (hd : 0 < d) (hcop : Int.gcd N d = 1)
    (hbal : tPNorm A C*d^2=tQNorm B D*N^2) :
    if tPNorm A C % 2 = 0 then
      (Int.lcm (tPNorm A C) (tQNorm B D):ℤ) % 4 = 2
    else (Int.lcm (tPNorm A C) (tQNorm B D):ℤ) % 2 = 1 := by
  obtain ⟨_,hdo,_⟩ := t_unit_parity A C B D N d hAC hBD hcop hbal
  obtain ⟨he,_⟩ := V139.reduced_norm_lcm _ _ N d hF hG hN hd hcop hbal
  have he4 := congrArg (fun z : ℤ => z % 4) he
  norm_num [Int.mul_emod,square_mod_four,hdo] at he4
  have hf4 := (pnorm_mod_four A C hAC).1
  split_ifs with hf
  · omega
  · have he2 := congrArg (fun z : ℤ => z % 2) he
    norm_num [Int.mul_emod,square_mod_two,hdo] at he2
    omega

end DesertOctavian.V140
