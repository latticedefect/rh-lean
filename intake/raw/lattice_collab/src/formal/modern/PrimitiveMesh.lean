import PrimitiveReturn
import MeshArithmetic

namespace DesertOctavian.V139
open V135 V138 V134

theorem primitive_swap_mesh (A C B D N d : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1) (l k : ℝ) :
    (InOriginalLattice (primitiveIn A C B D l k) ∧
      InOriginalLattice (primitiveSwap A C B D ((N:ℝ)/d) l k)) ↔
      ∃ m n : ℤ, l=(d:ℝ)*m ∧ k=(N:ℝ)*n := by
  have hNr : (N:ℝ)≠0 := by exact_mod_cast hN
  have hdr : (d:ℝ)≠0 := by exact_mod_cast ne_of_gt hd
  have h1 : k/((N:ℝ)/d)=(d:ℝ)*k/N := by field_simp
  have h2 : -((N:ℝ)/d)*l= -(N:ℝ)*l/d := by ring
  rw [primitiveSwap,primitiveIn_lattice_iff A C B D hAC hBD,
    primitiveIn_lattice_iff A C B D hAC hBD,h1,h2]
  exact reduced_swap_mesh_iff N d hN hd hcop l k

theorem primitive_swap_on_mesh (A C B D N d m n : ℤ)
    (hN : N≠0) (hd : d≠0) :
    primitiveSwap A C B D ((N:ℝ)/d) ((d:ℝ)*m) ((N:ℝ)*n)=
      primitiveIn A C B D ((d:ℝ)*n) (-(N:ℝ)*m) := by
  have hNr : (N:ℝ)≠0 := by exact_mod_cast hN
  have hdr : (d:ℝ)≠0 := by exact_mod_cast hd
  have h1 : ((N:ℝ)*n)/((N:ℝ)/d)=(d:ℝ)*n := by field_simp
  have h2 : -((N:ℝ)/d)*((d:ℝ)*m)= -(N:ℝ)*m := by field_simp
  rw [primitiveSwap,h1,h2]

/-- Complete real-input represented pairs in the original lattice. Signed
numerators keep both axes and the forced output orientation. -/
theorem primitive_lattice_return_iff (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hu : c^2*(pNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(pNorm A C:ℝ)) (i j : VecR) (hi : i≠0) :
    ((∀ v, (normSq i)⁻¹ • star j (star i v)=
        c • star (primitiveP A C) (star (primitiveQ B D) v)) ∧
      InOriginalLattice i ∧ InOriginalLattice j) ↔
      ∃ m n : ℤ, i=primitiveIn A C B D ((d:ℝ)*m) ((N:ℝ)*n) ∧
        j=primitiveIn A C B D ((d:ℝ)*n) (-(N:ℝ)*m) := by
  have hr0 : (N:ℝ)/d≠0 := div_ne_zero (by exact_mod_cast hN)
    (by exact_mod_cast ne_of_gt hd)
  rw [primitive_represented_pair_iff A C B D c ((N:ℝ)/d) i j hu hr hr0 hi]
  constructor
  · rintro ⟨⟨l,k,rfl,rfl⟩,hli,hlj⟩
    obtain ⟨m,n,rfl,rfl⟩ :=
      (primitive_swap_mesh A C B D N d hAC hBD hN hd hcop l k).mp ⟨hli,hlj⟩
    exact ⟨m,n,rfl,primitive_swap_on_mesh A C B D N d m n hN (ne_of_gt hd)⟩
  · rintro ⟨m,n,rfl,hj⟩
    rw [← primitive_swap_on_mesh A C B D N d m n hN (ne_of_gt hd)] at hj
    subst j
    exact ⟨⟨(d:ℝ)*m,(N:ℝ)*n,rfl,rfl⟩,
      (primitive_swap_mesh A C B D N d hAC hBD hN hd hcop _ _).mpr
        ⟨m,n,rfl,rfl⟩⟩

theorem primitive_mesh_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hb : pNorm A C*d^2=qNorm B D*N^2) :
    normSq (primitiveIn A C B D ((d:ℝ)*m) ((N:ℝ)*n))=
      (Int.lcm (pNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) := by
  rw [primitiveIn_norm]
  exact mesh_norm_eq_lcm _ _ N d m n (pNorm_positive A C hAC)
    (qNorm_positive B D hBD) hN hd hcop hb

theorem primitive_mesh_output_norm (A C B D N d m n : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hb : pNorm A C*d^2=qNorm B D*N^2) :
    normSq (primitiveIn A C B D ((d:ℝ)*n) (-(N:ℝ)*m))=
      (Int.lcm (pNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) := by
  simpa only [Int.cast_neg,mul_neg,neg_mul,neg_sq,add_comm] using
    primitive_mesh_norm A C B D N d n (-m) hAC hBD hN hd hcop hb

/-- The lcm is a positive attained minimum for the actual nested operator
with these primitive axes, over its complete original-lattice return set. -/
theorem primitive_return_minimum (A C B D N d : ℤ) (c : ℝ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1)
    (hN : N≠0) (hd : 0<d) (hcop : Int.gcd N d=1)
    (hb : pNorm A C*d^2=qNorm B D*N^2)
    (hu : c^2*(pNorm A C:ℝ)*(qNorm B D:ℝ)=1)
    (hr : (N:ℝ)/d=c*(pNorm A C:ℝ)) :
    (0:ℝ)<(Int.lcm (pNorm A C) (qNorm B D):ℝ) ∧
    (∃ i j : VecR, i≠0 ∧ InOriginalLattice i ∧ InOriginalLattice j ∧
      (∀ v, (normSq i)⁻¹ • star j (star i v)=
        c • star (primitiveP A C) (star (primitiveQ B D) v)) ∧
      normSq i=(Int.lcm (pNorm A C) (qNorm B D):ℝ)) ∧
    (∀ i j : VecR, i≠0 → InOriginalLattice i → InOriginalLattice j →
      (∀ v, (normSq i)⁻¹ • star j (star i v)=
        c • star (primitiveP A C) (star (primitiveQ B D) v)) →
      (Int.lcm (pNorm A C) (qNorm B D):ℝ)≤normSq i) := by
  have hpos : (0:ℝ)<(Int.lcm (pNorm A C) (qNorm B D):ℝ) := by
    exact_mod_cast Int.lcm_pos (ne_of_gt (pNorm_positive A C hAC))
      (ne_of_gt (qNorm_positive B D hBD))
  refine ⟨hpos,?_,?_⟩
  · let i := primitiveIn A C B D ((d:ℝ)*1) ((N:ℝ)*0)
    let j := primitiveIn A C B D ((d:ℝ)*0) (-(N:ℝ)*1)
    have hn : normSq i=(Int.lcm (pNorm A C) (qNorm B D):ℝ) := by
      simpa [i] using primitive_mesh_norm A C B D N d 1 0
          hAC hBD hN hd hcop hb
    have hi : i≠0 := by
      intro hz
      rw [hz] at hn
      simp [normSq] at hn
      linarith
    obtain ⟨hrep,hli,hlj⟩ := (primitive_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hu hr i j hi).mpr ⟨1,0,by simp [i],by simp [j]⟩
    exact ⟨i,j,hi,hli,hlj,hrep,hn⟩
  · intro i j hi hli hlj hrep
    obtain ⟨m,n,him,_⟩ := (primitive_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hu hr i j hi).mp ⟨hrep,hli,hlj⟩
    have hmn : m≠0 ∨ n≠0 := by
      by_contra hh
      push_neg at hh
      obtain ⟨rfl,rfl⟩ := hh
      simp [primitiveIn] at him
      exact hi him
    rw [him,primitiveIn_norm]
    exact mesh_norm_lower_bound _ _ N d m n (pNorm_positive A C hAC)
      (qNorm_positive B D hBD) hN hd hcop hb hmn

end DesertOctavian.V139
