import IdentityLattice

namespace DesertOctavian.V145
open V135

/-- Primitive S P axis in its original physical coordinates. -/
noncomputable def primitivePS (A D : ℤ) : VecR :=
  identitySSlice (A:ℝ) 0 0 (D:ℝ)

/-- Primitive T P axis, retaining its coupled half coordinates. -/
noncomputable def primitivePT (A C : ℤ) : VecR :=
  identityTSlice 0 ((A:ℝ)/2) ((C:ℝ)-(A:ℝ)/2) 0

/-- Common primitive Q axis, retaining its coupled half coordinates. -/
noncomputable def primitiveQ (B C : ℤ) : VecR :=
  identitySSlice 0 ((B:ℝ)/2) ((C:ℝ)-(B:ℝ)/2) 0

def sPNorm (A D : ℤ) : ℤ := A^2+6*D^2
def tPNorm (A C : ℤ) : ℤ := A^2-A*C+C^2
def qNorm (B C : ℤ) : ℤ := B^2-2*B*C+2*C^2

theorem primitivePS_norm (A D : ℤ) :
    normSq (primitivePS A D)=(sPNorm A D:ℝ) := by
  simp only [primitivePS,identitySSlice,normSq,sPNorm,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem primitivePT_norm (A C : ℤ) :
    normSq (primitivePT A C)=(tPNorm A C:ℝ) := by
  simp only [primitivePT,identityTSlice,normSq,tPNorm,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem primitiveQ_norm (B C : ℤ) :
    normSq (primitiveQ B C)=(qNorm B C:ℝ) := by
  simp only [primitiveQ,identitySSlice,normSq,qNorm,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem sPNorm_positive (A D : ℤ) (hAD : Int.gcd A D=1) : 0<sPNorm A D := by
  by_contra hn
  have hh : A^2+6*D^2≤0 := le_of_not_gt hn
  have hA2 : A^2=0 := by nlinarith [sq_nonneg A,sq_nonneg D]
  have hD2 : D^2=0 := by nlinarith [sq_nonneg A,sq_nonneg D]
  have hA : A=0 := eq_zero_of_pow_eq_zero hA2
  have hD : D=0 := eq_zero_of_pow_eq_zero hD2
  simp [hA,hD] at hAD

theorem tPNorm_positive (A C : ℤ) (hAC : Int.gcd A C=1) : 0<tPNorm A C :=
  V139.pNorm_positive A C hAC

theorem qNorm_positive (B C : ℤ) (hBC : Int.gcd B C=1) : 0<qNorm B C := by
  by_contra hn
  have hh : B^2-2*B*C+2*C^2≤0 := le_of_not_gt hn
  have hC2 : C^2=0 := by nlinarith [sq_nonneg (B-C)]
  have hC : C=0 := eq_zero_of_pow_eq_zero hC2
  have hB2 : B^2=0 := by nlinarith [sq_nonneg B]
  have hB : B=0 := eq_zero_of_pow_eq_zero hB2
  simp [hB,hC] at hBC

theorem s_primitive_plane_norm (A D B C : ℤ) (l k : ℝ) :
    normSq (l • primitivePS A D+k • primitiveQ B C)=
      l^2*(sPNorm A D:ℝ)+k^2*(qNorm B C:ℝ) := by
  simp only [primitivePS,primitiveQ,identitySSlice,normSq,sPNorm,qNorm,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem t_primitive_plane_norm (A C B D : ℤ) (l k : ℝ) :
    normSq (l • primitivePT A C+k • primitiveQ B D)=
      l^2*(tPNorm A C:ℝ)+k^2*(qNorm B D:ℝ) := by
  simp only [primitivePT,primitiveQ,identitySSlice,identityTSlice,normSq,tPNorm,qNorm,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

/-- Raw S membership before imposing either primitivity or a unit condition. -/
theorem s_primitive_plane_lattice_iff (A D B C : ℤ) (l k : ℝ) :
    InOriginalLattice (l • primitivePS A D+k • primitiveQ B C) ↔
      IsInteger (l*A) ∧ IsInteger (k*B) ∧
        IsInteger (k*(2*C-B)) ∧ IsInteger (l*D+k*C) := by
  have hv : l • primitivePS A D+k • primitiveQ B C=
      identitySSlice (l*A) (k*B/2) (k*C-k*B/2) (l*D) := by
    funext n
    fin_cases n <;> simp [primitivePS,primitiveQ,identitySSlice] <;> ring
  rw [hv,identity_s_slice_lattice_iff]
  have hB : 2*(k*B/2)=k*B := by ring
  have hC : 2*(k*C-k*B/2)=k*(2*C-B) := by ring
  have hD : l*D+k*B/2+(k*C-k*B/2)=l*D+k*C := by ring
  rw [hB,hC,hD]

/-- The T primitive plane is the integer grid, without a unit-norm premise. -/
theorem t_primitive_plane_lattice_iff (A C B D : ℤ)
    (hAC : Int.gcd A C=1) (hBD : Int.gcd B D=1) (l k : ℝ) :
    InOriginalLattice (l • primitivePT A C+k • primitiveQ B D) ↔
      IsInteger l ∧ IsInteger k := by
  have hv : l • primitivePT A C+k • primitiveQ B D=
      identityTSlice (k*B/2) (l*A/2) (l*C-l*A/2) (k*D-k*B/2) := by
    funext n
    fin_cases n <;> simp [primitivePT,primitiveQ,identitySSlice,identityTSlice] <;> ring
  rw [hv,identity_t_slice_lattice_iff]
  have hB : 2*(k*B/2)=k*B := by ring
  have hA : 2*(l*A/2)=l*A := by ring
  have hC : l*A/2+(l*C-l*A/2)=l*C := by ring
  have hD : k*B/2+(k*D-k*B/2)=k*D := by ring
  rw [hB,hA,hC,hD]
  constructor
  · rintro ⟨hB,hA,hC,hD⟩
    exact ⟨integer_of_coprime_products A C hAC l hA hC,
      integer_of_coprime_products B D hBD k hB hD⟩
  · rintro ⟨hl,hk⟩
    exact ⟨integer_mul _ _ hk ⟨B,rfl⟩,integer_mul _ _ hl ⟨A,rfl⟩,
      integer_mul _ _ hl ⟨C,rfl⟩,integer_mul _ _ hk ⟨D,rfl⟩⟩

/-- S primitivity forces both real coefficients to be half-integral. -/
theorem s_primitive_plane_half_integral (A D B C : ℤ)
    (hAD : Int.gcd A D=1) (hBC : Int.gcd B C=1) (l k : ℝ)
    (hi : InOriginalLattice (l • primitivePS A D+k • primitiveQ B C)) :
    IsInteger (2*l) ∧ IsInteger (2*k) := by
  obtain ⟨⟨X,hX⟩,⟨Y,hY⟩,⟨Z,hZ⟩,⟨W,hW⟩⟩ :=
    (s_primitive_plane_lattice_iff A D B C l k).mp hi
  have hA : IsInteger ((2*l)*A) := ⟨2*X,by push_cast; linarith⟩
  have hB : IsInteger ((2*k)*B) := ⟨2*Y,by push_cast; linarith⟩
  have hC : IsInteger ((2*k)*C) := ⟨Y+Z,by push_cast; nlinarith⟩
  have hD : IsInteger ((2*l)*D) := ⟨2*W-Y-Z,by push_cast; nlinarith⟩
  exact ⟨integer_of_coprime_products A D hAD (2*l) hA hD,
    integer_of_coprime_products B C hBC (2*k) hB hC⟩

/-- Half-integrality of an integer numerator is its exact parity condition. -/
theorem integer_half_iff (n : ℤ) : IsInteger ((n:ℝ)/2) ↔ 2 ∣ n := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have hh : (n:ℝ)=2*(m:ℝ) := by linarith
    exact_mod_cast hh
  · rintro ⟨m,rfl⟩
    exact ⟨m,by push_cast; ring⟩

/-- Complete S plane membership, with simultaneous half labels and exact parity. -/
theorem s_primitive_plane_parity_iff (A D B C : ℤ)
    (hAD : Int.gcd A D=1) (hBC : Int.gcd B C=1) (l k : ℝ) :
    InOriginalLattice (l • primitivePS A D+k • primitiveQ B C) ↔
      ∃ M L : ℤ, l=(M:ℝ)/2 ∧ k=(L:ℝ)/2 ∧
        2 ∣ M*A ∧ 2 ∣ L*B ∧ 2 ∣ M*D+L*C := by
  constructor
  · intro hi
    obtain ⟨⟨M,hM⟩,⟨L,hL⟩⟩ := s_primitive_plane_half_integral A D B C hAD hBC l k hi
    have hl : l=(M:ℝ)/2 := by linarith
    have hk : k=(L:ℝ)/2 := by linarith
    obtain ⟨hA,hB,_,hD⟩ := (s_primitive_plane_lattice_iff A D B C l k).mp hi
    refine ⟨M,L,hl,hk,?_,?_,?_⟩
    · apply (integer_half_iff _).mp
      convert hA using 1; push_cast; rw [hl]; ring
    · apply (integer_half_iff _).mp
      convert hB using 1; push_cast; rw [hk]; ring
    · apply (integer_half_iff _).mp
      convert hD using 1; push_cast; rw [hl,hk]; ring
  · rintro ⟨M,L,rfl,rfl,hA,hB,hD⟩
    rw [s_primitive_plane_lattice_iff]
    refine ⟨?_,?_,?_,?_⟩
    · convert (integer_half_iff _).mpr hA using 1; push_cast; ring
    · convert (integer_half_iff _).mpr hB using 1; push_cast; ring
    · have hh : 2 ∣ L*(2*C-B) := by
        have he : L*(2*C-B)=2*(L*C)-L*B := by ring
        rw [he]
        exact dvd_sub (dvd_mul_right _ _) hB
      convert (integer_half_iff _).mpr hh using 1; push_cast; ring
    · convert (integer_half_iff _).mpr hD using 1; push_cast; ring

private theorem primitive_not_both_even (A C : ℤ) (hAC : Int.gcd A C=1) :
    ¬(A%2=0 ∧ C%2=0) := by
  rintro ⟨hA,hC⟩
  have hb : (1:ℤ)=A*Int.gcdA A C+C*Int.gcdB A C := by
    simpa only [hAC,Int.natCast_one] using Int.gcd_eq_gcd_ab A C
  have hh := congrArg (fun z : ℤ => z%2) hb
  simp [Int.add_emod,Int.mul_emod,hA,hC] at hh

private theorem mod_two_cases (x : ℤ) : x%2=0 ∨ x%2=1 := by omega

/-- The only extra primitive S coset consists of simultaneous odd half labels,
and occurs exactly when the leading labels of both primitive axes are even. -/
theorem s_primitive_cross_parity_iff (A D B C M L : ℤ)
    (hAD : Int.gcd A D=1) (hBC : Int.gcd B C=1) :
    (2 ∣ M*A ∧ 2 ∣ L*B ∧ 2 ∣ M*D+L*C) ↔
      (M%2=0 ∧ L%2=0) ∨ (M%2=1 ∧ L%2=1 ∧ A%2=0 ∧ B%2=0) := by
  have hnAD := primitive_not_both_even A D hAD
  have hnBC := primitive_not_both_even B C hBC
  simp only [Int.dvd_iff_emod_eq_zero]
  rcases mod_two_cases A with hA | hA <;>
    rcases mod_two_cases D with hD | hD <;>
    rcases mod_two_cases B with hB | hB <;>
    rcases mod_two_cases C with hC | hC <;>
    rcases mod_two_cases M with hM | hM <;>
    rcases mod_two_cases L with hL | hL <;>
    first
    | exact False.elim (hnAD ⟨hA,hD⟩)
    | exact False.elim (hnBC ⟨hB,hC⟩)
    | norm_num [Int.add_emod,Int.mul_emod,hA,hD,hB,hC,hM,hL]

/-- Every real S plane point, with both admissible parity branches retained. -/
theorem s_primitive_plane_gluing_iff (A D B C : ℤ)
    (hAD : Int.gcd A D=1) (hBC : Int.gcd B C=1) (l k : ℝ) :
    InOriginalLattice (l • primitivePS A D+k • primitiveQ B C) ↔
      ∃ M L : ℤ, l=(M:ℝ)/2 ∧ k=(L:ℝ)/2 ∧
        ((M%2=0 ∧ L%2=0) ∨ (M%2=1 ∧ L%2=1 ∧ A%2=0 ∧ B%2=0)) := by
  rw [s_primitive_plane_parity_iff A D B C hAD hBC]
  simp only [← s_primitive_cross_parity_iff A D B C _ _ hAD hBC]

/-- The actual conjugated S input axis has exactly the same full plane lattice. -/
theorem s_conjugate_primitive_plane_lattice_iff (A D B C : ℤ) (l k : ℝ) :
    InOriginalLattice (l • octConj (primitivePS A D)+k • primitiveQ B C) ↔
      InOriginalLattice (l • primitivePS A D+k • primitiveQ B C) := by
  have hi : l • octConj (primitivePS A D)+k • primitiveQ B C=
      identitySSlice (l*A) (k*B/2) (k*C-k*B/2) (-(l*D)) := by
    funext n
    fin_cases n <;> simp [primitivePS,primitiveQ,identitySSlice,octConj] <;> ring
  have hu : l • primitivePS A D+k • primitiveQ B C=
      identitySSlice (l*A) (k*B/2) (k*C-k*B/2) (l*D) := by
    funext n
    fin_cases n <;> simp [primitivePS,primitiveQ,identitySSlice] <;> ring
  rw [hi,hu,identity_s_slice_reflection_lattice_iff]

/-- The actual conjugated T input axis has exactly the same full plane lattice. -/
theorem t_conjugate_primitive_plane_lattice_iff (A C B D : ℤ) (l k : ℝ) :
    InOriginalLattice (l • octConj (primitivePT A C)+k • primitiveQ B D) ↔
      InOriginalLattice (l • primitivePT A C+k • primitiveQ B D) := by
  have hi : l • octConj (primitivePT A C)+k • primitiveQ B D=
      identityTSlice (k*B/2) (-(l*A/2)) (-(l*C-l*A/2)) (k*D-k*B/2) := by
    funext n
    fin_cases n <;> simp [primitivePT,primitiveQ,identitySSlice,identityTSlice,octConj] <;> ring
  have hu : l • primitivePT A C+k • primitiveQ B D=
      identityTSlice (k*B/2) (l*A/2) (l*C-l*A/2) (k*D-k*B/2) := by
    funext n
    fin_cases n <;> simp [primitivePT,primitiveQ,identitySSlice,identityTSlice] <;> ring
  rw [hi,hu,identity_t_slice_reflection_lattice_iff]

end DesertOctavian.V145
