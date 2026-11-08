import BoundaryLattice
import Mathlib.Data.Rat.Lemmas

namespace DesertOctavian.V139
open V135

/-- Every nonzero rational direction has primitive integer labels, including
both coordinate axes. The rational scale may retain either sign. -/
theorem rational_primitive_pair (x y : ℚ) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ A C : ℤ, Int.gcd A C = 1 ∧ ∃ r : ℚ, r ≠ 0 ∧
      x = r*A ∧ y = r*C := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hne.resolve_right (not_not.mpr hy)
    refine ⟨1,0,by norm_num,x,hx,?_,?_⟩ <;> simp [hy]
  · let q := x/y
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hc : Int.gcd q.num (q.den : ℤ) = 1 := by
      simpa only [Int.gcd,Int.natAbs_natCast] using q.reduced
    refine ⟨q.num,q.den,hc,y/q.den,div_ne_zero hy hd,?_,?_⟩
    · calc
        x = (x/y)*y := by field_simp
        _ = ((q.num : ℚ)/q.den)*y := by rw [Rat.num_div_den]
        _ = (y/q.den)*q.num := by ring
    · push_cast
      field_simp

/-- Primitive physical axes use the original half-integral and third-integral
lattice coordinates, not an orthonormal replacement lattice. -/
noncomputable def primitiveP (A C : ℤ) : VecR :=
  boundarySlice ((A:ℝ)/2) 0 ((C:ℝ)-(A:ℝ)/2) 0

noncomputable def primitiveQ (B D : ℤ) : VecR :=
  boundarySlice 0 ((B:ℝ)/3) 0 ((D:ℝ)-2*(B:ℝ)/3)

def pNorm (A C : ℤ) : ℤ := A^2-A*C+C^2

def qNorm (B D : ℤ) : ℤ := 2*B^2-4*B*D+3*D^2

theorem primitiveP_norm (A C : ℤ) : normSq (primitiveP A C) = (pNorm A C : ℝ) := by
  simp only [primitiveP,boundarySlice,normSq,pNorm,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem primitiveQ_norm (B D : ℤ) : normSq (primitiveQ B D) = (qNorm B D : ℝ) := by
  simp only [primitiveQ,boundarySlice,normSq,qNorm,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

/-- Scalar integrality on a primitive physical P axis is exactly integer scaling. -/
theorem primitiveP_lattice_iff (A C : ℤ) (hAC : Int.gcd A C = 1) (l : ℝ) :
    InOriginalLattice (l • primitiveP A C) ↔ IsInteger l := by
  have hv : l • primitiveP A C =
      boundarySlice (l*A/2) 0 (l*C-l*A/2) 0 := by
    funext n
    fin_cases n <;> simp [primitiveP,boundarySlice] <;> ring
  rw [hv,boundary_slice_lattice_iff]
  have ha : 2*(l*A/2)=l*A := by ring
  have hc : l*A/2+(l*C-l*A/2)=l*C := by ring
  simp only [ha,hc,mul_zero,add_zero]
  constructor
  · rintro ⟨hA,hC,_,_⟩
    exact integer_of_coprime_products A C hAC l hA hC
  · intro hl
    exact ⟨integer_mul _ _ hl ⟨A,rfl⟩,integer_mul _ _ hl ⟨C,rfl⟩,
      ⟨0,by norm_num⟩,⟨0,by norm_num⟩⟩

theorem primitiveQ_lattice_iff (B D : ℤ) (hBD : Int.gcd B D = 1) (k : ℝ) :
    InOriginalLattice (k • primitiveQ B D) ↔ IsInteger k := by
  have hv : k • primitiveQ B D =
      boundarySlice 0 (k*B/3) 0 (k*D-2*k*B/3) := by
    funext n
    fin_cases n <;> simp [primitiveQ,boundarySlice] <;> ring
  rw [hv,boundary_slice_lattice_iff]
  have hb : 3*(k*B/3)=k*B := by ring
  have hd : 2*(k*B/3)+(k*D-2*k*B/3)=k*D := by ring
  simp only [hb,hd,mul_zero,add_zero]
  constructor
  · rintro ⟨_,_,hB,hD⟩
    exact integer_of_coprime_products B D hBD k hB hD
  · intro hk
    exact ⟨⟨0,by norm_num⟩,⟨0,by norm_num⟩,
      integer_mul _ _ hk ⟨B,rfl⟩,integer_mul _ _ hk ⟨D,rfl⟩⟩

/-- Independent primitive axes give the exact input lattice Z². -/
theorem primitive_plane_lattice_iff (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1) (l k : ℝ) :
    InOriginalLattice (l • primitiveP A C + k • primitiveQ B D) ↔
      IsInteger l ∧ IsInteger k := by
  have hv : l • primitiveP A C + k • primitiveQ B D =
      boundarySlice (l*A/2) (k*B/3) (l*C-l*A/2) (k*D-2*k*B/3) := by
    funext n
    fin_cases n <;> simp [primitiveP,primitiveQ,boundarySlice] <;> ring
  rw [hv,boundary_slice_lattice_iff]
  have ha : 2*(l*A/2)=l*A := by ring
  have hc : l*A/2+(l*C-l*A/2)=l*C := by ring
  have hb : 3*(k*B/3)=k*B := by ring
  have hd : 2*(k*B/3)+(k*D-2*k*B/3)=k*D := by ring
  rw [ha,hc,hb,hd]
  constructor
  · rintro ⟨hA,hC,hB,hD⟩
    exact ⟨integer_of_coprime_products A C hAC l hA hC,
      integer_of_coprime_products B D hBD k hB hD⟩
  · rintro ⟨hl,hk⟩
    exact ⟨integer_mul _ _ hl ⟨A,rfl⟩,integer_mul _ _ hl ⟨C,rfl⟩,
      integer_mul _ _ hk ⟨B,rfl⟩,integer_mul _ _ hk ⟨D,rfl⟩⟩

/-- Primitive lattice normalization is unique up to sign on a fixed direction. -/
theorem primitive_labels_scale_sign (A C A' C' : ℤ)
    (hAC : Int.gcd A C = 1) (hAC' : Int.gcd A' C' = 1) (r : ℝ)
    (hA : r*A=A') (hC : r*C=C') : r=1 ∨ r= -1 := by
  have hr : IsInteger r := integer_of_coprime_products A C hAC r
    ⟨A',hA.symm⟩ ⟨C',hC.symm⟩
  obtain ⟨m,rfl⟩ := hr
  have hAm : m*A=A' := by exact_mod_cast hA
  have hCm : m*C=C' := by exact_mod_cast hC
  have hm : m.natAbs=1 := by
    have hh := Int.gcd_mul_left m A C
    rw [hAm,hCm,hAC,hAC',mul_one] at hh
    exact hh.symm
  rcases Int.natAbs_eq_iff.mp hm with h | h
  · left
    exact_mod_cast h
  · right
    exact_mod_cast h

theorem pNorm_positive (A C : ℤ) (hAC : Int.gcd A C = 1) : 0 < pNorm A C := by
  by_contra hn
  have hn' : A^2-A*C+C^2 ≤ 0 := le_of_not_gt hn
  have hA2 : A^2=0 := by nlinarith [sq_nonneg C,sq_nonneg (A-C)]
  have hC2 : C^2=0 := by nlinarith [sq_nonneg A,sq_nonneg (A-C)]
  have hA : A=0 := eq_zero_of_pow_eq_zero hA2
  have hC : C=0 := eq_zero_of_pow_eq_zero hC2
  simp [hA,hC] at hAC

theorem qNorm_positive (B D : ℤ) (hBD : Int.gcd B D = 1) : 0 < qNorm B D := by
  by_contra hn
  have hn' : 2*B^2-4*B*D+3*D^2 ≤ 0 := le_of_not_gt hn
  have hD2 : D^2=0 := by nlinarith [sq_nonneg (B-D)]
  have hD : D=0 := eq_zero_of_pow_eq_zero hD2
  have hB2 : B^2=0 := by nlinarith [sq_nonneg B]
  have hB : B=0 := eq_zero_of_pow_eq_zero hB2
  simp [hB,hD] at hBD

/-- Every nonzero rational P direction has primitive original-lattice labels. -/
theorem rational_p_normalization (p0 p1 : ℚ) (hp : p0 ≠ 0 ∨ p1 ≠ 0) :
    ∃ A C : ℤ, Int.gcd A C = 1 ∧ ∃ r : ℚ, r ≠ 0 ∧
      p0=r*(A:ℚ)/2 ∧ p1=r*((C:ℚ)-(A:ℚ)/2) := by
  have hn : 2*p0 ≠ 0 ∨ p0+p1 ≠ 0 := by
    by_cases h0 : p0=0
    · right
      simpa only [h0,zero_add] using hp.resolve_left (not_not.mpr h0)
    · left
      exact mul_ne_zero (by norm_num) h0
  obtain ⟨A,C,hAC,r,hr,hA,hC⟩ := rational_primitive_pair (2*p0) (p0+p1) hn
  exact ⟨A,C,hAC,r,hr,by nlinarith,by nlinarith⟩

theorem rational_q_normalization (q0 q1 : ℚ) (hq : q0 ≠ 0 ∨ q1 ≠ 0) :
    ∃ B D : ℤ, Int.gcd B D = 1 ∧ ∃ r : ℚ, r ≠ 0 ∧
      q0=r*(B:ℚ)/3 ∧ q1=r*((D:ℚ)-2*(B:ℚ)/3) := by
  have hn : 3*q0 ≠ 0 ∨ 2*q0+q1 ≠ 0 := by
    by_cases h0 : q0=0
    · right
      simpa only [h0,mul_zero,zero_add] using hq.resolve_left (not_not.mpr h0)
    · left
      exact mul_ne_zero (by norm_num) h0
  obtain ⟨B,D,hBD,r,hr,hB,hD⟩ := rational_primitive_pair (3*q0) (2*q0+q1) hn
  exact ⟨B,D,hBD,r,hr,by nlinarith,by nlinarith⟩

end DesertOctavian.V139
