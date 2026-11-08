import BoundaryCoordinates

namespace DesertOctavian.V140
open V135

/-- Actual physical-coordinate carrier of the t=0 represented inputs. -/
def tSlice {R : Type*} [CommRing R] (a b c d : R) : Fin 8 → R :=
  ![a,0,0,b,0,0,c,d]

/-- Exact inversion of the original octB/12 basis on this carrier. -/
theorem t_slice_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (tSlice a b c d) ↔
      IsInteger (2*a) ∧ IsInteger (6*b) ∧
        IsInteger (-a-16*b+c) ∧ IsInteger (d-15*b) := by
  constructor
  · rintro ⟨z,hz⟩
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    have h2 := congrFun hz 2
    have h3 := congrFun hz 3
    have h4 := congrFun hz 4
    have h5 := congrFun hz 5
    have h6 := congrFun hz 6
    have h7 := congrFun hz 7
    simp only [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
      Generations.octB,tSlice,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨z 0,by linarith⟩,⟨z 3,by linarith⟩,
      ⟨z 6,by linarith⟩,⟨z 7,by linarith⟩⟩
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩⟩
    refine ⟨![A,0,0,B,0,-4*B,C,D],?_⟩
    funext n
    fin_cases n <;>
      simp only [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
        Generations.octB,tSlice,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      push_cast <;> linarith

/-- Coordinates exposing the coupled half-integral lattice. -/
theorem t_slice_normalized_lattice_iff (a x y d : ℝ) :
    InOriginalLattice (tSlice a (x/3) (y-2*x/3) d) ↔
      IsInteger (2*a) ∧ IsInteger (2*x) ∧
        IsInteger (y-a) ∧ IsInteger (d-x) := by
  rw [t_slice_lattice_iff]
  constructor
  · rintro ⟨ha,⟨X,hX⟩,⟨Y,hY⟩,⟨D,hD⟩⟩
    refine ⟨ha,⟨X,by linarith⟩,⟨Y+3*X,?_⟩,⟨D+2*X,?_⟩⟩ <;>
      push_cast <;> linarith
  · rintro ⟨ha,⟨X,hX⟩,⟨Y,hY⟩,⟨D,hD⟩⟩
    refine ⟨ha,⟨X,by linarith⟩,⟨Y-3*X,?_⟩,⟨D-2*X,?_⟩⟩ <;>
      push_cast <;> linarith

/-- The output conjugation of the Q axis preserves the full original slice lattice. -/
theorem t_slice_reflection_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (tSlice a b c (-d)) ↔
      InOriginalLattice (tSlice a b c d) := by
  rw [t_slice_lattice_iff,t_slice_lattice_iff]
  constructor
  · rintro ⟨ha,hb,hc,⟨D,hD⟩⟩
    obtain ⟨B,hB⟩ := hb
    refine ⟨ha,⟨B,hB⟩,hc,⟨-D-5*B,?_⟩⟩
    push_cast
    linarith
  · rintro ⟨ha,hb,hc,⟨D,hD⟩⟩
    obtain ⟨B,hB⟩ := hb
    refine ⟨ha,⟨B,hB⟩,hc,⟨-D-5*B,?_⟩⟩
    push_cast
    linarith

noncomputable def tPrimitiveP (A C : ℤ) : VecR :=
  tSlice 0 ((A:ℝ)/3) ((C:ℝ)-2*(A:ℝ)/3) 0

noncomputable def tPrimitiveQ (B D : ℤ) : VecR :=
  tSlice (B:ℝ) 0 0 (D:ℝ)

def tPNorm (A C : ℤ) : ℤ := 2*A^2-4*A*C+3*C^2

def tQNorm (B D : ℤ) : ℤ := B^2+6*D^2

/-- Physical norm, without changing the original lattice or axis scales. -/
theorem t_primitive_plane_norm (A C B D : ℤ) (l k : ℝ) :
    normSq (l • tPrimitiveP A C + k • tPrimitiveQ B D) =
      l^2*(tPNorm A C : ℝ)+k^2*(tQNorm B D : ℝ) := by
  simp only [tPrimitiveP,tPrimitiveQ,tSlice,normSq,tPNorm,tQNorm,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

/-- Membership retains both cross-axis differences, before any parity reduction. -/
theorem t_primitive_plane_lattice_iff (A C B D : ℤ) (l k : ℝ) :
    InOriginalLattice (l • tPrimitiveP A C + k • tPrimitiveQ B D) ↔
      IsInteger (2*k*B) ∧ IsInteger (2*l*A) ∧
        IsInteger (l*C-k*B) ∧ IsInteger (k*D-l*A) := by
  have hv : l • tPrimitiveP A C + k • tPrimitiveQ B D =
      tSlice (k*B) ((l*A)/3) (l*C-2*(l*A)/3) (k*D) := by
    funext n
    fin_cases n <;> simp [tPrimitiveP,tPrimitiveQ,tSlice] <;> ring
  rw [hv,t_slice_normalized_lattice_iff]
  ring_nf

/-- Primitivity forces both real direction coefficients to be half-integral. -/
theorem t_primitive_plane_half_integral (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1) (l k : ℝ)
    (hi : InOriginalLattice (l • tPrimitiveP A C + k • tPrimitiveQ B D)) :
    IsInteger (2*l) ∧ IsInteger (2*k) := by
  obtain ⟨hB,hA,⟨Y,hY⟩,⟨Z,hZ⟩⟩ :=
    (t_primitive_plane_lattice_iff A C B D l k).mp hi
  obtain ⟨M,hM⟩ := hA
  obtain ⟨L,hL⟩ := hB
  have hC : IsInteger ((2*l)*C) := by
    refine ⟨2*Y+L,?_⟩
    push_cast
    linarith
  have hD : IsInteger ((2*k)*D) := by
    refine ⟨2*Z+M,?_⟩
    push_cast
    linarith
  exact ⟨integer_of_coprime_products A C hAC (2*l) ⟨M,hM⟩ hC,
    integer_of_coprime_products B D hBD (2*k) ⟨L,hL⟩ hD⟩

/-- Integer parity as a real half-integrality condition. -/
theorem t_integer_half_iff (n : ℤ) : IsInteger ((n:ℝ)/2) ↔ 2 ∣ n := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have h : (n:ℝ)=2*(m:ℝ) := by linarith
    exact_mod_cast h
  · rintro ⟨m,rfl⟩
    exact ⟨m,by push_cast; ring⟩

/-- Complete primitive-plane lattice with integral labels and exact cross parity.
No independent-axis integer restriction is silently imposed. -/
theorem t_primitive_plane_parity_iff (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1) (l k : ℝ) :
    InOriginalLattice (l • tPrimitiveP A C + k • tPrimitiveQ B D) ↔
      ∃ M L : ℤ, l=(M:ℝ)/2 ∧ k=(L:ℝ)/2 ∧
        2 ∣ M*C-L*B ∧ 2 ∣ L*D-M*A := by
  constructor
  · intro hi
    obtain ⟨⟨M,hM⟩,⟨L,hL⟩⟩ := t_primitive_plane_half_integral A C B D hAC hBD l k hi
    have hl : l=(M:ℝ)/2 := by linarith
    have hk : k=(L:ℝ)/2 := by linarith
    obtain ⟨_,_,hY,hZ⟩ := (t_primitive_plane_lattice_iff A C B D l k).mp hi
    refine ⟨M,L,hl,hk,?_,?_⟩
    · apply (t_integer_half_iff _).mp
      convert hY using 1; push_cast; rw [hl,hk]; ring
    · apply (t_integer_half_iff _).mp
      convert hZ using 1; push_cast; rw [hl,hk]; ring
  · rintro ⟨M,L,rfl,rfl,hY,hZ⟩
    rw [t_primitive_plane_lattice_iff]
    refine ⟨⟨L*B,?_⟩,⟨M*A,?_⟩,?_,?_⟩
    · push_cast; ring
    · push_cast; ring
    · convert (t_integer_half_iff _).mpr hY using 1; push_cast; ring
    · convert (t_integer_half_iff _).mpr hZ using 1; push_cast; ring


/-- A primitive integer direction cannot have two even labels. -/
theorem t_primitive_not_both_even (A C : ℤ) (hAC : Int.gcd A C = 1) :
    ¬(A % 2 = 0 ∧ C % 2 = 0) := by
  rintro ⟨hA,hC⟩
  have hb : (1:ℤ)=A*Int.gcdA A C+C*Int.gcdB A C := by
    simpa only [hAC,Int.natCast_one] using Int.gcd_eq_gcd_ab A C
  have hh := congrArg (fun z : ℤ => z % 2) hb
  simp [Int.add_emod,Int.mul_emod,hA,hC] at hh

private theorem t_mod_two_cases (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by omega

/-- The exact cross parity allows either two even labels or two odd labels;
the latter occurs precisely when the two primitive axes glue modulo two. -/
theorem t_primitive_cross_parity_iff (A C B D M L : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1) :
    (2 ∣ M*C-L*B ∧ 2 ∣ L*D-M*A) ↔
      (M % 2 = 0 ∧ L % 2 = 0) ∨
      (M % 2 = 1 ∧ L % 2 = 1 ∧ A % 2 = D % 2 ∧ C % 2 = B % 2) := by
  have hnAC := t_primitive_not_both_even A C hAC
  have hnBD := t_primitive_not_both_even B D hBD
  simp only [Int.dvd_iff_emod_eq_zero]
  rcases t_mod_two_cases A with hA | hA <;>
    rcases t_mod_two_cases C with hC | hC <;>
    rcases t_mod_two_cases B with hB | hB <;>
    rcases t_mod_two_cases D with hD | hD <;>
    rcases t_mod_two_cases M with hM | hM <;>
    rcases t_mod_two_cases L with hL | hL <;>
    first
    | exact False.elim (hnAC ⟨hA,hC⟩)
    | exact False.elim (hnBD ⟨hB,hD⟩)
    | norm_num [Int.sub_emod,Int.mul_emod,hA,hC,hB,hD,hM,hL]

/-- All primitive lattice points, retaining the two simultaneous parity branches. -/
theorem t_primitive_plane_gluing_iff (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1) (l k : ℝ) :
    InOriginalLattice (l • tPrimitiveP A C + k • tPrimitiveQ B D) ↔
      ∃ M L : ℤ, l=(M:ℝ)/2 ∧ k=(L:ℝ)/2 ∧
        ((M % 2 = 0 ∧ L % 2 = 0) ∨
         (M % 2 = 1 ∧ L % 2 = 1 ∧ A % 2 = D % 2 ∧ C % 2 = B % 2)) := by
  rw [t_primitive_plane_parity_iff A C B D hAC hBD]
  simp only [← t_primitive_cross_parity_iff A C B D _ _ hAC hBD]

end DesertOctavian.V140
