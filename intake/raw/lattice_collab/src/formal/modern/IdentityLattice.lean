import BoundaryCoordinates

namespace DesertOctavian.V145
open V135

/-- Actual physical-coordinate carrier of the identity s=0 boundary. -/
def identitySSlice {R : Type*} [CommRing R] (a b c d : R) : Fin 8 → R :=
  ![a,b,0,0,0,c,0,d]

/-- Actual physical-coordinate carrier of the identity t=0 boundary. -/
def identityTSlice {R : Type*} [CommRing R] (a b c d : R) : Fin 8 → R :=
  ![0,a,b,0,c,d,0,0]

/-- Exact inversion of the original octB/12 lattice on the S carrier. -/
theorem identity_s_slice_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (identitySSlice a b c d) ↔
      IsInteger a ∧ IsInteger (2*b) ∧ IsInteger (2*c) ∧ IsInteger (d+b+c) := by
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
      Generations.octB,identitySSlice,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    let B : ℤ := -z 1-z 3
    have hB : (B : ℝ)=2*b := by dsimp [B]; push_cast; linarith
    refine ⟨⟨8*B-z 6,?_⟩,⟨B,hB⟩,⟨z 5-13*B,?_⟩,⟨z 7-7*B,?_⟩⟩ <;>
      push_cast <;> linarith
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩⟩
    refine ⟨![2*A,2*B,0,-3*B,0,13*B+C,-A+8*B,7*B+D],?_⟩
    funext n
    fin_cases n <;>
      simp only [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
        Generations.octB,identitySSlice,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      push_cast <;> linarith

/-- Exact inversion of the original octB/12 lattice on the T carrier. -/
theorem identity_t_slice_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (identityTSlice a b c d) ↔
      IsInteger (2*a) ∧ IsInteger (2*b) ∧ IsInteger (b+c) ∧ IsInteger (a+d) := by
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
      Generations.octB,identityTSlice,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    let A : ℤ := -z 1-z 3+4*z 2
    let B : ℤ := 3*z 2-z 5+2*z 7-z 1
    have hA : (A : ℝ)=2*a := by dsimp [A]; push_cast; linarith
    have hB : (B : ℝ)=2*b := by dsimp [B]; push_cast; linarith
    refine ⟨⟨A,hA⟩,⟨B,hB⟩,⟨z 4+2*B,?_⟩,⟨z 7-7*A+28*B,?_⟩⟩ <;>
      push_cast <;> linarith
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩⟩
    refine ⟨![0,2*A,3*B,-3*A+12*B,C-2*B,12*A-48*B+2*D,
      8*A-30*B,7*A-28*B+D],?_⟩
    funext n
    fin_cases n <;>
      simp only [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
        Generations.octB,identityTSlice,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      push_cast <;> linarith

/-- Reflecting e7 preserves the complete S carrier lattice. -/
theorem identity_s_slice_reflection_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (identitySSlice a b c (-d)) ↔
      InOriginalLattice (identitySSlice a b c d) := by
  rw [identity_s_slice_lattice_iff,identity_s_slice_lattice_iff]
  constructor <;> rintro ⟨ha,⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩⟩ <;>
    refine ⟨ha,⟨B,hB⟩,⟨C,hC⟩,⟨B+C-D,?_⟩⟩ <;> push_cast <;> linarith

/-- Reflecting the P plane {e2,e4} preserves the complete T carrier lattice. -/
theorem identity_t_slice_reflection_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (identityTSlice a (-b) (-c) d) ↔
      InOriginalLattice (identityTSlice a b c d) := by
  rw [identity_t_slice_lattice_iff,identity_t_slice_lattice_iff]
  have hb : 2*(-b)=-(2*b) := by ring
  have hc : -b+-c=-(b+c) := by ring
  rw [hb,hc,integer_neg_iff,integer_neg_iff]

end DesertOctavian.V145
