import BoundaryKernel

namespace DesertOctavian.V139
open V135

/-- The actual PB slice occupied by the enlarged s=0 represented plane. -/
def boundarySlice {R : Type*} [CommRing R] (a b c d : R) : Fin 8 → R :=
  ![0,0,a,b,c,0,d,0]

/-- Exact original octB/12 lattice on the boundary slice. The half- and
third-integral coordinates remain coupled to their own plane coordinate. -/
theorem boundary_slice_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (boundarySlice a b c d) ↔
      IsInteger (2*a) ∧ IsInteger (a+c) ∧
        IsInteger (3*b) ∧ IsInteger (2*b+d) := by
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
      Generations.octB,boundarySlice,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    let A : ℤ := -z 2+5*z 3+2*z 7
    let B : ℤ := -4*z 2+8*z 3+3*z 7
    have hA : (A : ℝ) = 2*a := by
      dsimp [A]
      push_cast
      linarith
    have hB : (B : ℝ) = 3*b := by
      dsimp [B]
      push_cast
      linarith
    refine ⟨⟨A,hA⟩,⟨z 4+2*A,?_⟩,⟨B,hB⟩,⟨z 6+30*A+6*B,?_⟩⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rintro ⟨⟨A,hA⟩,⟨C,hC⟩,⟨B,hB⟩,⟨D,hD⟩⟩
    refine ⟨![0,0,3*A,12*A+2*B,C-2*A,-48*A-8*B,D-30*A-6*B,-28*A-5*B],?_⟩
    funext n
    fin_cases n <;>
      simp only [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
        Generations.octB,boundarySlice,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      push_cast <;> linarith

/-- The two intrinsic lattice-plane norms are integral binary forms. -/
theorem boundary_slice_norm (a b c d : ℝ) :
    normSq (boundarySlice (a/2) (b/3) (c-a/2) (d-2*b/3)) =
      (a^2-a*c+c^2)+(2*b^2-4*b*d+3*d^2) := by
  simp only [boundarySlice,normSq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

end DesertOctavian.V139
