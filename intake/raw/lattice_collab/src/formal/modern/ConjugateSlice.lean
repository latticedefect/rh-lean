import FullReturn

namespace DesertOctavian.V137
open V135

/-- The actual PB-coordinate slice for the conjugated noncircular component. -/
def slice {R : Type*} [CommRing R] (a b c d : R) : Fin 8 → R := ![a,0,0,b,c,0,d,0]

/-- Input in the represented plane, with both real plane parameters retained. -/
def ckIn {R : Type*} [CommRing R] (s u t x y l k : R) : Fin 8 → R :=
  slice (-l*s) (-k*u*y) (l*t) (2*k*u*x)

/-- Forced output in the inverse/sign convention of the conjugated component. -/
def ckOut {R : Type*} [CommRing R] (s u t x y l k : R) : Fin 8 → R :=
  slice (-k*s) (-l*u*y) (-k*t) (2*l*u*x)

/-- Exact membership in the original integer-coefficient lattice at scale 1/12.
The half-integral scalar coordinate and the factor-three coordinate are retained. -/
theorem slice_lattice_iff (a b c d : ℝ) :
    InOriginalLattice (slice a b c d) ↔
      IsInteger (2*a) ∧ IsInteger c ∧ IsInteger (3*b) ∧ IsInteger (d-a-b) := by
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
    simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul, latticeVec_apply,
      Generations.octB, slice, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    have hz1r : (z 1 : ℝ) = 0 := by linarith
    have hz2r : (z 2 : ℝ) = 0 := by linarith
    have hz37r : (5 : ℝ)*z 3+2*z 7=0 := by linarith
    have hz37 : 5*z 3+2*z 7=0 := by exact_mod_cast hz37r
    have hd3 : (2 : ℤ) ∣ z 3 := by omega
    obtain ⟨B,hB⟩ := hd3
    have hBr : (z 3 : ℝ) = 2*B := by exact_mod_cast hB
    refine ⟨⟨z 0,?_⟩,⟨z 4,?_⟩,⟨B,?_⟩,⟨z 6+5*B,?_⟩⟩
    · linarith
    · linarith
    · linarith
    · push_cast
      linarith
  · rintro ⟨⟨A,hA⟩,⟨C,hC⟩,⟨B,hB⟩,⟨H,hH⟩⟩
    refine ⟨![A,0,0,2*B,C,-8*B,H-5*B,-5*B],?_⟩
    funext i
    fin_cases i <;>
      simp only [physicalVec,castZ,Pi.smul_apply,smul_eq_mul,latticeVec_apply,
        Generations.octB,slice,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      push_cast <;> linarith

end DesertOctavian.V137
