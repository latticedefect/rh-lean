import PhysicalLifts
import BalancedPlane

namespace DesertOctavian.V135

/-- Membership in the original integer coefficient lattice, at physical scale 1/12. -/
def InOriginalLattice (v : VecR) : Prop :=
  ∃ c : VecZ, physicalVec (latticeVec c) = v

theorem quaternion_lattice_iff (s u t w : ℝ) :
    InOriginalLattice (V134.quaternion s u t w) ↔
      (∃ S : ℤ, (S : ℝ) = s) ∧ (∃ T : ℤ, (T : ℝ) = t) ∧
      (∃ U : ℤ, (U : ℝ) = 2*u) ∧ (∃ W : ℤ, (W : ℝ) = u+w) := by
  constructor
  · rintro ⟨c,hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    have h4 := congrFun hc 4
    have h5 := congrFun hc 5
    have h6 := congrFun hc 6
    have h7 := congrFun hc 7
    simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul, latticeVec_apply,
      Generations.octB, V134.quaternion, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    have hc2r : (c 2 : ℝ) = 0 := by linarith
    have hc2 : c 2 = 0 := by exact_mod_cast hc2r
    have hc3r : (3 : ℝ)*c 1 + 2*c 3 = 0 := by linarith
    have hc3 : 3*c 1 + 2*c 3 = 0 := by exact_mod_cast hc3r
    have hc6r : (6 : ℝ)*c 0 + 32*c 3 + 12*c 6 = 0 := by linarith
    have hc6 : 6*c 0 + 32*c 3 + 12*c 6 = 0 := by exact_mod_cast hc6r
    have hc7r : (3 : ℝ)*c 1 + 6*c 3 - 6*c 5 + 12*c 7 = 0 := by linarith
    have hc7 : 3*c 1 + 6*c 3 - 6*c 5 + 12*c 7 = 0 := by exact_mod_cast hc7r
    have hdiv1 : (2 : ℤ) ∣ c 1 := by omega
    obtain ⟨U,hU⟩ := hdiv1
    have hc3U : c 3 = -3*U := by omega
    have hdiv0 : (2 : ℤ) ∣ c 0 := by omega
    obtain ⟨S,hS⟩ := hdiv0
    have hUr : (c 1 : ℝ) = 2*U := by exact_mod_cast hU
    have hSr : (c 0 : ℝ) = 2*S := by exact_mod_cast hS
    have hc3Ur : (c 3 : ℝ) = -3*U := by exact_mod_cast hc3U
    refine ⟨⟨S,?_⟩,⟨c 4,?_⟩,⟨U,?_⟩,⟨c 7 - 7*U,?_⟩⟩
    · linarith
    · linarith
    · linarith
    · push_cast
      linarith
  · rintro ⟨⟨S,hS⟩,⟨T,hT⟩,⟨U,hU⟩,⟨W,hW⟩⟩
    refine ⟨fourSquareCoefficients S T W (U-W),?_⟩
    rw [fourSquareLift_lattice]
    funext i
    fin_cases i <;>
      simp only [physicalVec, castZ, fourSquareLift, V134.quaternion,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> push_cast <;> linarith

end DesertOctavian.V135
