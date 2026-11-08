import Theorems.Thm_RH_E8Hodge_lattice_hodgeHyp
import Theorems.Thm_RH_E8Hodge_lattice_photonFree
open RH.E8Hodge Matrix CartanMatrix

theorem A0_transpose : A0ᵀ = A0 := by
  have hU : (U2)ᵀ = U2 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hC : C8ᵀ = C8 := by
    unfold C8; rw [Matrix.transpose_map, E₈_isSymm.eq]
  unfold A0; rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, hU, hC, Matrix.transpose_zero]

theorem latB_symm (a b : Idx → ℝ) : latB a b = latB b a := by
  unfold latB negForm
  simp only [LinearMap.neg_apply, Matrix.toBilin'_apply']
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A0_transpose, dotProduct_comm]

theorem latB_H : latB Hcls Hcls = 2 := by
  have h := lattice_photonFree.1
  unfold latB negForm
  simp only [LinearMap.neg_apply, Matrix.toBilin'_apply']
  rw [dotProduct_comm] at h; linarith

#print axioms latB_symm
#print axioms latB_H
