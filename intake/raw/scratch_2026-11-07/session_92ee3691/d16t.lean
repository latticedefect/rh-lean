import Theorems.Thm_RH_E8Hodge_lattice_hodgeHyp
import Theorems.Thm_RH_E8Hodge_e8_posDef
open RH.E8Hodge RH.WeilCS Matrix

abbrev V16 := (Idx → ℝ) × (Fin 8 → ℝ)

noncomputable def B16 : LinearMap.BilinForm ℝ V16 :=
  latB.compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (negForm C8).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

def H16 : V16 := (Hcls, 0)

theorem B16_apply (a b : V16) : B16 a b = latB a.1 b.1 + negForm C8 a.2 b.2 := by
  simp [B16]

theorem B16_symm (a b : V16) : B16 a b = B16 b a := by
  rw [B16_apply, B16_apply, latB_symm, negForm_symm C8 C8_transpose]

theorem B16_H : B16 H16 H16 = 2 := by
  rw [B16_apply]; simp [H16, latB_H_H]

theorem B16_hodge : HodgeHyp B16 H16 := by
  intro D hD
  rw [B16_apply] at hD ⊢
  simp only [H16, map_zero, add_zero] at hD
  have h1 := lattice_hodgeHyp D.1 hD
  have hq := e8_posDef.posSemidef.dotProduct_mulVec_nonneg (x := D.2)
  simp only [star_trivial] at hq
  rw [negForm_apply]
  linarith

#print axioms B16_hodge
#print axioms B16_symm
