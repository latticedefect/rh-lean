import Definitions.Def_RH_CascadeBridge

open Matrix RH.WeilCS RH.CascadeBridge

namespace T23

def DQ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1 / 2, 1, 1 / 3]
def BQ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 0; 1, 1, 1; 0, 3, 0]
def vQ : Fin 3 → ℚ := DQ *ᵥ fun _ => 1
def KQ : Matrix (Fin 3) (Fin 3) ℚ := vecMulVec vQ vQ - ((3 : ℚ) • DQ - DQ * BQ)
def WQ : Matrix (Fin 3) (Fin 3) ℚ := 1

theorem KQ_symm : KQᵀ = KQ := by decide +kernel
theorem BK : BQᵀ * KQ = KQ * BQ := by decide +kernel
theorem B1 : BQ *ᵥ (fun _ => 1) = (3 : ℚ) • (fun _ => 1) := by decide +kernel

noncomputable def f : ℚ →+* ℝ := Rat.castHom ℝ
noncomputable def KR : Matrix (Fin 3) (Fin 3) ℝ := KQ.map f
noncomputable def BR : Matrix (Fin 3) (Fin 3) ℝ := BQ.map f

theorem KR_symm : KRᵀ = KR := by rw [KR, ← Matrix.transpose_map, KQ_symm]
theorem BKR : BRᵀ * KR = KR * BR := by
  rw [BR, KR, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, BK]

noncomputable def B : LinearMap.BilinForm ℝ (Fin 3 → ℝ) := Matrix.toBilin' KR
def H : Fin 3 → ℝ := fun _ => 1

theorem B_apply (x y : Fin 3 → ℝ) : B x y = x ⬝ᵥ (KR *ᵥ y) := by simp [B, Matrix.toBilin'_apply']

theorem quad (x : Fin 3 → ℝ) : B x x =
    (x 0 / 2 + x 1 + x 2 / 3) ^ 2 - ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2) := by
  rw [B_apply]
  simp [KR, KQ, vQ, DQ, BQ, f, dotProduct, mulVec, Fin.sum_univ_succ, vecMulVec, Matrix.mul_apply]
  ring

theorem BH_right (x : Fin 3 → ℝ) : B x H = 11 / 6 * (x 0 / 2 + x 1 + x 2 / 3) := by
  rw [B_apply]
  simp [H, KR, KQ, vQ, DQ, BQ, f, dotProduct, mulVec, Fin.sum_univ_succ, vecMulVec, Matrix.mul_apply]
  ring

theorem hodge : HodgeHyp B H := by
  intro D hD
  rw [BH_right] at hD
  have hv : D 0 / 2 + D 1 + D 2 / 3 = 0 := by linarith
  rw [quad, hv]
  nlinarith [sq_nonneg (D 0 - D 1), sq_nonneg (D 1 - D 2)]

theorem pos : 0 < B H H := by rw [quad]; simp [H]; norm_num

end T23
#print axioms T23.hodge
#print axioms T23.BKR
