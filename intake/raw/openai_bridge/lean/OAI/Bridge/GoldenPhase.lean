import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The golden plane carries phase `π`, with `e` and `φ` (2026-10-20)

On a golden Hecke block the Hecke-2 matrix satisfies `B² + B = I` (Tom's `GoldenDiagonalPencil`).
On a 2-dimensional block where `B` is not a scalar this forces `tr B = −1` and `det B = −1`.
So the eigenvalues are `−φ` and `φ⁻¹`, and their product is `−1 = e^{iπ}`: the golden unit has
norm `−1`. Weight-2 data at prime levels 11–199 (`fricke2.sage`) give a golden plane at
23, 67, 107, 167, 191, 199. At 107, 167, 191 it is exactly the Fricke-odd sector, so Fricke also acts
there by `−1 = e^{iπ}`. Finally `π = 5·arccos(φ/2)`, since `cos(π/5) = φ/2`.

These are exact finite-level identities. They do not bound zeros.
-/

namespace OAI.Bridge.GoldenPhase

open Matrix Complex Real
open scoped goldenRatio

/-- **A non-scalar 2×2 golden block has trace `−1` and determinant `−1`.** -/
theorem golden_block_trace_det (B : Matrix (Fin 2) (Fin 2) ℝ) (hgold : B * B + B = 1)
    (hns : B 0 1 ≠ 0 ∨ B 1 0 ≠ 0 ∨ B 0 0 ≠ B 1 1) :
    Matrix.trace B = -1 ∧ B.det = -1 := by
  have e00 := congrFun (congrFun hgold 0) 0
  have e01 := congrFun (congrFun hgold 0) 1
  have e10 := congrFun (congrFun hgold 1) 0
  have e11 := congrFun (congrFun hgold 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  set a := B 0 0; set b := B 0 1; set c := B 1 0; set d := B 1 1
  have htr : a + d = -1 := by
    rcases hns with hb | hc | had
    · have : b * (a + d + 1) = 0 := by linarith [e01]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · linarith
    · have : c * (a + d + 1) = 0 := by linarith [e10]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc
      · linarith
    · have : (a - d) * (a + d + 1) = 0 := by nlinarith [e00, e11]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) had
      · linarith
  refine ⟨by rw [Matrix.trace_fin_two]; exact htr, ?_⟩
  rw [Matrix.det_fin_two]
  -- `bc = 1 − a − a²`, so `ad − bc = a(a + d + 1) − 1 = −1`
  have hbc : b * c = 1 - a - a ^ 2 := by nlinarith [e00]
  nlinarith [hbc, htr]

/-- The two eigenvalues are `−φ` and `φ⁻¹`: both are roots of `x² + x − 1`. -/
theorem golden_roots : (-φ) ^ 2 + (-φ) - 1 = 0 ∧ φ⁻¹ ^ 2 + φ⁻¹ - 1 = 0 ∧ (-φ) * φ⁻¹ = -1 := by
  have hφ : φ ≠ 0 := goldenRatio_ne_zero
  have hsq : φ ^ 2 = φ + 1 := goldenRatio_sq
  refine ⟨by nlinarith [hsq], ?_, by field_simp⟩
  rw [inv_goldenRatio]
  have hψ := goldenConj_sq
  nlinarith [hψ]

/-- **Phase `π`.** The golden determinant `−1` is `e^{iπ}`. -/
theorem golden_det_is_exp_pi_I (B : Matrix (Fin 2) (Fin 2) ℝ) (hgold : B * B + B = 1)
    (hns : B 0 1 ≠ 0 ∨ B 1 0 ≠ 0 ∨ B 0 0 ≠ B 1 1) :
    ((B.det : ℝ) : ℂ) = Complex.exp (Real.pi * Complex.I) := by
  rw [(golden_block_trace_det B hgold hns).2, Complex.exp_pi_mul_I]
  push_cast; ring

/-- `π = 5·arccos(φ/2)`: `cos(π/5) = φ/2`. -/
theorem cos_pi_div_five_eq_half_phi : Real.cos (Real.pi / 5) = φ / 2 := by
  rw [Real.cos_pi_div_five, goldenRatio]; ring

end OAI.Bridge.GoldenPhase

#print axioms OAI.Bridge.GoldenPhase.golden_block_trace_det
#print axioms OAI.Bridge.GoldenPhase.golden_det_is_exp_pi_I
#print axioms OAI.Bridge.GoldenPhase.golden_roots
#print axioms OAI.Bridge.GoldenPhase.cos_pi_div_five_eq_half_phi
