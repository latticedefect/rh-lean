-- Certificate from compute/receipts/2026-10-29_hodge167/ (Sage BrandtModule(167), data.lean); checked by `decide` only.
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Ring.Int

namespace RH.Cert.Hodge167

def T2 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]
def W : Matrix (Fin 15) (Fin 15) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def G6 : Matrix (Fin 15) (Fin 15) ℤ := !![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6]
def v1 : Fin 15 → ℤ := ![0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
def v2 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
/-- `W = T₁₆₇` (Atkin–Lehner, the sheet swap) is an involution. -/
theorem W_sq : W * W = 1 := by decide

/-- `G·W` is symmetric for the Eichler metric `G = 6·diag(1/e_i)`. -/
theorem GW_symm : (G6 * W).transpose = G6 * W := by decide

/-- `G·T₂` is symmetric (T₂ self-adjoint in the Eichler metric). -/
theorem GT2_symm : (G6 * T2).transpose = G6 * T2 := by decide

/-- `v₁, v₂` span the golden kernel `ker(T₂² + T₂ − 1)`. -/
theorem golden_v1 : (T2 * T2 + T2 - 1).mulVec v1 = 0 := by decide
theorem golden_v2 : (T2 * T2 + T2 - 1).mulVec v2 = 0 := by decide

/-- The golden pair is W-odd: the sheet swap negates it. -/
theorem W_v1 : W.mulVec v1 = -v1 := by decide
theorem W_v2 : W.mulVec v2 = -v2 := by decide

/-- The twisted form `Q(x,y) = xᵀ G W y` on the golden pair is `−12·I`: negative definite. -/
theorem Q_golden : v1 ⬝ᵥ (G6 * W).mulVec v1 = -12 ∧ v2 ⬝ᵥ (G6 * W).mulVec v2 = -12 ∧
    v1 ⬝ᵥ (G6 * W).mulVec v2 = 0 := by decide

end RH.Cert.Hodge167
