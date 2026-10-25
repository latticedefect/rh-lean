-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtTower_Metric: ip, mass, sigma, photonCoeff, cusp, sq.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-- The tower's inner product. -/
def ip (u v : Fin B.H → ℂ) : ℂ := eip B.weight u v

/-! ### Self-adjointness and the photon -/

/-- The photon mass `⟪𝟙, 𝟙⟫ = Σ 1/w_i`, as a real. -/
def mass : ℝ := ∑ i : Fin B.H, (B.weight i)⁻¹

/-- The photon eigenvalue is real: `σ₁(n)`. -/
def sigma (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ)

/-! ### The exact photon/cusp split -/

/-- The photon coefficient of `v`: `⟪𝟙, v⟫ / ⟪𝟙, 𝟙⟫`. -/
def photonCoeff (v : Fin B.H → ℂ) : ℂ := B.ip (photon B.H) v / (B.mass : ℂ)

/-- The cusp part of `v`: `v` minus its photon component. -/
def cusp (v : Fin B.H → ℂ) : Fin B.H → ℂ := v - B.photonCoeff v • photon B.H

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

/-- `√w_i`. -/
def sq (i : Fin B.H) : ℝ := Real.sqrt (B.weight i)

end BrandtTower

end

end RH
