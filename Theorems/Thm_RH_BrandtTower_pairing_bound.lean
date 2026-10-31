-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.pairing_bound as RH.BrandtTower.pairing_bound (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_pairing_bound
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

/-- **The coefficient bound of a pairing**, as `CMWindow.Level.norm_coeff_le_deligne` states it in spectral form:
photon term plus `d(n)√n` times the cusp mass. -/
@[blueprint "thm:brandttower-pairing-bound"]
theorem pairing_bound (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T n *ᵥ v)‖ ≤
      sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * (B.ip (B.cusp v) (B.cusp v)).re := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_pairing_bound.solution

end BrandtTower

end

end RH
