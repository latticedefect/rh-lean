-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.ip_photon_mulVec_cusp
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_ip_photon_mulVec_cusp.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_photon_mulVec'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_ip_photon_mulVec
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtTower.lean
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

/-- The cusp space is invariant under every `T n`, `n` coprime to the level. -/
lemma _root_.P2MW.S_RH_BrandtTower_ip_photon_mulVec_cusp.solution (n : ℕ) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : B.ip (photon B.H) (B.T n *ᵥ w) = 0 := by
  rw [ip_photon_mulVec B n hn, hw, mul_zero]

end BrandtTower

end

end RH
