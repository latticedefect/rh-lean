-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.pairing_bound_prime
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_photon_cusp'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_pairing_bound_prime.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_mulVec_split', 'RH_BrandtTower_ip_photon_photon', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_BrandtTower_mass_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_ip_mulVec_split
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_mass_pos
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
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

private lemma ip_photon_cusp (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (photon B.H) (B.cusp v) = 0 := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  simp only [cusp, ip_sub_right, ip_smul_right, ip_photon_photon, photonCoeff]
  rw [div_mul_cancel₀ _ hm, sub_self]

/-- **Ramanujan at a prime, for every vector:** the cusp part of the pairing is at most `2√ℓ ⟪v^c, v^c⟫`. -/
theorem _root_.P2MW.S_RH_BrandtTower_pairing_bound_prime.solution (hH : 0 < B.H) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T ℓ *ᵥ v) - ((sigma ℓ * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt ℓ * (B.ip (B.cusp v) (B.cusp v)).re := by
  rw [B.ip_mulVec_split hH ℓ hℓp v, add_sub_cancel_left]
  exact B.ramanujan ℓ hℓ hℓp (B.cusp v) (B.ip_photon_cusp hH v)

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH
