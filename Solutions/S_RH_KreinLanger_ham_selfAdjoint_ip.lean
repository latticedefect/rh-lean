-- GENERATED from new-physics/brandt_bridge/BrandtBridge/KreinLanger.lean @ 406163015 :: BrandtBridge.Bridge.KreinLanger.ham_selfAdjoint_ip
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_sub_left'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_KreinLanger_ham_selfAdjoint_ip.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_def', 'RH_BrandtTower_ip_mulVec_left', 'RH_BrandtTower_ip_smul_left', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_KreinLanger_ham_mulVec'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Definitions.Def_RH_KreinLanger_Ham
import Definitions.Def_RH_KreinLanger_Kernel
import Definitions.Def_RH_KreinLanger_Realisation
import Theorems.Thm_RH_BrandtTower_ip_def
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_KreinLanger_ham_mulVec
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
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

private lemma ip_sub_left (u v w : Fin B.H → ℂ) : B.ip (u - v) w = B.ip u w - B.ip v w := by
  simp only [ip_def, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH


-- ---- from KreinLanger.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace KreinLanger
open BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The Hamiltonian -/

theorem _root_.P2MW.S_RH_KreinLanger_ham_selfAdjoint_ip.solution (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    B.ip (ham B ℓ *ᵥ u) v = B.ip u (ham B ℓ *ᵥ v) := by
  rw [ham_mulVec, ham_mulVec, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    B.ip_mulVec_left]
  have : (starRingEnd ℂ) ((ℓ : ℂ) + 1) = (ℓ : ℂ) + 1 := by simp
  rw [this]

/-! ### 3. W -/

/-! ### 2a. Hecke commutation -/

/-! ### 2b. The flow -/

/-! ### 2c. The flow on the Brandt module -/

/-! ### 4. Kernels of isometric orbits -/

/-! ### 5. Realisations -/

/-! ### 6. The Brandt flow as a realisation datum -/

end KreinLanger
end
end RH
