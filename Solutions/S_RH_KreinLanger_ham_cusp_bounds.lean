-- GENERATED from new-physics/brandt_bridge/BrandtBridge/KreinLanger.lean @ 406163015 :: BrandtBridge.Bridge.KreinLanger.ham_cusp_bounds
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_KreinLanger_ham_cusp_bounds.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_self_re_eq', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_KreinLanger_ham_mulVec'].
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
import Theorems.Thm_RH_BrandtTower_ip_self_re_eq
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_KreinLanger_ham_mulVec
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

theorem _root_.P2MW.S_RH_KreinLanger_ham_cusp_bounds.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ((Real.sqrt ℓ - 1) ^ 2) * ‖B.toE w‖ ^ 2 ≤ (B.ip w (ham B ℓ *ᵥ w)).re ∧
      (B.ip w (ham B ℓ *ᵥ w)).re ≤ ((Real.sqrt ℓ + 1) ^ 2) * ‖B.toE w‖ ^ 2 := by
  have hram := B.ramanujan ℓ hℓ hℓp w hw
  have hram' : ‖B.ip w (B.T ℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (B.ip w w).re := hram
  have hre : (B.ip w (B.T ℓ *ᵥ w)).re ≤ ‖B.ip w (B.T ℓ *ᵥ w)‖ := Complex.re_le_norm _
  have hre' : -‖B.ip w (B.T ℓ *ᵥ w)‖ ≤ (B.ip w (B.T ℓ *ᵥ w)).re := by
    have := Complex.abs_re_le_norm (B.ip w (B.T ℓ *ᵥ w))
    linarith [neg_abs_le (B.ip w (B.T ℓ *ᵥ w)).re]
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by positivity)
  have hn : (B.ip w w).re = ‖B.toE w‖ ^ 2 := B.ip_self_re_eq w
  have hmain : (B.ip w (ham B ℓ *ᵥ w)).re = ((ℓ : ℝ) + 1) * ‖B.toE w‖ ^ 2 -
      (B.ip w (B.T ℓ *ᵥ w)).re := by
    rw [ham_mulVec, ip_sub_right, ip_smul_right, Complex.sub_re, ← hn]
    have : (((ℓ : ℂ) + 1) * B.ip w w).re = ((ℓ : ℝ) + 1) * (B.ip w w).re := by
      have e : ((ℓ : ℂ) + 1) = (((ℓ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    rw [this]
  rw [hn] at hram'
  rw [hmain]
  constructor
  · nlinarith
  · nlinarith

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
