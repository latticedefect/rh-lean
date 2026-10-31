-- GENERATED from new-physics/brandt_bridge/BrandtBridge/KreinLanger.lean @ 406163015 :: BrandtBridge.Bridge.KreinLanger.W_pen_isometry
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_KreinLanger_W_pen_isometry.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_KreinLanger_W_ip_isometry'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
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
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_WeilWindow_WeilOf
import Definitions.Def_RH_WeilWindow_WeilCriterionOf
import Definitions.Def_RH_WeilWindow_WindowPositive
import Definitions.Def_RH_WeilWindow_RowCoeff
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Definitions.Def_RH_HilbertPolya_Tower
import Definitions.Def_RH_HilbertPolya_LemmaA
import Definitions.Def_RH_KreinLanger_OpM
import Definitions.Def_RH_PencilGaps_BrandtTower
import Theorems.Thm_RH_KreinLanger_W_ip_isometry
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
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

/-! ### 3. W -/

theorem _root_.P2MW.S_RH_KreinLanger_W_pen_isometry.solution (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    B.pen ℓ (B.T p *ᵥ u) (B.T p *ᵥ v) = B.pen ℓ u v := by
  have h : ∀ x : Fin B.H → ℂ, B.T ℓ *ᵥ (B.T p *ᵥ x) = B.T p *ᵥ (B.T ℓ *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← B.T_level_comm ℓ]
  simp only [pen, h, W_ip_isometry]

/-! ### 2a. Hecke commutation -/

/-! ### 2b. The flow -/

/-! ### 2c. The flow on the Brandt module -/

/-! ### 4. Kernels of isometric orbits -/

/-! ### 5. Realisations -/

/-! ### 6. The Brandt flow as a realisation datum -/

end KreinLanger
end
end RH
