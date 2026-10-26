-- GENERATED from new-physics/brandt_bridge/BrandtBridge/KreinLanger.lean @ 406163015 :: BrandtBridge.Bridge.KreinLanger.kernelMat_stationary
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_KreinLanger_kernelMat_stationary.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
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
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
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

/-! ### 2a. Hecke commutation -/

/-! ### 2b. The flow -/

/-! ### 2c. The flow on the Brandt module -/

/-! ### 4. Kernels of isometric orbits -/

section Kernel
variable {m : ℕ}

/-- **Stationarity.** For a pencil-isometric group (only the semigroup law is used),
`K i j = [e₀, U (t j − t i) e₀]`: the kernel depends on the time difference only. -/
theorem _root_.P2MW.S_RH_KreinLanger_kernelMat_stationary.solution (ℓ : ℕ) (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ))
    (hiso : ∀ s u v, B.pen ℓ (U s u) (U s v) = B.pen ℓ u v)
    (hgrp : ∀ s s', U (s + s') = U s ∘ₗ U s') (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMat B ℓ U e₀ t i j = B.pen ℓ e₀ (U (t j - t i) e₀) := by
  have h : U (t j) e₀ = U (t i) (U (t j - t i) e₀) := by
    have := hgrp (t i) (t j - t i)
    rw [add_sub_cancel] at this
    rw [this]; rfl
  simp only [kernelMat, Matrix.of_apply]
  rw [h, hiso]

end Kernel

/-! ### 5. Realisations -/

/-! ### 6. The Brandt flow as a realisation datum -/

end KreinLanger
end
end RH
