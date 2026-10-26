-- GENERATED from new-physics/brandt_bridge/BrandtBridge/KreinLanger.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_KreinLanger_Kernel: kernelMat, kernelMatIp.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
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
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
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

/-- The pencil kernel matrix of the orbit `t ↦ U t e₀` at times `t i`: `K i j = [U (t i) e₀, U (t j) e₀]_ℓ`. -/
def kernelMat (ℓ : ℕ) (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => B.pen ℓ (U (t i) e₀) (U (t j) e₀)

/-- The Eichler kernel matrix of the orbit. -/
def kernelMatIp (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => B.ip (U (t i) e₀) (U (t j) e₀)

end Kernel

/-! ### 5. Realisations -/

/-! ### 6. The Brandt flow as a realisation datum -/

end KreinLanger
end
end RH
