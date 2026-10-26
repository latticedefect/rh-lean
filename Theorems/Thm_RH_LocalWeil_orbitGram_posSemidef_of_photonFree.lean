-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.LocalWeil.orbitGram_posSemidef_of_photonFree as RH.LocalWeil.orbitGram_posSemidef_of_photonFree (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LocalWeil_orbitGram_posSemidef_of_photonFree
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
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower WeilWindow BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-- **The orbit Gram matrix of a photon-free vector is positive semidefinite** (η rows: `⟪𝟙, v⟫ = 0`). The matrix is
`(pen ℓ (T(ℓ^j) v) (T(ℓ^k) v))_{j,k<m}`. -/
@[blueprint "thm:localweil-orbitgram-possemidef-of-photonfree"]
theorem orbitGram_posSemidef_of_photonFree (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0) (m : ℕ) :
    (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).PosSemidef := by p2m_exact_reverting @P2MW.S_RH_LocalWeil_orbitGram_posSemidef_of_photonFree.solution

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
