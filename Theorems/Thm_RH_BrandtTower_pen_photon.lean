-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtTower.pen_photon as RH.BrandtTower.pen_photon (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_pen_photon
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The pencil form -/

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-- `pen ℓ 𝟙 𝟙 = −(ℓ−1)² ⟪𝟙, 𝟙⟫`. -/
@[blueprint "thm:brandttower-pen-photon"]
theorem pen_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    (B.pen ℓ (photon B.H) (photon B.H)).re = -((ℓ : ℝ) - 1) ^ 2 * B.mass := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_pen_photon.solution

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH
