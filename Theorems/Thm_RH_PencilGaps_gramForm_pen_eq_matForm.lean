-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.PencilGaps.gramForm_pen_eq_matForm as RH.PencilGaps.gramForm_pen_eq_matForm (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PencilGaps_gramForm_pen_eq_matForm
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
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Filter.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter

namespace PencilGaps
open BrandtTower WeilWindow CMStrip

/-! ## 0. A vector of prescribed Eichler square -/

/-! ## 1. WeilWindow -/

/-! ## 2. WeilParity -/

/-! ## 3. The Π₁ side -/

section PiOne
variable {p : ℕ} (B : BrandtTower p)

/-- The Gram form of the pencil is the sesquilinear form of the matrix `(pen ℓ (vecᵢ) (vecⱼ))`. -/
@[blueprint "thm:pencilgaps-gramform-pen-eq-matform"]
lemma gramForm_pen_eq_matForm (ℓ : ℕ) {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, gramForm (B.pen ℓ) vec a b =
      matForm (Matrix.of fun i j => B.pen ℓ (vec i) (vec j)) a b := by p2m_exact_reverting @P2MW.S_RH_PencilGaps_gramForm_pen_eq_matForm.solution

end PiOne

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
