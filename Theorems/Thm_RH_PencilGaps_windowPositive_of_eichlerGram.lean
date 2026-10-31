-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.PencilGaps.windowPositive_of_eichlerGram as RH.PencilGaps.windowPositive_of_eichlerGram (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PencilGaps_windowPositive_of_eichlerGram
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
import Definitions.Def_RH_PencilGaps_BrandtTower
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter

namespace PencilGaps
open BrandtTower WeilParity WeilWindow CMStrip

/-! ## 0. A vector of prescribed Eichler square -/

/-! ## 1. WeilWindow -/

section Window
variable {p : ℕ} (B : BrandtTower p)

/-- **`WindowPositive` from an Eichler Gram identity (diagonal).** If on the window class the Weil form of `(a, a', k)`
equals the Eichler square `⟪v g, v g⟫` of a Brandt vector, the window form is positive: `⟪w, w⟫` is a nonnegative real
(`ip_self_re_nonneg`, `ip_self_im`; equivalently `(⟪w, w⟫).re = ‖toE w‖² ≥ 0`). The hypothesis is on exactly the
quantity `WindowPositive` uses, `weilOf a a' k (conv g g)`, for `g` in `WindowPositive`'s class. -/
@[blueprint "thm:pencilgaps-windowpositive-of-eichlergram"]
theorem windowPositive_of_eichlerGram (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (v : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hG : ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      weilOf a a' k (conv g g) = B.ip (v g) (v g)) :
    WindowPositive a a' k N := by p2m_exact_reverting @P2MW.S_RH_PencilGaps_windowPositive_of_eichlerGram.solution

end Window

/-! ## 2. WeilParity -/

/-! ## 3. The Π₁ side -/

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
