-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.PencilGaps.riemannHypothesis_of_eichlerGram_sectors as RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter

namespace PencilGaps
open BrandtTower WeilParity WeilWindow CMStrip

/-! ## 0. A vector of prescribed Eichler square -/

/-! ## 1. WeilWindow -/

/-! ## 2. WeilParity -/

section Sectors
variable {p q : ℕ} (B : BrandtTower p) (B' : BrandtTower q)

/-- **RH from Eichler Gram identities on the two sectors**, through Weil's criterion. `WeilCriterion` and
`ArchIntegrable` stay hypotheses; the even and odd sectors may use different Brandt levels. -/
@[blueprint "thm:pencilgaps-riemannhypothesis-of-eichlergram-sectors"]
theorem riemannHypothesis_of_eichlerGram_sectors (hW : WeilCriterion)
    (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors.solution

end Sectors

/-! ## 3. The Π₁ side -/

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
