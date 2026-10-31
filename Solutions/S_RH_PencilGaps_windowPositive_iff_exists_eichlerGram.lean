-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015 :: BrandtBridge.Bridge.PencilGaps.windowPositive_iff_exists_eichlerGram
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PencilGaps_windowPositive_iff_exists_eichlerGram.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_PencilGaps_exists_vec_ip_self', 'RH_PencilGaps_windowPositive_of_eichlerGram'].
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
import Theorems.Thm_RH_PencilGaps_exists_vec_ip_self
import Theorems.Thm_RH_PencilGaps_windowPositive_of_eichlerGram
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from PencilGaps.lean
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

/-- **The diagonal Gram hypothesis is vacuous**: with `0 < H`, `WindowPositive` is equivalent to the existence of `v`
satisfying it. -/
theorem _root_.P2MW.S_RH_PencilGaps_windowPositive_iff_exists_eichlerGram.solution (hH : 0 < B.H) (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) :
    WindowPositive a a' k N ↔ ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ),
      ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
        weilOf a a' k (conv g g) = B.ip (v g) (v g) := by
  classical
  constructor
  · intro h
    have key : ∀ g : ℝ → ℝ, ∃ w : Fin B.H → ℂ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
        weilOf a a' k (conv g g) = B.ip w w := by
      intro g
      by_cases hg : IsTest g ∧ (∀ u, Real.log N / 2 ≤ |u| → g u = 0)
      · obtain ⟨h1, h2⟩ := h g hg.1 hg.2
        obtain ⟨w, hw⟩ := exists_vec_ip_self B hH h1
        refine ⟨w, fun _ _ => ?_⟩
        rw [hw]
        apply Complex.ext <;> simp [h2]
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
    choose v hv using key
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact windowPositive_of_eichlerGram B a a' k N v hv

end Window

/-! ## 2. WeilParity -/

/-! ## 3. The Π₁ side -/

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
