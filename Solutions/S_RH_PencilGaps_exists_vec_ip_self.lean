-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015 :: BrandtBridge.Bridge.PencilGaps.exists_vec_ip_self
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PencilGaps_exists_vec_ip_self.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_def'].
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
import Theorems.Thm_RH_BrandtTower_ip_def
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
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

section Vec
variable {p : ℕ} (B : BrandtTower p)

/-- With `0 < H`, every nonnegative real is the Eichler square `⟪w, w⟫` of some vector (a multiple of the first basis
vector). This is why the diagonal Gram hypotheses below are equivalent to the positivity they conclude. -/
lemma _root_.P2MW.S_RH_PencilGaps_exists_vec_ip_self.solution (hH : 0 < B.H) {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : Fin B.H → ℂ, B.ip w w = (x : ℂ) := by
  classical
  let i0 : Fin B.H := ⟨0, hH⟩
  refine ⟨Pi.single i0 ((Real.sqrt (x * B.weight i0) : ℝ) : ℂ), ?_⟩
  rw [BrandtTower.ip_def, Finset.sum_eq_single i0]
  · simp only [Pi.single_eq_same]
    have h1 : (starRingEnd ℂ) ((Real.sqrt (x * B.weight i0) : ℝ) : ℂ) =
        ((Real.sqrt (x * B.weight i0) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hw := B.weight_pos i0
    rw [Real.mul_self_sqrt (by positivity)]
    congr 1
    field_simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end Vec

/-! ## 1. WeilWindow -/

/-! ## 2. WeilParity -/

/-! ## 3. The Π₁ side -/

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
