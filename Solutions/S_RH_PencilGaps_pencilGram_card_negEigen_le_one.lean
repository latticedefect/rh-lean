-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015 :: BrandtBridge.Bridge.PencilGaps.pencilGram_card_negEigen_le_one
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PencilGaps_pencilGram_card_negEigen_le_one.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_pen_conj', 'RH_PencilGaps_gramForm_pen_eq_matForm', 'RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram'].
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
import Theorems.Thm_RH_BrandtTower_pen_conj
import Theorems.Thm_RH_PencilGaps_gramForm_pen_eq_matForm
import Theorems.Thm_RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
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
open BrandtTower WeilWindow CMStrip

/-! ## 0. A vector of prescribed Eichler square -/

/-! ## 1. WeilWindow -/

/-! ## 2. WeilParity -/

/-! ## 3. The Π₁ side -/

section PiOne
variable {p : ℕ} (B : BrandtTower p)

/-- **The explicit Gram matrix of the pencil is Hermitian with at most one negative eigenvalue.** -/
theorem _root_.P2MW.S_RH_PencilGaps_pencilGram_card_negEigen_le_one.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∃ hQ : (Matrix.of fun i j => B.pen ℓ (vec i) (vec j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  have hQ : (Matrix.of fun i j => B.pen ℓ (vec i) (vec j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, B.pen_conj]
  exact ⟨hQ, poleFreeForm_noNegPlane_of_pencilGram B ℓ hℓ hℓp hH vec _ hQ
    fun a b => (gramForm_pen_eq_matForm B ℓ vec a b).symm⟩

end PiOne

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
