-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015 :: BrandtBridge.Bridge.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_card_negEigen_le_one', 'RH_BrandtTower_pen_gram_noNegPlane'].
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
import Theorems.Thm_RH_BrandtTower_card_negEigen_le_one
import Theorems.Thm_RH_BrandtTower_pen_gram_noNegPlane
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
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

/-- **At most one negative eigenvalue, for any Hermitian form that is a pencil Gram matrix.** Let `Q` be a Hermitian
`m × m` complex matrix whose sesquilinear form `matForm Q` equals `gramForm (pen ℓ) vec` for a family `vec` of Brandt
vectors. Then `Q` has at most one negative eigenvalue. Input: Deligne at the prime `ℓ` (the `ramanujan` field of the
tower, through `pen_cusp_nonneg`) and `0 < H`. -/
theorem _root_.P2MW.S_RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) (Q : Matrix (Fin m) (Fin m) ℂ) (hQ : Q.IsHermitian)
    (hGram : ∀ a b : Fin m → ℂ, matForm Q a b = gramForm (B.pen ℓ) vec a b) :
    (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  refine card_negEigen_le_one Q hQ fun u v hneg => ?_
  have h := B.pen_gram_noNegPlane ℓ hℓ hℓp hH vec u v
  apply h
  obtain ⟨hind, hneg⟩ := hneg
  refine ⟨hind, fun c d hcd => ?_⟩
  have := hneg c d hcd
  rwa [hGram] at this

end PiOne

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
