-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram as RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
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

/-- **At most one negative eigenvalue, for any Hermitian form that is a pencil Gram matrix.** Let `Q` be a Hermitian
`m × m` complex matrix whose sesquilinear form `matForm Q` equals `gramForm (pen ℓ) vec` for a family `vec` of Brandt
vectors. Then `Q` has at most one negative eigenvalue. Input: Deligne at the prime `ℓ` (the `ramanujan` field of the
tower, through `pen_cusp_nonneg`) and `0 < H`. -/
@[blueprint "thm:pencilgaps-polefreeform-nonegplane-of-pencilgram"]
theorem poleFreeForm_noNegPlane_of_pencilGram (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) (Q : Matrix (Fin m) (Fin m) ℂ) (hQ : Q.IsHermitian)
    (hGram : ∀ a b : Fin m → ℂ, matForm Q a b = gramForm (B.pen ℓ) vec a b) :
    (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by p2m_exact_reverting @P2MW.S_RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram.solution

end PiOne

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

end PencilGaps

end

end RH
