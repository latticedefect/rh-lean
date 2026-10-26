-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PencilGaps.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.PencilGaps.cusp_hecke_contraction as RH.PencilGaps.cusp_hecke_contraction (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PencilGaps_cusp_hecke_contraction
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
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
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

/-! ## 4. HilbertPolya: the Brandt side of Lemma A -/

section Polya
variable {p : ℕ} (B : BrandtTower p)

/-- **Deligne as a contraction.** On the cusp hyperplane, `(2√ℓ)⁻¹ T ℓ` does not increase the Eichler norm
(`cusp_norm_bound` with `d(ℓ) = 2`). -/
@[blueprint "thm:pencilgaps-cusp-hecke-contraction"]
theorem cusp_hecke_contraction (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.toE ((((2 * Real.sqrt ℓ)⁻¹ : ℝ) : ℂ) • (B.T ℓ *ᵥ w))‖ ≤ ‖B.toE w‖ := by p2m_exact_reverting @P2MW.S_RH_PencilGaps_cusp_hecke_contraction.solution

end Polya

end PencilGaps

end

end RH
