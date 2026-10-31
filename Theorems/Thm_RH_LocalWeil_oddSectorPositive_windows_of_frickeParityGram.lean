-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.LocalWeil.oddSectorPositive_windows_of_frickeParityGram as RH.LocalWeil.oddSectorPositive_windows_of_frickeParityGram (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LocalWeil_oddSectorPositive_windows_of_frickeParityGram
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
import Definitions.Def_RH_LocalWeil_OddWindowPositive
import Definitions.Def_RH_LocalWeil_FrickeParityGram
import Definitions.Def_RH_PencilGaps_BrandtTower
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower PencilGaps WeilWindow WeilParity BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

/-- **The recipe implies odd-sector window positivity** (conditional on `FrickeParityGram`): the odd-sector window form
of `L(η)` is `c` times the pencil form of a Fricke-odd vector, which is `≥ 0` since the Fricke-odd sector has no ghost
(`pen_frickeOdd_nonneg`). -/
@[blueprint "thm:localweil-oddsectorpositive-windows-of-frickeparitygram"]
theorem oddSectorPositive_windows_of_frickeParityGram {T : StripTarget} (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (F : RowFamily B T.toTarget) (ℓ N : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (h : FrickeParityGram B a' k F ℓ N) : OddWindowPositive (etaCoeff T) a' k N := by p2m_exact_reverting @P2MW.S_RH_LocalWeil_oddSectorPositive_windows_of_frickeParityGram.solution

end Orbit

end LocalWeil

end

end RH
