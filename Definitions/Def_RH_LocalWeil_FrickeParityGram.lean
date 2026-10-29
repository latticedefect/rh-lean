-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_LocalWeil_FrickeParityGram: orbitVec, FrickeParityGram.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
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
import Definitions.Def_RH_LocalWeil_OddWindowPositive
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

/-- The Hecke-orbit combination `Σ_{j<M} coef j · T(ℓ^j) v`. -/
def orbitVec (B : BrandtTower p) (ℓ M : ℕ) (coef : ℕ → ℂ) (v : Fin B.H → ℂ) : Fin B.H → ℂ :=
  ∑ j ∈ Finset.range M, coef j • (B.T (ℓ ^ j) *ᵥ v)

/-- **The Fricke-parity Gram recipe (UNTESTED; a definition only).** For the row family `F` of the target `T`
(`weilOf (etaCoeff T) a' k` is the pole-free Weil form of `T.L`), the prime `ℓ` and the window `N`: there are a
Fricke-odd row `r` (`T p (rowVec r) = −rowVec r`), a positive scalar `c`, a number `M` of Hecke frequencies
`j log ℓ = log (ℓ^j)`, `j < M`, all inside the window (`ℓ^j < N`), and coefficient maps `coef g : ℕ → ℂ` such that the
odd-sector window form of `L(η)` on odd test functions equals, up to `c`, the pencil Gram of the Fricke-odd row's
Hecke orbit:
`weilOf (etaCoeff T) a' k (conv g h) = c · pen ℓ (Σ_j coef g j · T(ℓ^j) P_r) (Σ_j coef h j · T(ℓ^j) P_r)`.
The coefficient map `g ↦ coef g` (the test function's data at the frequencies `log ℓ^j`) is left as existential data:
choosing it correctly is exactly what the recipe has to supply; no formula for it is claimed. This is the only
untested recipe respecting the shared Fricke symmetry; the gap sweep expects it false for the W1 reason. -/
def FrickeParityGram {T : StripTarget} (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (F : RowFamily B T.toTarget)
    (ℓ N : ℕ) : Prop :=
  ∃ (r : F.R) (c : ℝ) (M : ℕ) (coef : (ℝ → ℝ) → ℕ → ℂ),
    0 < c ∧ B.T p *ᵥ F.rowVec r = -F.rowVec r ∧ (∀ j, j < M → ℓ ^ j < N) ∧
    ∀ g h : ℝ → ℝ, IsTest g → IsTest h →
      (∀ u, g (-u) = -g u) → (∀ u, h (-u) = -h u) →
      (∀ u, Real.log N / 2 ≤ |u| → g u = 0) → (∀ u, Real.log N / 2 ≤ |u| → h u = 0) →
      weilOf (etaCoeff T) a' k (conv g h) =
        (c : ℂ) * B.pen ℓ (orbitVec B ℓ M (coef g) (F.rowVec r)) (orbitVec B ℓ M (coef h) (F.rowVec r))

end Orbit

end LocalWeil

end

end RH
