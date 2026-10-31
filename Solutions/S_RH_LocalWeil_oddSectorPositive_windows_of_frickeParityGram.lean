-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.oddSectorPositive_windows_of_frickeParityGram
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['pen_self_im'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_oddSectorPositive_windows_of_frickeParityGram.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_pen_conj', 'RH_LocalWeil_orbitVec_frickeOdd', 'RH_LocalWeil_pen_frickeOdd_nonneg'].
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
import Definitions.Def_RH_LocalWeil_OddWindowPositive
import Definitions.Def_RH_LocalWeil_FrickeParityGram
import Definitions.Def_RH_PencilGaps_BrandtTower
import Theorems.Thm_RH_BrandtTower_pen_conj
import Theorems.Thm_RH_LocalWeil_orbitVec_frickeOdd
import Theorems.Thm_RH_LocalWeil_pen_frickeOdd_nonneg
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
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

-- ---- from PontryaginPencil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The pencil form -/

private lemma pen_self_im (ℓ : ℕ) (u : Fin B.H → ℂ) : (B.pen ℓ u u).im = 0 := by
  have h := B.pen_conj ℓ u u
  exact Complex.conj_eq_iff_im.1 h

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH


-- ---- from LocalWeil.lean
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
theorem _root_.P2MW.S_RH_LocalWeil_oddSectorPositive_windows_of_frickeParityGram.solution {T : StripTarget} (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (F : RowFamily B T.toTarget) (ℓ N : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (h : FrickeParityGram B a' k F ℓ N) : OddWindowPositive (etaCoeff T) a' k N := by
  intro g hg ho hs
  obtain ⟨r, c, M, coef, hc, hr, -, hG⟩ := h
  rw [hG g g hg hg ho ho hs hs]
  set w := orbitVec B ℓ M (coef g) (F.rowVec r) with hw
  have hodd : B.T p *ᵥ w = -w := orbitVec_frickeOdd B ℓ M (coef g) _ hr
  have h1 := pen_frickeOdd_nonneg B ℓ hℓ hℓp w hodd
  have h2 := B.pen_self_im ℓ w
  constructor
  · rw [Complex.re_ofReal_mul]; exact mul_nonneg hc.le h1
  · rw [Complex.im_ofReal_mul, h2, mul_zero]

end Orbit

end LocalWeil

end

end RH
