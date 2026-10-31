-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.blaschke_norm_le
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_blaschke_norm_le.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_blaschke_identity'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_blaschke_identity
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from WeilParity.lean
namespace RH

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace WeilParity

/-! ## The Weil distribution, prime side -/

/-! ## The Weil distribution is even -/

/-! ## Convolution squares and their parity -/

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-- The Blaschke bound `‖ā + z‖ ≤ ‖1 + a z‖` for `|a|, |z| ≤ 1`. -/
theorem _root_.P2MW.S_RH_WeilParity_blaschke_norm_le.solution {a z : ℂ} (ha : Complex.normSq a ≤ 1) (hz : Complex.normSq z ≤ 1) :
    ‖starRingEnd ℂ a + z‖ ≤ ‖1 + a * z‖ := by
  rw [show ‖starRingEnd ℂ a + z‖ = Real.sqrt (Complex.normSq (starRingEnd ℂ a + z)) from Complex.norm_def _,
    show ‖1 + a * z‖ = Real.sqrt (Complex.normSq (1 + a * z)) from Complex.norm_def _]
  apply Real.sqrt_le_sqrt
  have h1 : Complex.normSq a - 1 ≤ 0 := by linarith
  have h2 : (1 : ℝ) - Complex.normSq z ≥ 0 := by linarith
  nlinarith [blaschke_identity a z, mul_nonpos_of_nonpos_of_nonneg h1 h2, Complex.normSq_nonneg (1 + a * z)]

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
