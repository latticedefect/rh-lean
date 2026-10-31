-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.nonvanishing_of_ratio_bound
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_nonvanishing_of_ratio_bound.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_ne_zero_of_norm_lt'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_ne_zero_of_norm_lt
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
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

/-- The ratio engine: `g ≠ 0`, `‖w‖ < 1`, `‖h‖ ≤ ‖g‖` give `g + w·h ≠ 0`. -/
theorem _root_.P2MW.S_RH_WeilParity_nonvanishing_of_ratio_bound.solution {g h w : ℂ} (hg : g ≠ 0) (hw : ‖w‖ < 1) (hratio : ‖h‖ ≤ ‖g‖) :
    g + w * h ≠ 0 := by
  apply ne_zero_of_norm_lt
  calc ‖w * h‖ = ‖w‖ * ‖h‖ := norm_mul w h
    _ ≤ ‖w‖ * ‖g‖ := mul_le_mul_of_nonneg_left hratio (norm_nonneg w)
    _ < 1 * ‖g‖ := mul_lt_mul_of_pos_right hw (norm_pos_iff.mpr hg)
    _ = ‖g‖ := one_mul ‖g‖

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
