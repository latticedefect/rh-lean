-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.parity_nonvanishing
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_parity_nonvanishing.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_nonvanishing_of_ratio_bound', 'RH_WeilParity_parity_oddPart_zero'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_nonvanishing_of_ratio_bound
import Theorems.Thm_RH_WeilParity_parity_oddPart_zero
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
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
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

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

/-- **The engine on the Weil form:** written `Z = g + w·h` with `g = (Z(1) + Z(−1))/2` and `h = (Z(1) − Z(−1))/2`,
the ratio bound `‖h‖ ≤ ‖g‖` holds (`h = 0`), so `g + w·h ≠ 0` for `‖w‖ < 1` whenever `g ≠ 0`. -/
theorem _root_.P2MW.S_RH_WeilParity_parity_nonvanishing.solution {ge go : ℝ → ℝ} (he : Continuous ge) (hec : HasCompactSupport ge)
    (heven : ∀ u, ge (-u) = ge u) (ho : Continuous go) (hoc : HasCompactSupport go)
    (hodd : ∀ u, go (-u) = -go u) {w : ℂ} (hw : ‖w‖ < 1)
    (hg : (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0) :
    (((parityZ ge go 1 + parityZ ge go (-1)) / 2 : ℝ) : ℂ) +
      w * (((parityZ ge go 1 - parityZ ge go (-1)) / 2 : ℝ) : ℂ) ≠ 0 := by
  apply nonvanishing_of_ratio_bound hg hw
  rw [parity_oddPart_zero he hec heven ho hoc hodd 1]
  simp only [Complex.ofReal_zero, norm_zero]
  positivity

/-! ## What is left: the two sectors -/

end WeilParity

end

end RH
