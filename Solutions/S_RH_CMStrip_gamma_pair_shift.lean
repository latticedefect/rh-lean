-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.gamma_pair_shift
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_gamma_pair_shift.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from DualConductor.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-- **Item 7.** `Γ(2−s) = (1−s) Γ(1−s)`. -/
theorem _root_.P2MW.S_RH_CMStrip_gamma_pair_shift.solution (s : ℂ) (h : 1 - s ≠ 0 ∧ ∀ m : ℕ, 1 - s ≠ -m) :
    Complex.Gamma (2 - s) = (1 - s) * Complex.Gamma (1 - s) := by
  have := Complex.Gamma_add_one (1 - s) h.1
  have h2 : (1 : ℂ) - s + 1 = 2 - s := by ring
  rwa [h2] at this

end CMStrip

end

end RH
