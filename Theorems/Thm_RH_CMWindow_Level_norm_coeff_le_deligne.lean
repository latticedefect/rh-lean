-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMWindow.Level.norm_coeff_le_deligne as RH.CMWindow.Level.norm_coeff_le_deligne (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMWindow_Level_norm_coeff_le_deligne
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Divisors

namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMWindow

namespace Level

variable (L : Level)

/-- **Positivity + Deligne:** `|S(n)| ≤ 6·d(n)√n`. -/
@[blueprint "thm:level-norm-coeff-le-deligne"]
theorem norm_coeff_le_deligne (n : ℕ) :
    ‖L.coeff n‖ ≤ 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by p2m_exact_reverting @P2MW.S_RH_CMWindow_Level_norm_coeff_le_deligne.solution

end Level

end CMWindow

end

end RH
