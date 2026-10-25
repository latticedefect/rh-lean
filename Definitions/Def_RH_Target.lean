-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Target.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_Target: Target.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

/-- **An abstract target L-function** for the probe. No axioms, no relations among the fields: whatever links them
(the signal is the inverse Mellin transform of `1/L`, `beta` the zero supremum of `L`) is a hypothesis of the
theorem that uses it. -/
structure Target where
  /-- The coefficient sequence of the target L-function (OpenAI: `normFiberCoeff (idealCoeff η)`). -/
  a : ℕ → ℂ
  /-- `signal c x`: the Gaussian-smoothed inverse Mellin transform of `1/L` at offset `c`
  (OpenAI: `HeckeSignal.signal η 1 c x`). -/
  signal : ℝ → ℝ → ℂ
  /-- The zero supremum of the target L-function (OpenAI: `HeckeZeroSupremum.beta`). -/
  beta : ℝ

end RH
