-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_CMStrip_StripLevel: LevelOf, StripLevel, F.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMStrip
open CMWindow

/-- **A level of the tower of `T`:** the spectral data plus the CM window `S(n) = c·a(n)` for `n < N`. -/
structure LevelOf (T : StripTarget) extends Level where
  c : ℂ
  c_ne : c ≠ 0
  N : ℕ
  cm_window : ∀ n, n < N → toLevel.coeff n = c * T.a n

open Theta

/-- **A level with its dual.** The level's spectral data and CM window (`LevelOf`), plus the dual
coefficients `D(n) = ⟨P_η, B(n) W P_η⟩`, the level `q = p`, and the Fricke identity of the level's theta
function. -/
structure StripLevel (T : StripTarget) extends LevelOf T where
  D : ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  dual_window : ∀ n, n < N → D n = 0
  dual_bound : ∀ n, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
  fricke : ∀ y : ℝ, 0 < y →
    theta toLevel.coeff q (1 / y) = -((y : ℂ) ^ 2) * theta D q y

namespace StripLevel

variable {T : StripTarget} (L : StripLevel T)

/-- The level's continued complex-time evolution, normalized by `c`. -/
def F (s : ℂ) : ℂ :=
  completed L.coeff L.D L.q s / ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ s) * Complex.Gamma s) / L.c

end StripLevel

end CMStrip

end

end RH
