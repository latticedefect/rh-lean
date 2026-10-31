-- GENERATED from new-physics/brandt_bridge/BrandtBridge/HermiteBiehler.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.F_ne_zero_of_lt
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_F_ne_zero_of_lt.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_completed_ne_zero_of_lt'].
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
import Definitions.Def_RH_CMStrip_HBDominant
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Theorems.Thm_RH_CMStrip_StripLevel_completed_ne_zero_of_lt
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from HermiteBiehler.lean
/-!
## Correction (2026-10-24, late)

`HBDominant L θ` is **false for every `θ < 1`** on a level with real coefficients: the Fricke identity gives
`completed D S q (2 − s) = −completed S D q s`, so `‖Λ_D(2 − s)‖ = ‖Λ_S(s)‖` for all `s`, and with real coefficients
`‖Λ_D(s)‖ = ‖Λ_S(s)‖` on the whole line `Re s = 1`, which lies in `Re s > θ`. So `LFunction_ne_zero_of_HB` is vacuous
below `1`. Domination below the level's line can only be stated with the reflection across `Re s = θ`
(`‖Λ_S(2θ − s)‖ < ‖Λ_S(s)‖`), and by Phragmén–Lindelöf that is equivalent to `Λ_S` having no zeros right of `θ`: a
restatement of the open input, not a mechanism. Kept for the record; the open input stands as in `brandt_rows_zeroFree_iff`.
-/

namespace RH

noncomputable section
open Filter Topology Complex Set

namespace CMStrip
open Theta

variable {T : StripTarget}

/-- **A dominated level has no zero.** `F = completed S D q s / ((√q/2π)^s Γ(s)) / c`, and every factor is nonzero
for `Re s > 0`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_F_ne_zero_of_lt.solution (L : StripLevel T) {s : ℂ} (hs : 0 < s.re)
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) : L.F s ≠ 0 := by
  unfold StripLevel.F
  have hX : (((Real.sqrt L.q / (2 * Real.pi) : ℝ) : ℂ) ^ s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    exact_mod_cast (div_pos (Real.sqrt_pos.2 L.q_pos) (by positivity)).ne'
  have hΓ : Complex.Gamma s ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have : s.re = -(m : ℝ) := by rw [hm]; simp
    linarith [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact div_ne_zero (div_ne_zero (L.completed_ne_zero_of_lt h) (mul_ne_zero hX hΓ)) L.c_ne

end CMStrip

end

end RH
