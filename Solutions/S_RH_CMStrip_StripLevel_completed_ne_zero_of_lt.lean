-- GENERATED from new-physics/brandt_bridge/BrandtBridge/HermiteBiehler.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.completed_ne_zero_of_lt
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_completed_ne_zero_of_lt.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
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
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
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

lemma _root_.P2MW.S_RH_CMStrip_StripLevel_completed_ne_zero_of_lt.solution (L : StripLevel T) {s : ℂ}
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) :
    completed L.coeff L.D L.q s ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact absurd h (not_lt.2 (norm_nonneg _))

end CMStrip

end

end RH
