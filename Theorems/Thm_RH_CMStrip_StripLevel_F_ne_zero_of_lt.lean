-- GENERATED from new-physics/brandt_bridge/BrandtBridge/HermiteBiehler.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.StripLevel.F_ne_zero_of_lt as RH.CMStrip.StripLevel.F_ne_zero_of_lt (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_StripLevel_F_ne_zero_of_lt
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
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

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
@[blueprint "thm:cmstrip-striplevel-f-ne-zero-of-lt"]
theorem StripLevel.F_ne_zero_of_lt (L : StripLevel T) {s : ℂ} (hs : 0 < s.re)
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) : L.F s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_CMStrip_StripLevel_F_ne_zero_of_lt.solution

end CMStrip

end

end RH
