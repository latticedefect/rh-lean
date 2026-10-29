-- GENERATED from new-physics/brandt_bridge/BrandtBridge/HermiteBiehler.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.L_ne_zero_of_HBOn as RH.CMStrip.L_ne_zero_of_HBOn (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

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

/-- **The open input in Hermite–Biehler form.** If the strip levels are eventually dominated on every compact of
`Re s > θ`, `L(η)` is zero-free there. -/
@[blueprint "thm:cmstrip-l-ne-zero-of-hbon"]
theorem L_ne_zero_of_HBOn (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hHB : ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, HBDominantOn (levels k) K)
    (s : ℂ) (hs : θ < s.re) : T.L s ≠ 0 := by sorry

end CMStrip

end

end RH
