-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.StripLevel.F_eq_LSeries as RH.CMStrip.StripLevel.F_eq_LSeries (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_StripLevel_F_eq_LSeries
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.LSeries.Basic

namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMStrip
open CMWindow

open Theta

namespace StripLevel

variable {T : StripTarget} (L : StripLevel T)

/-- The continued evolution is the level's Dirichlet series where that converges (by the Fricke
identity, splitting `∫_0^∞ θ_S t^{s−1}` at `1`). -/
@[blueprint "thm:cmstrip-striplevel-f-eq-lseries"]
theorem F_eq_LSeries {s : ℂ} (hs : 5 / 2 < s.re) : L.F s = L.c⁻¹ * LSeries L.coeff s := by p2m_exact_reverting @P2MW.S_RH_CMStrip_StripLevel_F_eq_LSeries.solution

end StripLevel

end CMStrip

end

end RH
