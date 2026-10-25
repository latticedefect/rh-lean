-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripLevel.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.CMStrip.StripTarget.L_differentiableOn as RH.CMStrip.StripTarget.L_differentiableOn (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_StripTarget_L_differentiableOn
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMStrip
open CMWindow

/-- The target's `L` is analytic on `Re s > 0` (`Λ` is entire for a strong pair; `π^s/Γ` is entire). -/
@[blueprint "thm:strip-l-differentiable"]
theorem StripTarget.L_differentiableOn (T : StripTarget) : DifferentiableOn ℂ T.L {s : ℂ | 0 < s.re} := by p2m_exact_reverting @P2MW.S_RH_CMStrip_StripTarget_L_differentiableOn.solution

open Theta

end CMStrip

end

end RH
