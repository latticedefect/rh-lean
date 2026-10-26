-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Theta.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Theta.ThetaAux.tail_mellin as RH.Theta.ThetaAux.tail_mellin (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Theta_ThetaAux_tail_mellin
import Definitions.Def_RH_Theta
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Theta

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

open Asymptotics in
/-- The Mellin transform of a function supported on `(1, ∞)` with exponential decay is entire. -/
@[blueprint "thm:theta-thetaaux-tail-mellin"]
lemma tail_mellin {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn f (Ici 1))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) :
    (∀ s : ℂ, MellinConvergent (indicator (Ioi 1) f) s) ∧
    (∀ s : ℂ, DifferentiableAt ℂ (mellin (indicator (Ioi 1) f)) s) := by p2m_exact_reverting @P2MW.S_RH_Theta_ThetaAux_tail_mellin.solution

end ThetaAux

end Theta

end

end RH
