-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.Hurwitz.hurwitz_ne_zero as RH.Hurwitz.hurwitz_ne_zero (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Hurwitz_hurwitz_ne_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH

noncomputable section
open Filter Topology Metric

namespace Hurwitz

/-- **Hurwitz's theorem.** A locally uniform limit of zero-free analytic functions on a connected open set
has no zeros there, unless it vanishes identically. -/
@[blueprint "thm:hurwitz-hurwitz-ne-zero"]
theorem hurwitz_ne_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U) (hFne : ∀ k, ∀ z ∈ U, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Hurwitz_hurwitz_ne_zero.solution

end Hurwitz

end

end RH
