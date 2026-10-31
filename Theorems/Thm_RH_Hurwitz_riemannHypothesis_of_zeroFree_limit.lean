-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.Hurwitz.riemannHypothesis_of_zeroFree_limit as RH.Hurwitz.riemannHypothesis_of_zeroFree_limit (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH

noncomputable section
open Filter Topology Metric

namespace Hurwitz

/-- **The forcing condition.** Zero-free analytic `F_k` on `Re s > ½`, converging locally uniformly there to an
`L` that is analytic on `Re s > ½`, nonzero at `2`, and vanishes wherever `ζ` does (in the OpenAI tree,
`L(η₀, s) = ζ(s)·(…)`), give Mathlib's `RiemannHypothesis`. -/
@[blueprint "thm:hurwitz-riemannhypothesis-of-zerofree-limit"]
theorem riemannHypothesis_of_zeroFree_limit (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit.solution

end Hurwitz

end

end RH
