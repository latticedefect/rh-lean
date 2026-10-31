-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean @ 406163015 :: BrandtBridge.Bridge.Hurwitz.ne_zero_of_locally_zeroFree_limit
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Hurwitz_ne_zero_of_locally_zeroFree_limit.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Hurwitz_hurwitz_ne_zero_local'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero_local
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

-- ---- from Hurwitz.lean
namespace RH

noncomputable section
open Filter Topology Metric

namespace Hurwitz

/-- **The forcing condition, local form.** Levels converging locally uniformly to `L` on `Re s > ½`, with
each compact part of the half-plane eventually zero-free, force `L s ≠ 0` on `Re s > ½`. -/
theorem _root_.P2MW.S_RH_Hurwitz_ne_zero_of_locally_zeroFree_limit.solution (L : ℂ → ℂ) (_hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re})
    (hL2 : L 2 ≠ 0) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F L atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : L s ≠ 0 :=
  hurwitz_ne_zero_local (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hF hFne hconv
    (z₁ := 2) (by norm_num) hL2 s hs

end Hurwitz

end

end RH
