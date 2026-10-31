-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ForwardZeros.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.strip_limit_of_zeros
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['L_continuousAt', 'isOpen_re_pos'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_strip_limit_of_zeros.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripTarget_L_differentiableOn', 'RH_CMStrip_strip_tendsto'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_StripTarget_L_differentiableOn
import Theorems.Thm_RH_CMStrip_strip_tendsto
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

-- ---- from ForwardZeros.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip

variable {T : StripTarget}

/-- The open half plane `Re s > 0` is open. -/
private lemma isOpen_re_pos : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `T.L` is continuous at every point of `Re s > 0`. -/
private lemma L_continuousAt (T : StripTarget) {s : ℂ} (hs : 0 < s.re) : ContinuousAt T.L s :=
  (T.L_differentiableOn.differentiableAt (isOpen_re_pos.mem_nhds hs)).continuousAt

/-- **O5.1** Limits of level zeros are zeros of `T.L`. -/
theorem _root_.P2MW.S_RH_CMStrip_strip_limit_of_zeros.solution (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {z : ℕ → ℂ} {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hz : Tendsto z atTop (𝓝 ρ)) (hzero : ∀ᶠ n in atTop, (levels (φ n)).F (z n) = 0) :
    T.L ρ = 0 := by
  have hconv := strip_tendsto levels hc hq hNlog
  have hconvφ : TendstoLocallyUniformlyOn (fun n => (levels (φ n)).F) T.L atTop
      {s : ℂ | 1 / 2 < s.re} := by
    intro u hu x hx
    obtain ⟨t, ht, h⟩ := hconv u hu x hx
    exact ⟨t, ht, hφ.eventually h⟩
  have hzH : Tendsto z atTop (𝓝[{s : ℂ | 1 / 2 < s.re}] ρ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hz.eventually
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ)⟩
  have hρ0 : 0 < ρ.re := by linarith
  have h1 : Tendsto (fun n => (levels (φ n)).F (z n)) atTop (𝓝 (T.L ρ)) :=
    hconvφ.tendsto_comp (L_continuousAt T hρ0).continuousWithinAt hρ hzH
  have h2 : Tendsto (fun n => (levels (φ n)).F (z n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique h1 h2

end CMStrip

end

end RH
