-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ForwardZeros.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.strip_zeroFree_iff
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['L_continuousOn', 'strip_zeroFree_iff_aux'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_strip_zeroFree_iff.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripTarget_L_differentiableOn', 'RH_CMStrip_strip_tendsto', 'RH_CMStrip_strip_zeros_light_up'].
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
import Theorems.Thm_RH_CMStrip_strip_zeros_light_up
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Extr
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

-- ---- from ForwardZeros.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip

variable {T : StripTarget}

/-- `T.L` is continuous on `Re s > 0`. -/
private lemma L_continuousOn (T : StripTarget) : ContinuousOn T.L {s : ℂ | 0 < s.re} :=
  T.L_differentiableOn.continuousOn

/-- Shared proof of O5.3 and O5.4: the equivalence at a boundary `θ ≥ ½` (with `hL2 : T.L 2 ≠ 0`). -/
private theorem strip_zeroFree_iff_aux (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    (∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  constructor
  · intro hL K hK hKc
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · exact Eventually.of_forall fun k z hz => by simp [hK0] at hz
    have hK0 : K ⊆ {s : ℂ | 0 < s.re} := fun z hz => by
      have := hK hz
      simp only [Set.mem_ofPred_eq] at this ⊢; linarith
    have hLc : ContinuousOn (fun z => ‖T.L z‖) K :=
      ((L_continuousOn T).mono hK0).norm
    obtain ⟨w, hw, hmin⟩ := hKc.exists_isMinOn hKne hLc
    have hm : 0 < ‖T.L w‖ := norm_pos_iff.mpr (hL w (hK hw))
    have hKH : K ⊆ {s : ℂ | 1 / 2 < s.re} := fun z hz => by
      have := hK hz
      simp only [Set.mem_ofPred_eq] at this ⊢; linarith
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_lt continuous_const Complex.continuous_re)).mp
      (strip_tendsto levels hc hq hNlog) K hKH hKc
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hm] with k hk z hz h0
    have hd := hk z hz
    rw [dist_eq_norm, h0, sub_zero] at hd
    have hmz : ‖T.L w‖ ≤ ‖T.L z‖ := hmin hz
    linarith
  · intro hlev s hs hLs
    set ε : ℝ := (s.re - θ) / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    have hK : Metric.closedBall s ε ⊆ {s : ℂ | θ < s.re} := by
      intro z hz
      have hd : dist z s ≤ ε := hz
      have hre : |z.re - s.re| ≤ ε := by
        calc |z.re - s.re| = |(z - s).re| := by simp
          _ ≤ ‖z - s‖ := Complex.abs_re_le_norm _
          _ = dist z s := (dist_eq_norm z s).symm
          _ ≤ ε := hd
      obtain ⟨h1, _⟩ := abs_le.mp hre
      show θ < z.re
      rw [hεdef] at h1; linarith
    have hev := hlev _ hK (isCompact_closedBall s ε)
    have hfr := strip_zeros_light_up hL2 levels hc hq hNlog (by linarith) hLs hε
    obtain ⟨k, ⟨z, hz, hzero⟩, hk⟩ := (hfr.and_eventually hev).exists
    exact hk z (Metric.mem_closedBall.mpr hz.le) hzero

/-- **O5.3** `T.L` is zero-free on `Re s > ½` iff the forward levels are eventually zero-free on every compact of
it (with `hL2 : T.L 2 ≠ 0`). -/
theorem _root_.P2MW.S_RH_CMStrip_strip_zeroFree_iff.solution (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    (∀ s : ℂ, 1 / 2 < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
  exact strip_zeroFree_iff_aux hL2 levels hc hq hNlog le_rfl

end CMStrip

end

end RH
