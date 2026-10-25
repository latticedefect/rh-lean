-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.strip_tendsto
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['logWindow_of_div_log'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_strip_tendsto.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_strip_tendsto_of_log'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_strip_tendsto_of_log
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

-- ---- from StripTendsto.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-! ### The sequence of levels -/

/-- `N/(√q log q) → ∞` gives the logarithmic window. -/
private lemma logWindow_of_div_log (levels : ℕ → StripLevel T)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (h : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) : LogWindow levels := by
  intro m
  have hinv : Tendsto (fun k => ((levels k).q)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq
  refine squeeze_zero' ?_ ?_ hinv
  · exact Filter.Eventually.of_forall (fun k => by
      have := (levels k).q_pos
      positivity)
  · filter_upwards [h.eventually_ge_atTop ((m : ℝ) + 1), hq.eventually_gt_atTop 1] with k hk hq1
    have hq0 : 0 < (levels k).q := by linarith
    have hsq : 0 < Real.sqrt (levels k).q := Real.sqrt_pos.2 hq0
    have hlog : 0 < Real.log (levels k).q := Real.log_pos hq1
    have h1 : ((m : ℝ) + 1) * Real.log (levels k).q ≤ ((levels k).N : ℝ) / Real.sqrt (levels k).q := by
      rw [le_div_iff₀ (by positivity)] at hk
      rw [le_div_iff₀ hsq]
      nlinarith
    have h2 : Real.exp (-(((levels k).N : ℝ) / Real.sqrt (levels k).q)) ≤
        Real.exp (-(((m : ℝ) + 1) * Real.log (levels k).q)) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(((m : ℝ) + 1) * Real.log (levels k).q)) = ((levels k).q ^ (m + 1))⁻¹ := by
      have e : ((m : ℝ) + 1) * Real.log (levels k).q = ((m + 1 : ℕ) : ℝ) * Real.log (levels k).q := by
        push_cast; ring
      rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq0]
    calc (levels k).q ^ m * Real.exp (-(((levels k).N : ℝ) / Real.sqrt (levels k).q))
        ≤ (levels k).q ^ m * ((levels k).q ^ (m + 1))⁻¹ := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((levels k).q)⁻¹ := by field_simp; ring

/-- **The connection: the levels converge to `T.L` on the strip.** the pair is strong, and the windows
outgrow `√q` by a logarithm (`N/(√q log q) → ∞`; for the CM levels `N/√q ≈ √p/|D|`). The main sum is a
smoothed partial sum of `T.L s` of length `√q`, exact inside the window. The dual sum vanishes on the
window and decays like `e^{−2πN/√q}` beyond it. -/
theorem _root_.P2MW.S_RH_CMStrip_strip_tendsto.solution (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (T.L) atTop {s : ℂ | 1 / 2 < s.re} := by
  have hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNlog
    filter_upwards [hq.eventually_ge_atTop (Real.exp 1)] with k hk
    have hq0 : 0 < (levels k).q := lt_of_lt_of_le (Real.exp_pos 1) hk
    have hlog1 : 1 ≤ Real.log (levels k).q := by
      rw [Real.le_log_iff_exp_le hq0]; exact hk
    rw [← div_div]
    exact div_le_self (by positivity) hlog1
  exact strip_tendsto_of_log levels hc hq hN (logWindow_of_div_log levels hq hNlog)

end CMStrip

end

end RH
