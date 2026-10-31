-- GENERATED from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: RH.DeepRH.tail_tendstoLocallyUniformlyOn
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.DeepRHPrime = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_DeepRH_tail_tendstoLocallyUniformlyOn.solution`;
-- 3 inline helper(s) kept `private` in their source namespaces: ['norm_cpow_neg_le', 'rpow_neg_half_le', 'norm_tailTerm_le'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_DeepRH_PrimeSum'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_DeepRH_PrimeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

section

open Complex Filter Topology MeasureTheory Set

namespace RH.DeepRH
open Complex Filter Topology

private lemma norm_cpow_neg_le {n : ℕ} (hn : 2 ≤ n) {s : ℂ} {σ₀ : ℝ} (hσ : σ₀ ≤ s.re) :
    ‖(n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-σ₀) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)

private lemma rpow_neg_half_le {n : ℕ} (hn : 2 ≤ n) {σ₀ : ℝ} (hσ : 1 / 2 ≤ σ₀) : (n : ℝ) ^ (-σ₀) ≤ 3 / 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : (n : ℝ) ^ (-σ₀) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    rw [show ((3 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma norm_tailTerm_le (n : ℕ) {s : ℂ} {σ₀ : ℝ} (hσ0 : 1 / 2 ≤ σ₀) (hσ : σ₀ ≤ s.re) :
    ‖tailTerm n s‖ ≤ 2 * ((n : ℝ) ^ (2 * σ₀))⁻¹ := by
  unfold tailTerm
  split_ifs with hp
  · have hn := hp.two_le
    set z : ℂ := -((n : ℂ) ^ (-s)) with hz
    have hzn : ‖z‖ ≤ (n : ℝ) ^ (-σ₀) := by rw [hz, norm_neg]; exact norm_cpow_neg_le hn hσ
    have hz34 : ‖z‖ ≤ 3 / 4 := le_trans hzn (rpow_neg_half_le hn hσ0)
    have hlog := Complex.norm_log_one_add_sub_self_le (z := z) (by linarith)
    have hrw : Complex.log (1 - (n : ℂ) ^ (-s)) + (n : ℂ) ^ (-s) = Complex.log (1 + z) - z := by
      rw [hz]; ring_nf
    rw [hrw]
    have hinv : (1 - ‖z‖)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hinv0 : 0 ≤ (1 - ‖z‖)⁻¹ := inv_nonneg.mpr (by linarith)
    have hsq : ‖z‖ ^ 2 ≤ ((n : ℝ) ^ (2 * σ₀))⁻¹ := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      calc ‖z‖ ^ 2 ≤ ((n : ℝ) ^ (-σ₀)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
        _ = ((n : ℝ) ^ (2 * σ₀))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
          congr 1; push_cast; ring
    have hprod : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ((n : ℝ) ^ (2 * σ₀))⁻¹ * 4 :=
      mul_le_mul hsq hinv hinv0 (by positivity)
    calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hlog
      _ ≤ ((n : ℝ) ^ (2 * σ₀))⁻¹ * 4 / 2 := by linarith
      _ = 2 * ((n : ℝ) ^ (2 * σ₀))⁻¹ := by ring
  · simp only [norm_zero]
    positivity

/-- The prime-power tail converges locally uniformly on `Re s > 1/2` (unconditional). -/
theorem _root_.P2MW.S_RH_DeepRH_tail_tendstoLocallyUniformlyOn.solution :
    TendstoLocallyUniformlyOn (fun N s => ∑ n ∈ Finset.range N, tailTerm n s)
      (fun s => ∑' n, tailTerm n s) atTop {s : ℂ | 1 / 2 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s₀, hs₀K, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ : 1 / 2 < s₀.re := hKU hs₀K
  refine tendstoUniformlyOn_tsum_nat (u := fun n => 2 * ((n : ℝ) ^ (2 * s₀.re))⁻¹) ?_ ?_
  · exact (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left 2
  · intro n x hx
    exact norm_tailTerm_le n hσ.le (hmin hx)

end RH.DeepRH

end
