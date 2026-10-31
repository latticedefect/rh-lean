-- GENERATED from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.archKernel_zero_ge
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Band = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_archKernel_zero_ge.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_hasSum_t0', 'RH_Thesis_CC_sum_t0_ge']; bundles: ['Def_RH_Thesis_CC'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_Thesis_CC_sum_t0_ge
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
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
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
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
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

/-!

Consolidated scratch file (series for `archKernel`, step-function bathtub, the `Q = -d^2/dw^2 + 1/4` reduction, and a Plancherel excerpt
from `base/BaseCase.lean`).  Not built; not in the repository's lake roots; checked with the lean-lsp tools only.

Main results (standard kernel foundations only: propext, Classical.choice, Quot.sound):
* `exists_Qpre`          photon-free window `g` = `h/4 - h''` for a window `h` of the same level (CC section 3, Lemma 3, in our coordinates)
* `poleMoment_Q`         conversely `Q h` is photon-free
* `cosTransform_Q`       `ĝ = (τ² + 1/4) ĥ`
* `archKernel_zero_gt`, `archKernel_ge_partial`   certified lower bounds for `k`
* `step_bathtub`         the abstract bathtub inequality
* `photonFree_le_seven_fifths`   photon-free positivity at every level `1 < x ≤ 7/5` (no `ĝ(0) = 0` needed)
-/

namespace RH.Thesis.CC

section arch
open RH.Thesis

/-- **Lower bound for `k(0)`**: `k(0) + log π + γ ≥ Σ_{n<N} t0 n − (3/4)/(N − 1/8)`. -/
theorem _root_.P2MW.S_RH_Thesis_CC_archKernel_zero_ge.solution (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, t0 n - (3 / 4 : ℝ) / ((N : ℝ) - 1 / 8)
      ≤ archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant := by
  have hT := RH.Thesis.CC.hasSum_t0.tendsto_sum_nat
  apply ge_of_tendsto hT
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  have := RH.Thesis.CC.sum_t0_ge N hN M hM
  have hMp : (0 : ℝ) < (M : ℝ) - 1 / 8 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast le_trans hN hM
    linarith
  have : 0 ≤ (3 / 4 : ℝ) * (1 / ((M : ℝ) - 1 / 8)) := by positivity
  have e : (3 / 4 : ℝ) / ((N : ℝ) - 1 / 8) = (3 / 4 : ℝ) * (1 / ((N : ℝ) - 1 / 8)) := by ring
  rw [e]
  nlinarith

end arch

end RH.Thesis.CC

/-! # Hilbert–Schmidt band bounds (new) -/

namespace RH.Thesis.CC.Band
open MeasureTheory Set Real

/-! ## Level `17/10`: nodes at `j/2`, `j ≤ 24` -/

section level17
open RH.Thesis

/-! ### Lower bounds for `k(j/2)`, `j ≤ 24`, by kernel computation over `ℚ` -/

end level17

end RH.Thesis.CC.Band

end
