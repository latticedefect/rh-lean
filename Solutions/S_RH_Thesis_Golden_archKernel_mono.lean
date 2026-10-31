-- GENERATED from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.archKernel_mono
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenDilation = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Golden_archKernel_mono.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['term_re'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

On the frozen `RH.Thesis.archKernel` / `cosTransform`, checked through the Lean LSP at the pin (all pure trio):
* `archKernel_mono`: `k(τ) = Re ψ(¼ + iτ/2) − log π` is increasing on `τ ≥ 0` (from the sealed
  `RH.DigammaSeries.hasSum_digamma_of_re_pos`: every series term increases with `τ²`).
* `cosTransform_dilate`: `ĝ(·/λ)(τ) = λ ĝ(λτ)`; `archEnergy_dilate`: `E(g(·/λ)) = λ ∫₀^∞ ĝ(u)² k(u/λ) du`.
* `golden_two_sided`: stretching by `φ` gives `E(g_φ) ≤ φ E(g)`, shrinking by `1/φ` gives `φ⁻¹ E(g) ≤ E(g_{1/φ})`
  (integrability of the three archimedean integrands taken as hypotheses).
For a wide window `g` and its shrunken copy `h = g_{1/φ}` both halves read `E(g) ≤ φ E(h)`; the floor under `E(g)` against
the primes is the open part. Intake (not built).
-/

open Complex MeasureTheory RH.Thesis

namespace RH.Thesis.Golden

private lemma term_re (τ : ℝ) (m : ℕ) :
    (((m : ℂ) + 1)⁻¹ - ((1 / 4 + (τ : ℂ) / 2 * I) + m)⁻¹).re
      = 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by
  rw [Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring_nf

/-- **The archimedean kernel is increasing on `τ ≥ 0`.** -/
theorem _root_.P2MW.S_RH_Thesis_Golden_archKernel_mono.solution {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : archKernel a ≤ archKernel b := by
  have hs : ∀ τ : ℝ, HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2))
      ((Complex.digamma (1 / 4 + (τ : ℂ) / 2 * I)).re + Real.eulerMascheroniConstant) := by
    intro τ
    have h := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := 1 / 4 + (τ : ℂ) / 2 * I) (by simp)
    have hr := (Complex.reCLM.hasSum h)
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at hr
    refine hr.congr_fun ?_
    intro m
    exact (term_re τ m).symm
  have hle : ∀ m : ℕ, 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (a / 2) ^ 2)
      ≤ 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (b / 2) ^ 2) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 / 4 := by positivity
    have hsq : (a / 2) ^ 2 ≤ (b / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have : ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (b / 2) ^ 2)
        ≤ ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (a / 2) ^ 2) :=
      div_le_div_of_nonneg_left hm.le (by positivity) (by linarith)
    linarith
  have := hasSum_le hle (hs a) (hs b)
  unfold archKernel
  linarith

end RH.Thesis.Golden

end
