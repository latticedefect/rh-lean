-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.diff_eq_sum
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.KernelNotEventually = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenNotEventually_diff_eq_sum.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['primeCos_eq_from2'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_GoldenNotEventually'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Disjoint
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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

section

/-!

`kernel_ineq_not_eventually`: for `2 ≤ x^φ` there is no `τ₁` with `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` for
all `τ ≥ τ₁`. (a) `coeff_zero_of_nonneg_tail`: a finite cosine sum `≥ 0` on a half-line has zero coefficient at every
isolated positive frequency. (b) the frequency `log 2 / φ < log 2` occurs only in `P_{φ,x^φ}`, coefficient `−log 2/√2`.
(c) `k(τ/φ) ≤ k(τ)` is the sealed `RH.Thesis.Golden.archKernel_mono`. LSP-checked at the pin, pure trio. Intake.
-/

open MeasureTheory RH.Thesis

namespace RH.Thesis.GoldenNotEventually

private lemma primeCos_eq_from2 (lam y τ : ℝ) :
    primeCos lam y τ = ∑ n ∈ Finset.Icc 2 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam)) := by
  unfold primeCos
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc (by norm_num) le_rfl)
  intro n hn hn'
  simp only [Finset.mem_Icc] at hn hn'
  have : n = 1 := by omega
  subst this
  simp

lemma _root_.P2MW.S_RH_Thesis_GoldenNotEventually_diff_eq_sum.solution (lam x y τ : ℝ) :
    primeCos 1 x τ - primeCos lam y τ = ∑ j ∈ idx ⌊x⌋₊ ⌊y⌋₊, cc j * Real.cos (τ * aa lam j) := by
  rw [primeCos_eq_from2, primeCos_eq_from2, idx, Finset.sum_union]
  · rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro n _
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp only [cc, aa, h1, h2, if_true, div_one]
    · apply Finset.sum_congr rfl; intro m _
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [cc, aa, h1, h2, if_false, one_ne_zero]
      ring
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨n, _, rfl⟩ := h1
    obtain ⟨m, _, hm⟩ := h2
    omega

end RH.Thesis.GoldenNotEventually

end
