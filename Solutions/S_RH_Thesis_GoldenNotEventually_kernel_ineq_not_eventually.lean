-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.kernel_ineq_not_eventually
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.KernelNotEventually = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenNotEventually_kernel_ineq_not_eventually.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_GoldenNotEventually_coeff_zero_of_nonneg_tail', 'RH_Thesis_GoldenNotEventually_diff_eq_sum']; bundles: ['Def_RH_Thesis_GoldenNotEventually'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_GoldenNotEventually_coeff_zero_of_nonneg_tail
import Theorems.Thm_RH_Thesis_GoldenNotEventually_diff_eq_sum
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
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

section

/-!

`kernel_ineq_not_eventually`: for `2 ≤ x^φ` there is no `τ₁` with `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` for
all `τ ≥ τ₁`. (a) `coeff_zero_of_nonneg_tail`: a finite cosine sum `≥ 0` on a half-line has zero coefficient at every
isolated positive frequency. (b) the frequency `log 2 / φ < log 2` occurs only in `P_{φ,x^φ}`, coefficient `−log 2/√2`.
(c) `k(τ/φ) ≤ k(τ)` is the sealed `RH.Thesis.Golden.archKernel_mono`. LSP-checked at the pin, pure trio. Intake.
-/

open MeasureTheory RH.Thesis

namespace RH.Thesis.GoldenNotEventually

/-- **The golden kernel inequality is never eventually true.** -/
theorem _root_.P2MW.S_RH_Thesis_GoldenNotEventually_kernel_ineq_not_eventually.solution {x : ℝ} (hx : 2 ≤ x ^ Real.goldenRatio) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ → (archKernel τ - archKernel (τ / Real.goldenRatio)) / 2
      ≤ primeCos 1 x τ - primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ := by
  rintro ⟨τ₁, hτ₁⟩
  have hφ := Real.one_lt_goldenRatio
  have hφ0 := Real.goldenRatio_pos
  set φ := Real.goldenRatio
  have hY : 2 ≤ ⌊x ^ φ⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h5 : 5 ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊ := by
    unfold idx; apply Finset.mem_union_right; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨2, ⟨le_rfl, hY⟩, rfl⟩
  have ha : ∀ j ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊, 0 < aa φ j := by
    intro j hj
    unfold idx at hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp only [aa, h1, h2, if_true]
      exact Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 < n))
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [aa, h1, h2, if_false, one_ne_zero]
      exact div_pos (Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 1 < m))) hφ0
  have ha5 : aa φ 5 = Real.log 2 / φ := by simp [aa]
  have hd : ∀ j ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊, j ≠ 5 → aa φ j ≠ aa φ 5 := by
    intro j hj hj5
    rw [ha5]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold idx at hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      simp only [aa, h1, h2, if_true]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have : Real.log 2 / φ < Real.log 2 := div_lt_self hl2 hφ
      intro heq; linarith
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [aa, h1, h2, if_false, one_ne_zero]
      intro heq
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hlog : Real.log m = Real.log 2 := by
        field_simp at heq; linarith
      have : (m : ℝ) = 2 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by norm_num)) hlog
      have : m = 2 := by exact_mod_cast this
      exact hj5 (by omega)
  have hf : ∀ τ, max τ₁ 0 ≤ τ → 0 ≤ ∑ j ∈ idx ⌊x⌋₊ ⌊x ^ φ⌋₊, cc j * Real.cos (τ * aa φ j) := by
    intro τ hτ
    rw [← RH.Thesis.GoldenNotEventually.diff_eq_sum]
    have h0 : 0 ≤ τ := le_trans (le_max_right _ _) hτ
    have hmono := RH.Thesis.Golden.archKernel_mono (div_nonneg h0 hφ0.le) (div_le_self h0 hφ.le)
    have := hτ₁ τ (le_trans (le_max_left _ _) hτ)
    linarith
  have hc5 := RH.Thesis.GoldenNotEventually.coeff_zero_of_nonneg_tail _ cc (aa φ) ha h5 hd hf
  have : cc 5 = -(Real.log 2 / Real.sqrt 2) := by
    simp [cc, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  rw [this] at hc5
  have : 0 < Real.log 2 / Real.sqrt 2 := div_pos (Real.log_pos (by norm_num)) (by positivity)
  linarith

end RH.Thesis.GoldenNotEventually

end
