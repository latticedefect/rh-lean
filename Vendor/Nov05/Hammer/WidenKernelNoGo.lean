-- VENDORED from intake/raw/plans_2026-11-05/hammer/WidenKernelNoGo.lean@c7492c41 (whole file; commit c7492c41, every stretch fails in kernel form): the module laid out at Gate A as Plans.Nov05.Hammer.WidenKernelNoGo, minus the
-- declarations frozen in [], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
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

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenKernelNoGo.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.WidenKernelNoGo; `#print axioms` lines dropped.

namespace RH.Hammer.WidenKernelNoGo

open MeasureTheory RH.Thesis RH.Thesis.GoldenNotEventually

/-- **Any stretch `λ > 1` fails, in kernel form.** The golden no-go with `φ` replaced by an arbitrary `λ > 1` and `x^φ` by
any `y ≥ 2`; in particular the integer step `λ = log(n+1)/log n`, `y = n + 1` of `widen_core`. -/
theorem kernel_ineq_not_eventually_lam_vendored {lam x y : ℝ} (hl : 1 < lam) (hy : 2 ≤ y) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ → (archKernel τ - archKernel (τ / lam)) / 2
      ≤ primeCos 1 x τ - primeCos lam y τ := by
  rintro ⟨τ₁, hτ₁⟩
  have hφ := hl
  have hφ0 : 0 < lam := by linarith
  set φ := lam
  have hY : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have h5 : 5 ∈ idx ⌊x⌋₊ ⌊y⌋₊ := by
    unfold idx; apply Finset.mem_union_right; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨2, ⟨le_rfl, hY⟩, rfl⟩
  have ha : ∀ j ∈ idx ⌊x⌋₊ ⌊y⌋₊, 0 < aa φ j := by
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
  have hd : ∀ j ∈ idx ⌊x⌋₊ ⌊y⌋₊, j ≠ 5 → aa φ j ≠ aa φ 5 := by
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
  have hf : ∀ τ, max τ₁ 0 ≤ τ → 0 ≤ ∑ j ∈ idx ⌊x⌋₊ ⌊y⌋₊, cc j * Real.cos (τ * aa φ j) := by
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

/-- The integer step of `widen_core` specifically. -/
theorem widen_step_kernel_fails_vendored (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ →
      (archKernel τ - archKernel (τ / (Real.log ((n : ℝ) + 1) / Real.log n))) / 2
        ≤ primeCos 1 x τ - primeCos (Real.log ((n : ℝ) + 1) / Real.log n) ((n : ℝ) + 1) τ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  apply kernel_ineq_not_eventually_lam_vendored _ (by have h2 : (2:ℝ) ≤ n := (by exact_mod_cast hn); linarith)
  rw [lt_div_iff₀ hlog, one_mul]
  exact Real.log_lt_log (by linarith) (by linarith)

end RH.Hammer.WidenKernelNoGo
