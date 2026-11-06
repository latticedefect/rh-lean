-- VENDORED from intake/raw/plans_2026-11-05/hammer/WidenEps.lean@a3f53b2a (whole file; commit a3f53b2a, the dilation comparison is a knife edge): the module laid out at Gate A as Plans.Nov05.Hammer.WidenEps, minus the
-- declarations frozen in [], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_le_log_sharp
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_lt_sharp

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenEps.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Hammer.WidenEps; `#print axioms` lines dropped.

namespace RH.Hammer.WidenEps

open RH.Thesis RH.Thesis.GoldenNotEventually

/-- `|P_{λ,y}(τ)| ≤ Σ_{n ≤ y} Λ(n)/√n`. -/
lemma abs_primeCos_le_vendored (lam y τ : ℝ) :
    |primeCos lam y τ| ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n := by
  unfold primeCos
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)

/-- **The dilation no-go is an ε = 0 knife edge.** For every `ε > 0` and every stretch `λ ≥ 1`, the stretched kernel
eventually dominates `(1 − ε)` times the original one: the obstruction `kernel_ineq_not_eventually_lam_vendored` (a constant
`−log λ/2` against a mean-zero cosine sum) disappears as soon as a fraction `ε` of the level-`x` kernel, which grows like
`log τ`, is spent. -/
theorem kernel_ineq_eventually_eps_vendored {lam x y ε : ℝ} (hl : 1 ≤ lam) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ →
      (1 - ε) * (archKernel τ - 2 * primeCos 1 x τ) ≤ archKernel (τ / lam) - 2 * primeCos lam y τ := by
  set Bx := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n
  set By := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n
  have hBx : 0 ≤ Bx := Finset.sum_nonneg fun n _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hBy : 0 ≤ By := Finset.sum_nonneg fun n _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hl0 : 0 < lam := by linarith
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg hl
  set C := (23 + 2 * Bx + 2 * By + Real.log lam) / ε
  refine ⟨max (3 * lam) (2 * Real.pi * Real.exp C), fun τ hτ => ?_⟩
  have hτ3 : 3 * lam ≤ τ := le_trans (le_max_left _ _) hτ
  have hτE : 2 * Real.pi * Real.exp C ≤ τ := le_trans (le_max_right _ _) hτ
  have hτ3' : 3 ≤ τ := by nlinarith
  have hτpos : 0 < τ := by linarith
  have hτl : 3 ≤ τ / lam := by rw [le_div_iff₀ hl0]; linarith
  -- archimedean bounds
  have hlo := RH.Plans.DigammaFix.ArchLogSharp.archKernel_ge_log_sharp hτl
  have hhi := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp hτ3'
  set L := Real.log (τ / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsplit : Real.log (τ / lam / (2 * Real.pi)) = L - Real.log lam := by
    rw [show τ / lam / (2 * Real.pi) = (τ / (2 * Real.pi)) / lam by ring,
      Real.log_div (by positivity) hl0.ne']
  rw [hsplit] at hlo
  have h17a : 17 / (τ / lam) ≤ 17 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h17b : 17 / τ ≤ 17 / 3 := by
    rw [div_le_div_iff₀ hτpos (by norm_num)]; nlinarith
  have hL : C ≤ L := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hpi]; linarith
  have hεL : 23 + 2 * Bx + 2 * By + Real.log lam ≤ ε * L := by
    have := mul_le_mul_of_nonneg_left hL hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hP1 := abs_primeCos_le_vendored 1 x τ
  have hPl := abs_primeCos_le_vendored lam y τ
  have hP1' := neg_abs_le (primeCos 1 x τ)
  have hPl' := le_abs_self (primeCos lam y τ)
  have h1e : 0 ≤ 1 - ε := by linarith
  -- (1 − ε)(k(τ) − 2P₁) ≤ (1 − ε)(L + 17/3 + 2Bx)
  have hA : (1 - ε) * (archKernel τ - 2 * primeCos 1 x τ) ≤ (1 - ε) * (L + 17 / 3 + 2 * Bx) :=
    mul_le_mul_of_nonneg_left (by linarith) h1e
  have hB : (1 - ε) * (L + 17 / 3 + 2 * Bx) ≤ L + 17 / 3 + 2 * Bx - ε * L := by
    nlinarith
  linarith

/-- **The other end: at `τ = 0` no constant works.** If the level-`(n+1)` comb has a new prime power (`Λ(n+1) > 0`), the
pointwise comparison `(1 − ε) K_n(0) ≤ K^λ_{n+1}(0)` fails for every `ε ≥ 0`, at every stretch `λ`: `K_n(0) < 0`, so
shrinking it only raises it, and the new orbit lowers the stretched kernel by `2Λ(n+1)/√(n+1)`. With
`kernel_ineq_not_eventually_lam_vendored` (ε = 0 at τ → ∞) and `kernel_ineq_eventually_eps_vendored` (ε > 0 is fine at τ → ∞) this pins the
pointwise dilation comparison dead at τ = 0 for every constant; only window-invisible frequencies (a level-`n` magic term)
can repair it there. -/
theorem kernel_ineq_fails_at_zero_vendored {lam ε : ℝ} (n : ℕ) (hε : 0 ≤ ε)
    (hΛ : 0 < ArithmeticFunction.vonMangoldt (n + 1)) :
    archKernel (0 / lam) - 2 * primeCos lam ((n : ℝ) + 1) 0 < (1 - ε) * (archKernel 0 - 2 * primeCos 1 (n : ℝ) 0) := by
  have hk := RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_lt_sharp
  have hfl : ⌊((n : ℝ) + 1)⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
  have hfl0 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hP1 : primeCos 1 (n : ℝ) 0 = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m / Real.sqrt m := by
    unfold primeCos; rw [hfl0]; simp
  have hPl : primeCos lam ((n : ℝ) + 1) 0 =
      ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m / Real.sqrt m
        + ArithmeticFunction.vonMangoldt (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    unfold primeCos; rw [hfl]; simp [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have hB : 0 ≤ ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m / Real.sqrt m :=
    Finset.sum_nonneg fun m _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hnew : 0 < ArithmeticFunction.vonMangoldt (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    div_pos hΛ (Real.sqrt_pos.mpr (by positivity))
  rw [zero_div, hP1, hPl]
  set B := ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m / Real.sqrt m
  have hneg : archKernel 0 - 2 * B < 0 := by linarith
  nlinarith [mul_nonneg hε (neg_nonneg.mpr hneg.le)]

end RH.Hammer.WidenEps
