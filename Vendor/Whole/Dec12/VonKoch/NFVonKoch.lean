-- MOVED from intake/raw/plans_2026-12-12/von_koch/NFVonKoch.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Dec12.VonKoch.NFLcm
import Vendor.Whole.Dec12.VonKoch.NFConv
import Vendor.Whole.Dec12.VonKoch.NFZeta
import Vendor.Whole.Dec12.VonKoch.NFDoor

/-!
# Von Koch over a number field

For a number field `K`, the `lcm` of all nonzero ideals of norm `≤ x` has `log N(lcm_x) = ψ_K(x)` (`NFLcm`). Von Koch's
bound in either form, `|log N(lcm_x) − x| ≤ C √x log² x` (`LcmBoundK`) or `|ψ_K(x) − x| ≤ C √x log² x` (`PsiBoundK`),
keeps every entire continuation `g` of `(s − 1) ζ_K` zero-free on `Re s > ½` (`ne_zero_of_lcmBoundK`). The chain:
* unique factorization of ideals as a convolution (`NFConv`) gives `g' = g · (1/(s − 1) − L(Λ_K))` on `Re s > 1` (`NFZeta`);
* the bound makes `Σ_{n ≤ x} (Λ_K(n) − 1) = O(x^{½+ε})` for every `ε > 0` (`psum_isBigO`);
* the analytic door `RH.NFDoor.ne_zero_of_psum_bound`, built from the record's Mellin toolkit.

OpenAI's `CriticalLine` gives the continuation for every `K` (`zeroFree_of_lcmBoundK`): its first three clauses are all the
door uses. The converse, that their ERH gives the `lcm` bound (the arithmetic content of their theorem: the ideals of norm
`≤ x` have `lcm` of log-norm `x + O(√x log² x)`), needs the explicit formula for `ζ_K` and is not built.
-/

set_option autoImplicit false

namespace RH.NFVonKoch

open NumberField RH.NFIdeals Filter Asymptotics RH.Collab.Mellin

variable (K : Type) [Field K] [NumberField K]

/-- Von Koch's bound for `K`: `|ψ_K(x) − x| ≤ C √x log² x` for all large `x`. -/
def PsiBoundK : Prop :=
  ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → |psiK K x - x| ≤ C * Real.sqrt x * Real.log x ^ 2

/-- Von Koch's bound in the `lcm` form: `|log N(lcm of the ideals of norm ≤ x) − x| ≤ C √x log² x`. -/
def LcmBoundK : Prop :=
  ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    |Real.log (Ideal.absNorm (lcmIdeal K x)) - x| ≤ C * Real.sqrt x * Real.log x ^ 2

/-- The two forms are the same (`log N(lcm_x) = ψ_K(x)` for `x ≥ 1`). -/
theorem lcmBoundK_iff_psiBoundK : LcmBoundK K ↔ PsiBoundK K := by
  constructor
  · rintro ⟨C, X₀, h⟩
    refine ⟨C, max X₀ 1, fun x hx => ?_⟩
    rw [← log_absNorm_lcmIdeal K x (le_trans (le_max_right _ _) hx)]
    exact h x (le_trans (le_max_left _ _) hx)
  · rintro ⟨C, X₀, h⟩
    refine ⟨C, max X₀ 1, fun x hx => ?_⟩
    rw [log_absNorm_lcmIdeal K x (le_trans (le_max_right _ _) hx)]
    exact h x (le_trans (le_max_left _ _) hx)

/-- The prime sum's error is `ψ_K(x) − ⌊x⌋`. -/
theorem psum_eq (x : ℝ) :
    psum ((fun n => (vonMangoldtK K n : ℂ)) - 1) x = ((psiK K x - ⌊x⌋₊ : ℝ) : ℂ) := by
  unfold psum psiK
  push_cast
  simp only [Pi.sub_apply, Pi.one_apply]
  rw [Finset.sum_sub_distrib]
  simp

/-- Von Koch's bound makes the prime sum's error `O(x^{½+ε})` for every `ε > 0`. -/
theorem psum_isBigO (h : PsiBoundK K) {ε : ℝ} (hε : 0 < ε) :
    psum ((fun n => (vonMangoldtK K n : ℂ)) - 1) =O[atTop] fun x => x ^ (1 / 2 + ε) := by
  obtain ⟨C, X₀, hC⟩ := h
  have hlog := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).bound zero_lt_one).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hlog
  refine IsBigO.of_bound (|C| + 1) ?_
  filter_upwards [eventually_ge_atTop (max (max X₀ X₂) 1)] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hb := hC x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  obtain ⟨hl, -⟩ := hX₂ x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le ε)] at hl
  have h2 : Real.log x ^ (2 : ℝ) = Real.log x ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2] at hl
  have hl' : Real.log x ^ 2 ≤ x ^ ε := le_trans (Real.le_norm_self _) hl
  rw [psum_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
  have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hfl2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hkey : C * Real.sqrt x * Real.log x ^ 2 ≤ |C| * x ^ (1 / 2 + ε) := by
    rw [Real.rpow_add hxpos, ← Real.sqrt_eq_rpow]
    calc C * Real.sqrt x * Real.log x ^ 2 ≤ |C| * (Real.sqrt x * Real.log x ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (Real.sqrt x * x ^ ε) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          exact mul_le_mul_of_nonneg_left hl' hsq
  have hone : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
  have habs := abs_le.mp hb
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg C]

/-- **Von Koch's door for a number field.** The bound `|ψ_K(x) − x| ≤ C √x log² x` keeps every entire continuation `g`
of `(s − 1) ζ_K` with `g(1) ≠ 0` free of zeros on `Re s > ½`. -/
theorem ne_zero_of_psiBoundK (h : PsiBoundK K) (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hg1 : g 1 ≠ 0)
    (hgz : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) (s : ℂ) (hs : 1 / 2 < s.re) : g s ≠ 0 := by
  have hconv := idealCount_mul_log K
  have hΛ0 := vonMangoldtK_nonneg K
  set ε := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  exact RH.NFDoor.ne_zero_of_psum_bound (fun n => (vonMangoldtK K n : ℂ)) g hg hg1
    (fun w hw => RH.NFZeta.LSeriesSummable_of_convolution K (vonMangoldtK K) hΛ0 hconv hw)
    (fun w hw => RH.NFZeta.deriv_eq_of_convolution K (vonMangoldtK K) hΛ0 hconv g hgz w hw)
    hε.le (psum_isBigO K h hε) s (by rw [hεdef]; linarith)

/-- **Von Koch's door in the `lcm` form.** -/
theorem ne_zero_of_lcmBoundK (h : LcmBoundK K) (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hg1 : g 1 ≠ 0)
    (hgz : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) (s : ℂ) (hs : 1 / 2 < s.re) : g s ≠ 0 :=
  ne_zero_of_psiBoundK K ((lcmBoundK_iff_psiBoundK K).mp h) g hg hg1 hgz s hs

/-- OpenAI's `CriticalLine` (openai/math @ 0a7d702b, `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean:14-21`),
the same text as `RH.OpenAIERH.CriticalLine` in `../openai_erh/ERHDefs.lean`. -/
def OpenAICriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

/-- **With OpenAI's continuation, von Koch's bound gives the zero-free half-plane.** Only the continuation clauses of
their statement are used; the zero-free `Re s > ½` comes from the `lcm` bound. -/
theorem zeroFree_of_lcmBoundK (hCL : OpenAICriticalLine) (h : LcmBoundK K) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → g s ≠ 0 := by
  obtain ⟨g, hg, hg1, hgz, -⟩ := hCL K
  exact ⟨g, hg, hg1, hgz, fun s hs => ne_zero_of_lcmBoundK K h g hg hg1 hgz s hs⟩

end RH.NFVonKoch
