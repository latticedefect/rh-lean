-- MOVED from intake/raw/plans_2026-12-12/von_koch/NFZeta.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# The log-derivative of `(s − 1) ζ_K` from a convolution identity

For a number field `K`, Mathlib's `NumberField.dedekindZeta K = L(a)` with `a(n) = #{I : N(I) = n}`. Given any nonnegative
`Λ : ℕ → ℝ` with `a(n) log n = Σ_{d ∣ n} Λ(d) a(n/d)` (unique factorization, proved in `NFIdeals`), on `Re s > 1`:
* `L(a)` and `L(Λ)` converge absolutely (`LSeriesSummable_idealCount`, `LSeriesSummable_of_convolution`);
* every `g` with `g = (s − 1) ζ_K` there satisfies `g' = g · (1/(s − 1) − L(Λ, s))` (`deriv_eq_of_convolution`):
  `−ζ_K'/ζ_K = L(Λ)`.
-/

set_option autoImplicit false

namespace RH.NFZeta

open NumberField Filter Topology LSeries

open scoped LSeries.notation

variable (K : Type) [Field K] [NumberField K]

/-- `(Σ_{1 ≤ k ≤ n} a(k)) / n` tends to the residue of `ζ_K` at `1`: the ideal count that bounds the partial sums of
`a` by `O(n)`, which gives `ζ_K` absolute convergence on `Re s > 1`. -/
theorem tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- `ζ_K` converges absolutely on `Re s > 1`. -/
theorem LSeriesSummable_idealCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)) (r := 1)
    (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (by simpa using tendsto_sum_idealCount_div K))
    (fun _ => Nat.cast_nonneg _) zero_le_one hs
  simpa using h

/-- The abscissa of absolute convergence of `a` is at most `1`: the hypothesis of Mathlib's derivative and convolution
formulas for `ζ_K` on `Re s > 1`. -/
theorem abscissaOfAbsConv_idealCount_le :
    abscissaOfAbsConv (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) ≤ 1 := by
  have h := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (x := 1)
    (fun y hy => LSeriesSummable_idealCount K (by simpa using hy))
  simpa using h

/-- On `Re s > 1` the abscissa of absolute convergence of `a` lies left of `s`. -/
theorem abscissaOfAbsConv_idealCount_lt {s : ℂ} (hs : 1 < s.re) :
    abscissaOfAbsConv (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) < s.re :=
  (abscissaOfAbsConv_idealCount_le K).trans_lt (by exact_mod_cast hs)

/-- `a(1) = 1`: only the unit ideal has norm `1`; it isolates the `d = n` term `Λ(n)` of the convolution. -/
theorem idealCount_one : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} = 1 := by
  simp [Ideal.absNorm_eq_one_iff]

/-- With the convolution identity and `Λ ≥ 0`, `Λ(n) ≤ a(n) log n` for `n ≠ 0`: the bound dominating `L(Λ)` by
`L(a log)`. -/
theorem le_log_mul_idealCount (Λ : ℕ → ℝ) (hΛ0 : ∀ n, 0 ≤ Λ n)
    (hconv : ∀ n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n =
      ∑ d ∈ n.divisors, Λ d * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n / d})
    {n : ℕ} (hn : n ≠ 0) :
    Λ n ≤ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n := by
  rw [hconv n]
  have h := Finset.single_le_sum
    (f := fun d => Λ d * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n / d})
    (fun d _ => mul_nonneg (hΛ0 d) (Nat.cast_nonneg _)) (Nat.mem_divisors_self n hn)
  simpa [Nat.div_self (Nat.pos_of_ne_zero hn), idealCount_one] using h

/-- With the convolution identity, `L(Λ)` converges absolutely on `Re s > 1` (`0 ≤ Λ(n) ≤ a(n) log n`). -/
theorem LSeriesSummable_of_convolution (Λ : ℕ → ℝ) (hΛ0 : ∀ n, 0 ≤ Λ n)
    (hconv : ∀ n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n =
      ∑ d ∈ n.divisors, Λ d * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n / d})
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Λ n : ℂ)) s := by
  have hL := LSeriesSummable_logMul_of_lt_re (abscissaOfAbsConv_idealCount_lt K hs)
  refine Summable.of_norm_bounded hL.norm fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine norm_term_le s ?_
  have h1 := le_log_mul_idealCount K Λ hΛ0 hconv hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [logMul, ← Complex.natCast_log, Complex.norm_real, norm_mul, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg (hΛ0 n), Real.norm_of_nonneg hlog]
  linarith

/-- The convolution identity read in `ℂ`: `log · a = Λ ⍟ a` as sequences, so `L(a log) = L(Λ) L(a)` on `Re s > 1`, the
step from `ζ_K'` to `L(Λ) ζ_K`. -/
theorem logMul_eq_convolution (Λ : ℕ → ℝ)
    (hconv : ∀ n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n =
      ∑ d ∈ n.divisors, Λ d * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n / d}) :
    logMul (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) =
      (fun n => (Λ n : ℂ)) ⍟ (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) := by
  funext n
  rw [convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal
    (fun i j => (Λ i : ℂ) * (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = j} : ℂ)), logMul]
  have h := congrArg (fun x : ℝ => (x : ℂ)) (hconv n)
  push_cast at h
  rw [mul_comm]
  exact h

/-- **The log-derivative**: with the convolution identity, every `g` with `g = (s − 1) ζ_K` on `Re s > 1` satisfies
`g' = g · (1/(s − 1) − L(Λ, s))` there. -/
theorem deriv_eq_of_convolution (Λ : ℕ → ℝ) (hΛ0 : ∀ n, 0 ≤ Λ n)
    (hconv : ∀ n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * Real.log n =
      ∑ d ∈ n.divisors, Λ d * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n / d})
    (g : ℂ → ℂ) (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s)
    (s : ℂ) (hs : 1 < s.re) :
    deriv g s = g s * (1 / (s - 1) - LSeries (fun n => (Λ n : ℂ)) s) := by
  set a : ℕ → ℂ := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) with ha
  have hζ : dedekindZeta K = LSeries a := rfl
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : g =ᶠ[𝓝 s] fun z => (z - 1) * LSeries a z := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [hg z hz, hζ]
  have hd : HasDerivAt (fun z => (z - 1) * LSeries a z)
      (1 * LSeries a s + (s - 1) * (-LSeries (logMul a) s)) s :=
    ((hasDerivAt_id s).sub_const 1).mul (LSeries_hasDerivAt (abscissaOfAbsConv_idealCount_lt K hs))
  rw [hev.deriv_eq, hd.deriv, hg s hs, hζ, logMul_eq_convolution K Λ hconv,
    LSeries_convolution' (LSeriesSummable_of_convolution K Λ hΛ0 hconv hs)
      (LSeriesSummable_idealCount K hs)]
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  field_simp
  ring

end RH.NFZeta
