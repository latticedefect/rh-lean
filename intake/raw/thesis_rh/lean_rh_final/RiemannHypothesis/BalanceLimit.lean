import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The balance limit — the λ₁ weld's exact ingredients

On the truncated pole leg `g_L = e^{−w/2}·1_{[−L/2,L/2]}` the window form's
four renormalized balance-sheet lines have classical limits — pole → `2L`,
comb → `2L − 2γ − 2` (Mertens), thermal → `−γ − ln π`, tower → `−2 ln 2` —
summing to the classical constant `Σ_ρ 1/(ρ(1−ρ)) = 2 + γ − ln 4π = 2λ₁`
(receipt 114: seven-point convergence to `0.0461914180`). This module holds
the pieces that are pure real analysis/algebra:

* `tower_kernel_simplify` / `tower_integral` — the tower's exact value
  `−ln 2` (antiderivative `ln(1 + e^{−u})`);
* `pole_renorm` — the pole line's exact finite-`L` form `2L(1 − e^{−L})`;
* `balance_constant` — the four-line sum equals `2 + g − ln(4π)`
  unconditionally (with `g` = Euler–Mascheroni this is the ledger's
  line-by-line identity);
* `gaussian_pair_norm_sq` — the zero side's closed form
  `‖∫ e^{(iτ−1/2)w}‖²·(¼+τ²) = e^{L/2} + e^{−L/2} − 2cos(τL)`.

## Physical reading (the disguise map)

The Ward cancellation's renormalized residue. Receipts 161/162 showed the
payment inequality's leading orders TIE identically (the mirror pays the
primes exactly — pole ≡ 2·comb at leading exponential order), so clause 2's
large-window close IS the positivity of this renormalized constant: **RH is
barely true because `2 + γ ≈ ln 4π`** (they agree to 4.6 parts in 100; the
gap is `2λ₁ > 0`). Euler's γ enters from the prime side (Mertens/PNT),
`ln 4π` from the ∞-place (thermal + tower), the `2` from the pole-vs-ψ(x)∼x
bookkeeping — the two ledgers reconcile to the barely-true margin.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/BalanceLimit.lean`, ported
2026-07-03, statements byte-identical (namespace only). Audit: pure Mathlib
(FTC on Ioi, improper integrals, `integral_exp_mul_complex`); the packing
corpus has no prime/Mellin content to stand on here (shown, Poisson
deep-dive) — the template it supplies is the design (constants as limits,
`FG/Inequalities`' boundary-limit method).
-/

namespace RiemannHypothesis.BalanceLimit

open Real

/-- Kernel simplification: for `u > 0`,
`(e^{−2u} − e^{−u})/(1 − e^{−2u}) = −(e^{−u}/(1 + e^{−u}))`.
(Factor `e^{−2u} − e^{−u} = −e^{−u}(1−e^{−u})` and
`1 − e^{−2u} = (1−e^{−u})(1+e^{−u})`; `1 − e^{−u} ≠ 0` since `u ≠ 0`.) -/
theorem tower_kernel_simplify (u : ℝ) (hu : 0 < u) :
    (Real.exp (-2 * u) - Real.exp (-u)) / (1 - Real.exp (-2 * u)) =
      -(Real.exp (-u) / (1 + Real.exp (-u))) := by
  have h1 : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : (1 : ℝ) - Real.exp (-u) ≠ 0 := sub_ne_zero.mpr (ne_of_gt h2)
  have h5 : (1 : ℝ) + Real.exp (-u) ≠ 0 := by positivity
  have h4 : (1 : ℝ) - Real.exp (-u) ^ 2 ≠ 0 := by nlinarith [Real.exp_pos (-u)]
  rw [h1]
  field_simp
  ring

/-- The tower integral: `∫_{(0,∞)} (e^{−2u} − e^{−u})/(1−e^{−2u}) du = −ln 2`.
(Via `tower_kernel_simplify`, the integrand is `−e^{−u}/(1+e^{−u})`, whose
antiderivative is `ln(1 + e^{−u})`; limits `ln 2` at `0`, `0` at `∞`.
The ledger's "tower → −2 ln 2" line is twice this integral.) -/
theorem tower_integral :
    ∫ u in Set.Ioi (0 : ℝ),
      (Real.exp (-2 * u) - Real.exp (-u)) / (1 - Real.exp (-2 * u)) =
      -Real.log 2 := by
  have heq : Set.EqOn
      (fun u : ℝ => (Real.exp (-2 * u) - Real.exp (-u)) / (1 - Real.exp (-2 * u)))
      (fun u : ℝ => -(Real.exp (-u) / (1 + Real.exp (-u)))) (Set.Ioi (0 : ℝ)) :=
    fun u hu => tower_kernel_simplify u hu
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq]
  set f : ℝ → ℝ := fun u => Real.log (1 + Real.exp (-u)) with hf_def
  set f' : ℝ → ℝ := fun u => -(Real.exp (-u) / (1 + Real.exp (-u))) with hf'_def
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) x := h1.exp
    have h3 : HasDerivAt (fun u : ℝ => 1 + Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
      h2.const_add 1
    have h4 : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
    have h5 := h3.log h4
    simpa [f, f', neg_div, mul_neg, mul_one] using h5
  have hcont : ContinuousWithinAt f (Set.Ici 0) 0 :=
    (hderiv 0).continuousAt.continuousWithinAt
  have hcontf' : Continuous f' := by
    apply Continuous.neg
    apply Continuous.div (Real.continuous_exp.comp continuous_neg)
      (by fun_prop) (fun x => by positivity)
  have hbound : MeasureTheory.IntegrableOn f' (Set.Ioi (0 : ℝ)) := by
    apply MeasureTheory.Integrable.mono' (integrableOn_exp_neg_Ioi 0)
      hcontf'.aestronglyMeasurable
    filter_upwards with u
    have hnn : (0 : ℝ) ≤ Real.exp (-u) / (1 + Real.exp (-u)) :=
      div_nonneg (Real.exp_pos _).le (by positivity)
    rw [hf'_def, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-u)]
  have htend1 : Filter.Tendsto (fun u : ℝ => 1 + Real.exp (-u)) Filter.atTop (nhds 1) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1
  have htendsto : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have := htend1.log (by norm_num : (1 : ℝ) ≠ 0)
    simpa [f, Real.log_one] using this
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun x _ => hderiv x) hbound htendsto
  norm_num [f] at hres
  exact hres

/-- Pole renormalization: `4L·sinh(L/2)/e^{L/2} = 2L(1 − e^{−L})` for all real `L`.
(`sinh x = (e^x − e^{−x})/2`; divide through by `e^{L/2}`.) -/
theorem pole_renorm (L : ℝ) :
    4 * L * Real.sinh (L / 2) / Real.exp (L / 2) =
      2 * L * (1 - Real.exp (-L)) := by
  rw [Real.sinh_eq]
  have he : Real.exp (L / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hL : Real.exp (-L) = Real.exp (-(L / 2)) / Real.exp (L / 2) := by
    rw [← Real.exp_sub]; ring_nf
  rw [hL]
  field_simp
  ring

/-- The balance constant: the four renormalized balance-sheet lines sum to the
classical constant, as an identity in `L` and `g`:
`2L − (2L − 2g − 2) + (−g − ln π) + (−2 ln 2) = 2 + g − ln(4π)`.
(Needs `ln(4π) = 2 ln 2 + ln π`.) With `g` = Euler–Mascheroni this is the
ledger's line-by-line identity behind `B = 2 + γ − ln 4π = 2λ₁`. -/
theorem balance_constant (L g : ℝ) :
    (2 * L) - (2 * L - 2 * g - 2) + (-g - Real.log Real.pi) +
      (-2 * Real.log 2) = 2 + g - Real.log (4 * Real.pi) := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlog4pi : Real.log (4 * Real.pi) = Real.log 4 + Real.log Real.pi :=
    Real.log_mul h4 hpi
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hlog4pi, hlog4]
  ring

/-- The zero-side closed form (receipt 114): for real `τ, L`,
`‖∫_{−L/2}^{L/2} e^{(iτ−1/2)w} dw‖² · (1/4 + τ²) =
  e^{L/2} + e^{−L/2} − 2cos(τL)`.
(The integral is `(e^{cL/2} − e^{−cL/2})/c` with `c = iτ − 1/2 ≠ 0`;
`‖c‖² = 1/4 + τ²`; expand the numerator's norm.) -/
theorem gaussian_pair_norm_sq (τ L : ℝ) :
    ‖(∫ w in (-(L / 2))..(L / 2),
        Complex.exp ((Complex.I * τ - 1 / 2) * w))‖ ^ 2 * (1 / 4 + τ ^ 2) =
      Real.exp (L / 2) + Real.exp (-(L / 2)) - 2 * Real.cos (τ * L) := by
  set c : ℂ := Complex.I * (τ : ℂ) - 1 / 2 with hc_def
  have hc_re : c.re = -(1 / 2) := by simp [hc_def]
  have hc_im : c.im = τ := by simp [hc_def]
  have hc_ne : c ≠ 0 := by
    intro h
    rw [h] at hc_re
    norm_num at hc_re
  rw [integral_exp_mul_complex hc_ne]
  have hpos : (1 / 4 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have hcnormsq : ‖c‖ ^ 2 = 1 / 4 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hc_re, hc_im]; ring
  rw [norm_div, div_pow, hcnormsq, div_mul_cancel₀ _ hpos]
  set z : ℂ := c * ((L / 2 : ℝ) : ℂ) with hz_def
  have hcast : ((-(L / 2) : ℝ) : ℂ) = -((L / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, mul_neg, ← hz_def]
  have hzre : z.re = -(L / 4) := by
    rw [hz_def, Complex.mul_re, hc_re, hc_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hzim : z.im = τ * (L / 2) := by
    rw [hz_def, Complex.mul_im, hc_re, hc_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
    Complex.neg_re, Complex.neg_im, hzre, hzim, Real.cos_neg, Real.sin_neg, neg_neg]
  have h1 : Real.sin (τ * (L / 2)) ^ 2 + Real.cos (τ * (L / 2)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h2 : Real.cos (τ * L) =
      Real.cos (τ * (L / 2)) ^ 2 - Real.sin (τ * (L / 2)) ^ 2 := by
    have hh := Real.cos_two_mul' (τ * (L / 2))
    rwa [show 2 * (τ * (L / 2)) = τ * L by ring] at hh
  have h3 : Real.exp (-(L / 4)) ^ 2 = Real.exp (-(L / 2)) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h4 : Real.exp (L / 4) ^ 2 = Real.exp (L / 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h5 : Real.exp (-(L / 4)) * Real.exp (L / 4) = 1 := by
    rw [← Real.exp_add, show -(L / 4) + L / 4 = 0 by ring, Real.exp_zero]
  linear_combination
    (Real.exp (-(L / 4)) ^ 2 + Real.exp (L / 4) ^ 2) * h1 +
      2 * Real.exp (-(L / 4)) * Real.exp (L / 4) * h2 + h3 + h4 -
      2 * Real.cos (τ * L) * h5

/-- **The residue is positive with the actual Euler–Mascheroni constant.**
`2λ₁ = 2 + γ − ln(4π) > 0` (receipt 114: `0.0461914180`). This is the
statement `balance_constant` above becomes when `g := Real.eulerMascheroniConstant`,
proved unconditionally rather than left as a free-variable identity.

Proof shape (two independent numeric legs, met at the end by `linarith`):
* **γ lower bound.** Mathlib's own bound `one_half_lt_eulerMascheroniConstant`
  (`γ > 1/2`) is NOT tight enough — `1/2 = 0.5 < ln(4π) − 2 ≈ 0.531024`, so
  the residue would not close. Instead we use that `eulerMascheroniSeq n :=
  harmonic n − ln(n+1)` increases to `γ` (`eulerMascheroniSeq_lt_eulerMascheroniConstant`,
  `Mathlib/NumberTheory/Harmonic/EulerMascheroni.lean`), evaluated at `n = 31`
  so that `n+1 = 32 = 2⁵` and `ln 32 = 5 ln 2` is exact via `Real.log_pow`;
  `harmonic 31` is the exact rational `290774257297357/72201776446800`
  (`norm_num` unfolds the 31-term sum); `ln 2 < 0.6931471808` is Mathlib's
  `log_two_lt_d9`. This gives `γ > 0.561509291`.
* **ln(4π) upper bound.** `ln(4π) = 2 ln 2 + ln π`. For `ln π` we use the
  classical tangent-line inequality `ln x ≤ x/e` (from `log_le_sub_one_of_pos`
  applied at `x/e`, using `ln e = 1`), then bound `π/e < 1.1558` from
  `Real.pi_lt_d6` (`π < 3.141593`) and `Real.exp_one_gt_d9`
  (`e > 2.7182818283`). This gives `ln(4π) < 2.5420943616`.

The two legs meet with margin `0.561509291 − (2.5420943616 − 2) ≈ 0.0194 > 0`
(exact rational arithmetic throughout — no floating point). -/
theorem balance_residue_pos :
    0 < 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  -- Lower bound on γ via the increasing sequence eulerMascheroniSeq at n = 31.
  have hseq : Real.eulerMascheroniSeq 31 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have hseq_eq : Real.eulerMascheroniSeq 31 = (harmonic 31 : ℝ) - Real.log 32 := by
    unfold Real.eulerMascheroniSeq
    norm_num
  have hharm : (harmonic 31 : ℝ) = 290774257297357 / 72201776446800 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog2U : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hgamma_lb : (0.561509291 : ℝ) < Real.eulerMascheroniConstant := by
    have h1 : Real.eulerMascheroniSeq 31 = (harmonic 31 : ℝ) - 5 * Real.log 2 := by
      rw [hseq_eq, hlog32]
    rw [h1, hharm] at hseq
    nlinarith [hseq, hlog2U]
  -- Upper bound on log(4π) via the tangent-line inequality log x ≤ x/e.
  have hlogpi_le : Real.log Real.pi ≤ Real.pi / Real.exp 1 := by
    have hx : (0:ℝ) < Real.pi / Real.exp 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div Real.pi_ne_zero (Real.exp_ne_zero 1), Real.log_exp] at h1
    linarith
  have hpiU : Real.pi < 3.141593 := Real.pi_lt_d6
  have heL : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hratio : Real.pi / Real.exp 1 < 1.1558 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [hpiU, heL, Real.pi_pos]
  have hlogpiU : Real.log Real.pi < 1.1558 := lt_of_le_of_lt hlogpi_le hratio
  have hlog4pi : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero,
        show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog4piU : Real.log (4 * Real.pi) < 2.5420943616 := by
    rw [hlog4pi]; nlinarith [hlog2U, hlogpiU]
  linarith [hgamma_lb, hlog4piU]

/-- **The connector: a positive limit is an eventual floor.** This is the
EXACT missing wire between `balance_residue_pos` and the socket
`Collapse.mirror_margin_eventually_nonneg` (`RiemannHypothesis/Collapse.lean`)
/ `Close.lean`'s payment-mirror sockets. `Collapse.lean`'s own diagonal split
(`weilForm_eq_pole_add_surplus_sub_deficit`) plus its docstring on
`mirror_margin_eventually_nonneg` ("the B-side capstone, with the balance
constant `2 + γ − ln 4π > 0` as the defined limit the margin approaches")
names the missing analytic fact precisely: a `Filter.Tendsto` statement for
the mirror-mode's diagonal-form value
`L ↦ 2·poleMoment(mirrorMode(e^L))² + (1/π)∫ ĝ(τ)²·m_x(τ) dτ` to
`2 + γ − ln(4π)` as `L → atTop` — the "FG three-move" (ratio + Wronskian
monotonicity + boundary limit) that this file's `tower_integral`/`pole_renorm`
are the algebraic pieces of but which has not been assembled into one
convergence statement on the concrete window family. GIVEN such a `Tendsto`
(any `f`, not just the mirror margin — this lemma is the generic wiring
step, stated abstractly so it applies wherever a payment margin's *limit* is
`2λ₁`), this closes the eventual-nonnegativity shape unconditionally: a
function tending to a positive limit is eventually positive
(`Filter.Tendsto.eventually_const_lt`, kernel Mathlib), hence eventually
`≥ 0`. Composing an instance of this with `stability_of_deficit_paid`
still needs the hypothesis for EVERY window `g` (not just the mirror mode)
at every level past `L₀` — that ∀-window promotion is the part the record's
own falsification catch (Close.lean, `payment_mirror`'s note) found FALSE in
general, so this lemma closes the mirror-mode socket's shape, not Stability
itself. -/
theorem eventually_nonneg_of_tendsto_balance_residue
    {f : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop
      (nhds (2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)))) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → 0 ≤ f L := by
  have hev : ∀ᶠ L in Filter.atTop, (0 : ℝ) < f L :=
    hf.eventually_const_lt balance_residue_pos
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨L₀, fun L hL => (hL₀ L hL).le⟩

end RiemannHypothesis.BalanceLimit
