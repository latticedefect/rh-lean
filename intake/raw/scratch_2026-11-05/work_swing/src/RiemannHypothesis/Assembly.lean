import RiemannHypothesis.ExplicitFormula
import RiemannHypothesis.ZeroSideSwap
import RiemannHypothesis.RightLineComb
import RiemannHypothesis.PoleTerms
import RiemannHypothesis.ArchWeldForm
import RiemannHypothesis.LineShift
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The assembly skeleton for `explicit_formula_windows_weighted` (statements-first)

The retirement target (frozen, byte-identical to `ExplicitFormula.lean:28`):

    weilForm x g = ∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re

is here REDUCED to a small set of named-sorry legs by the contour/Mellin
derivation.  The driving object is the vertical line integral of the window's
autocorrelation transform against `ξ′/ξ`, evaluated two ways.

## The effective window

`weilForm` is the Weil functional of the AUTOCORRELATION `A_g = autocorr g`
(pole `2 M₀²`, arch `(1/π)∫ ĝ² k`, comb `2·Σ Λ n^{-1/2} A_g`), all quadratic in
`g`.  Its Fourier transform on the line is `zeroTransform g` — definitionally
`mellinWindow (autocorr g)` (`mellinWindow_autocorr_eq`).  So the driver uses
`zeroTransform g` as its multiplier, and every corpus leg proved for a window
`mellinWindow g` is applied to the window `autocorr g` (a window at level `x²`,
`autocorr_isWindow`).

## The chain

* `driver g σ`     — `∫τ zeroTransform g (σ+iτ) · logDeriv ξ (σ+iτ)`.
* **(A)** `driver_eq_rightLine` — on `Re = 1+ε`, split `logDeriv ξ = 1/s + 1/(s−1)
  + logDeriv Γℝ + logDeriv ζ` (`PoleTerms.logDeriv_xi_split`, with `logDeriv ζ =
  −Σ Λ n^{-s}`) and evaluate: poles → `2π M₀²`
  (`PoleTerms.pole_lineIntegrals_sum`), comb → `−2π·primeComb`
  (`RightLineComb.rightLine_eq_comb`), Γ → `archLine`.
* **(B)** `driver_split_zeroLine` — substitute S4′
  (`Hadamard.logDeriv_xi_eq_add_tsum`) and swap `∫τ ↔ Σρ`
  (`ZeroSideSwap.mellinWindow_zero_tsum_swap`): driver `= B·I₀ + Σ_ρ m_ρ·(per-zero
  integral)`.
* **(C)** `zeroLine_collapse` — the genuinely NEW step: each per-zero integral is a
  half-line Mellin root at `ρ` (`PoleTerms.pole_lineIntegral_pos` +
  `inner_tau_integral`, shifted via `LineShift`), and the `ρ ↔ 1−ρ` reflection
  (`zeroTransform_reflect`) pairs two half-lines into the full `zeroTransform g ρ`;
  the `B`-term and the `1/ρ` moments cancel the trivial contributions.  Net:
  `B·I₀ + Σ_ρ m_ρ·(per-zero) = π·Σ_ρ m_ρ·zeroTransform g ρ`.
* **arch** `archLine_eq_archBlock` — `archLine` on `Re = 1+ε` shifts to the
  critical line (`LineShift.lineShift_of_differentiable`), folds `ℝ → Ioi 0` with a
  real part, and welds `archKernel = 2 Re logDeriv Γℝ`
  (`ArchWeldForm.archIntegral_eq_normSq_logDeriv`), giving `(∫_{Ioi0} ĝ² k : ℂ)`.
* **(D)** `weilForm_eq_zeroSum_complex` + `explicit_formula_windows_weighted` —
  PROVED here: the π-arithmetic (`(1/π)·(A) = weilForm`, `(1/π)·driver = Σ`) and the
  real-part extraction close the frozen target from the legs.

Everything downstream of the five named sorries is `sorry`-free.

STATUS (2026-07-06, session truth-up — the design prose above is kept as
the record): ALL SIX LEGS ARE CLOSED; this module is sorry-free, and
`explicit_formula_windows_weighted` prints clean trio (kernel-verified).
Consumers may use the formula unconditionally.

## THE REBUILD RULE (verbatim)

SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and
Mathlib under it) almost always already contains or has REDUCED what you are
about to build.  Before any build: (1) search the corpus under MATHEMATICAL
names; (2) name the corpus file whose reduction the work stands on; (3) if no
file can be named, stop and search.  The legs above each name the corpus file
whose reduction they stand on.
-/

open Complex MeasureTheory
open RiemannHypothesis RiemannHypothesis.Xi
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.GuinandWeil
open scoped ArithmeticFunction

namespace RiemannHypothesis.Assembly

/-! ## The driving objects -/

/-- The driving vertical-line integral: the window's autocorrelation transform on
`Re = σ` against `ξ′/ξ`.  `zeroTransform g` is `mellinWindow (autocorr g)`. -/
noncomputable def driver (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * logDeriv xi ((σ:ℂ)+(τ:ℂ)*Complex.I)

/-- The Γ-leg of the right-line evaluation: the autocorrelation transform against
the archimedean place's log-derivative on `Re = 1+ε`. -/
noncomputable def archLine (g : ℝ → ℝ) (ε : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((1+ε:ℂ)+(τ:ℂ)*Complex.I)
    * logDeriv Gammaℝ ((1+ε:ℂ)+(τ:ℂ)*Complex.I)

/-- The per-zero contour integral (the object leg C evaluates). -/
noncomputable def perZeroIntegral (g : ℝ → ℝ) (σ : ℝ) (ρ : ℂ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
    * (1 / (((σ:ℂ)+(τ:ℂ)*Complex.I) - ρ) + 1 / ρ)

/-- The line mass `I₀ = ∫τ M_A(σ+iτ)` — the multiplier of the S4′ constant `B`. -/
noncomputable def lineMass (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)

/-- **Definitional bridge**: the driving multiplier IS the zero transform — the
transform of the autocorrelation `A_g` equals `zeroTransform g`. -/
lemma mellinWindow_autocorr_eq (g : ℝ → ℝ) (ρ : ℂ) :
    mellinWindow (autocorr g) ρ = zeroTransform g ρ := rfl

/-! ## Prerequisite: the effective window -/

/-- **The autocorrelation of a window is a window at level `x²`** (even, smooth,
supported in `|t| ≤ log x = log(x²)/2`).  Feeds every leg that applies a corpus
lemma proved for `mellinWindow (·)` to the window `autocorr g`.

REMAINING: smoothness of `autocorr g` (convolution of a smooth compact-support
window with itself) and the support bound (`autocorr_eq_zero_of_window`, already
proved in `WeilForm.lean`, gives the support half). -/
lemma autocorr_isWindow (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    IsWindow (x ^ 2) (autocorr g) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [sq, Real.log_mul hx0.ne' hx0.ne']; ring
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc
      (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
    intro w hw
    have habs : Real.log x / 2 < |w| := by
      rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · simp only [Set.mem_Icc, not_and_or, not_le] at hw
          rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
    exact hg.support w habs
  have hloc : MeasureTheory.LocallyIntegrable g := hg.smooth.continuous.locallyIntegrable
  have hgS : ContDiff ℝ (⊤ : ℕ∞) g := hg.smooth
  have hconvDiff : ContDiff ℝ (⊤ : ℕ∞)
      (MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) :=
    HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hgc hloc hgS
  have heq : MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume
      = autocorr g := by
    funext t
    have step1 : (∫ w : ℝ, g w * g (t - w)) = ∫ w : ℝ, g w * g (w - t) := by
      congr 1
      funext w
      have hev : g (t - w) = g (w - t) := by
        rw [show t - w = -(w - t) by ring, hg.even (w - t)]
      rw [hev]
    have step2 : (∫ w : ℝ, g w * g (w - t)) = ∫ w : ℝ, g w * g (w + t) := by
      calc (∫ w : ℝ, g w * g (w - t))
          = ∫ w : ℝ, g (w + t) * g (w + t - t) :=
            (MeasureTheory.integral_add_right_eq_self (fun w => g w * g (w - t)) t).symm
        _ = ∫ w : ℝ, g w * g (w + t) := by
            congr 1; funext w; rw [add_sub_cancel_right, mul_comm]
    show MeasureTheory.convolution g g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t
        = autocorr g t
    rw [MeasureTheory.convolution_mul, step1, step2]
    rfl
  rw [heq] at hconvDiff
  refine ⟨hconvDiff, autocorr_neg g, ?_⟩
  intro w hw
  rw [hlog2] at hw
  have hw' : Real.log x < |w| := by linarith
  exact autocorr_eq_zero_of_window x hx g hg w hw'

/-! ## Private bricks (additive helpers, 2026-07-05)

The six leg statements are untouched; these are the glue lemmas their fills
stand on.  Corpus reductions each stands on:
`GuinandWeil.logDeriv_Gammaℝ_growth` (brick B) widened to an arbitrary strip
via `ArchKernel.digamma_eq_neg_gamma_add_tail_series`; `ArchWeld.logDeriv_Gammaℝ`
conjugation-reflected through Mathlib's `Complex.Gamma_conj`/`Complex.cpow_conj`
+ `HasDerivAt.conj_conj`; `GuinandWeil.mellinWindow_decay`/`_vert_continuous` +
`ExplicitFormulaWindows.zeroTransform_sq` for the quartic line decay;
`PoleTerms.logDeriv_xi_split` + Mathlib's
`ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div` for the
four-way line split; `RightLineComb.comb_summable` +
`WeilForm.autocorr_eq_zero_of_window` for the comb pieces. -/

section PrivateBricks

open scoped ArithmeticFunction

/-- Digamma's linear growth on the strip `1/4 ≤ Re z ≤ A` — brick B's helper
(`GuinandWeil.digamma_strip_growth`) re-run with the strip's right edge a
parameter; stands on `ArchKernel.digamma_eq_neg_gamma_add_tail_series`. -/
private lemma digamma_growth_strip (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ A →
      ‖Complex.digamma z‖ ≤ C * (1 + |z.im|) := by
  classical
  have hS_summable : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (4 : ℝ)
  set S : ℝ := ∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  set C : ℝ := |Real.eulerMascheroniConstant| + (A + 1) * S + S + 1 with hCdef
  have hApos : (0 : ℝ) < A := by linarith
  refine ⟨C, by rw [hCdef]; positivity, ?_⟩
  intro z hz1 hz2
  have hzre_pos : 0 < z.re := by linarith
  have hterm_eq : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹
      = (z - 1) / (((n : ℂ) + 1) * (z + (n : ℂ))) := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by
      have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact norm_pos_iff.mp (by rw [hnorm]; positivity)
    have hzn : (z + (n : ℂ)) ≠ 0 := by
      intro h
      have hre : (z + (n : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    field_simp
    ring
  have hlow : ∀ n : ℕ, ((n : ℝ) + 1 / 4) ≤ ‖z + (n : ℂ)‖ := by
    intro n
    have h := Complex.re_le_norm (z + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hhigh : ‖z - 1‖ ≤ (A + 1) + |z.im| := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
      conv_lhs => rw [← Complex.re_add_im z]
      calc ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖
          ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |z.re| ≤ A := by rw [abs_le]; constructor <;> linarith
    have h3 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ = ‖z + (-1 : ℂ)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by norm_num
    linarith
  have hterm_bound : ∀ n : ℕ,
      ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖
        ≤ ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [hterm_eq n, norm_div, norm_mul]
    have hn1eq : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hzn_pos : (0 : ℝ) < ‖z + (n : ℂ)‖ := lt_of_lt_of_le (by positivity) (hlow n)
    have hAim : (0 : ℝ) < (A + 1) + |z.im| := by
      have := abs_nonneg z.im; linarith
    rw [hn1eq, show ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2)
        = (((A + 1) + |z.im|) * 4) / ((n : ℝ) + 1) ^ 2 from by ring,
      div_le_div_iff₀ (mul_pos (by positivity) hzn_pos) (by positivity)]
    have h3 : ((n : ℝ) + 1) / 4 ≤ (n : ℝ) + 1 / 4 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 4) ≤ ((n : ℝ) + 1) * ‖z + (n : ℂ)‖ :=
      le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left (hlow n) (by positivity))
    have h5 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by nlinarith [h4]
    have h6 : ‖z - 1‖ * ((n : ℝ) + 1) ^ 2 ≤ ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hhigh (by positivity)
    have h7 : ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2
        ≤ ((A + 1) + |z.im|) * (4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)) :=
      mul_le_mul_of_nonneg_left h5 hAim.le
    calc ‖z - 1‖ * ((n : ℝ) + 1) ^ 2
        ≤ ((A + 1) + |z.im|) * ((n : ℝ) + 1) ^ 2 := h6
      _ ≤ ((A + 1) + |z.im|) * (4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)) := h7
      _ = ((A + 1) + |z.im|) * 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by ring
  have hsummable_terms : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm_bound
      (hS_summable.mul_left ((A + 1) + |z.im|))
  have hsum_le : (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
      ≤ ((A + 1) + |z.im|) * S := by
    calc (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
        ≤ ∑' n : ℕ, ((A + 1) + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) :=
          hsummable_terms.tsum_le_tsum hterm_bound (hS_summable.mul_left _)
      _ = ((A + 1) + |z.im|) * S := tsum_mul_left
  have hdig_eq := ArchKernel.digamma_eq_neg_gamma_add_tail_series hzre_pos
  rw [hdig_eq]
  have h1 : ‖(-(Real.eulerMascheroniConstant : ℂ))‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ ≤ ((A + 1) + |z.im|) * S :=
    le_trans (norm_tsum_le_tsum_norm hsummable_terms) hsum_le
  have hmul : S * |z.im| ≤ C * |z.im| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg z.im)
    rw [hCdef]
    nlinarith [abs_nonneg Real.eulerMascheroniConstant, hS0, hApos]
  have hfirst : |Real.eulerMascheroniConstant| + (A + 1) * S ≤ C := by
    rw [hCdef]; linarith
  calc ‖(-(Real.eulerMascheroniConstant : ℂ))
        + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖
      ≤ ‖(-(Real.eulerMascheroniConstant : ℂ))‖
        + ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ := norm_add_le _ _
    _ ≤ |Real.eulerMascheroniConstant| + ((A + 1) + |z.im|) * S := by rw [h1]; linarith [h2]
    _ = (|Real.eulerMascheroniConstant| + (A + 1) * S) + S * |z.im| := by ring
    _ ≤ C + C * |z.im| := add_le_add hfirst hmul
    _ = C * (1 + |z.im|) := by ring

/-- Brick B widened: linear growth of `logDeriv Γℝ` on the strip `1/2 ≤ Re ≤ b`
for an arbitrary right edge (`ArchWeld.logDeriv_Gammaℝ` + the widened digamma
strip growth at `z = s/2`). -/
private lemma logDeriv_Gammaℝ_growth_wide (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ b →
      ‖logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := digamma_growth_strip (b / 2 + 1) (by linarith)
  have hlogpi_nonneg : 0 ≤ Real.log Real.pi :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine ⟨Real.log Real.pi / 2 + C₀ / 2, by positivity, ?_⟩
  intro σ τ hσ1 hσ2
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = τ := by rw [hsdef]; simp
  have hsre_pos : 0 < s.re := by rw [hsre]; linarith
  have heq := RiemannHypothesis.ArchWeld.logDeriv_Gammaℝ hsre_pos
  have hzre1 : (1 : ℝ) / 4 ≤ (s / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzre2 : (s / 2).re ≤ b / 2 + 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzim : (s / 2).im = τ / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, hsim]
  have hdig := hC₀ (s / 2) hzre1 hzre2
  rw [hzim] at hdig
  have h1 : ‖(-(Real.log Real.pi : ℂ)) / 2‖ = Real.log Real.pi / 2 := by
    rw [show (-(Real.log Real.pi : ℂ)) / 2 = (((-(Real.log Real.pi) / 2 : ℝ)) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    ring
  have h2 : ‖Complex.digamma (s / 2) / 2‖ ≤ (C₀ * (1 + |τ / 2|)) / 2 := by
    rw [norm_div]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hn2]
    exact div_le_div_of_nonneg_right hdig (by norm_num)
  have h3 : |τ / 2| ≤ |τ| := by
    rw [abs_div, show |(2 : ℝ)| = 2 from by norm_num]
    linarith [abs_nonneg τ]
  calc ‖logDeriv Gammaℝ s‖
      = ‖(-(Real.log Real.pi : ℂ)) / 2 + Complex.digamma (s / 2) / 2‖ := by rw [heq]
    _ ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (s / 2) / 2‖ := norm_add_le _ _
    _ ≤ Real.log Real.pi / 2 + (C₀ * (1 + |τ / 2|)) / 2 := by rw [h1]; linarith [h2]
    _ ≤ (Real.log Real.pi / 2 + C₀ / 2) * (1 + |τ|) := by nlinarith [h3, hC₀0, abs_nonneg τ]

/-- The Γℝ-factor commutes with conjugation (Schwarz reflection of the arch
factor): `Γℝ(conj s) = conj (Γℝ s)`, from `Complex.Gamma_conj` and
`Complex.cpow_conj` at the positive-real base `π`. -/
private lemma Gammaℝ_conj_comm (s : ℂ) :
    Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  have h2conj : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  congr 1
  · have harg : ((Real.pi : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact fun h => Real.pi_ne_zero h.symm
    have h := Complex.cpow_conj (Real.pi : ℂ) (-s / 2) harg
    rw [Complex.conj_ofReal] at h
    rw [show -((starRingEnd ℂ) s) / 2 = (starRingEnd ℂ) (-s / 2) from by
      rw [map_div₀, map_neg, h2conj]]
    exact h
  · rw [show ((starRingEnd ℂ) s) / 2 = (starRingEnd ℂ) (s / 2) from by
      rw [map_div₀, h2conj]]
    exact Complex.Gamma_conj (s / 2)

/-- Conjugation symmetry of the Γ-factor's log-derivative on `Re > 0` — the
reflection lifted through the derivative (`HasDerivAt.conj_conj`). -/
private lemma logDeriv_Gammaℝ_conj {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (logDeriv Gammaℝ s) := by
  have hdiff : DifferentiableAt ℂ Gammaℝ s :=
    RiemannHypothesis.ArchWeld.differentiableAt_Gammaℝ hs
  have hcc := hdiff.hasDerivAt.conj_conj
  have hfun : (starRingEnd ℂ) ∘ Gammaℝ ∘ (starRingEnd ℂ) = Gammaℝ := by
    funext z
    simp only [Function.comp_apply]
    rw [Gammaℝ_conj_comm z, starRingEnd_self_apply]
  rw [hfun] at hcc
  have hderiv_conj : deriv Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv Gammaℝ s) :=
    hcc.deriv
  rw [logDeriv_apply, logDeriv_apply, hderiv_conj, Gammaℝ_conj_comm s, ← map_div₀]

/-- The cosine transform is even in `τ`. -/
private lemma cosTransform_even (g : ℝ → ℝ) (τ : ℝ) :
    cosTransform g (-τ) = cosTransform g τ := by
  unfold cosTransform
  congr 1
  funext w
  rw [show -τ * w = -(τ * w) by ring, Real.cos_neg]

/-- Quartic decay of the driving multiplier on any vertical line — the square
shape `zeroTransform = mellinWindow²` (`zeroTransform_sq`) against
`mellinWindow_decay`. -/
private lemma zeroTransform_line_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / ((1 + τ ^ 2) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := mellinWindow_decay x hx g hg σ
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  refine ⟨C₀ ^ 2, sq_nonneg _, fun τ => ?_⟩
  rw [zeroTransform_sq x g hg, norm_pow]
  calc ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2
      ≤ (C₀ / (1 + τ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC₀ τ) 2
    _ = C₀ ^ 2 / (1 + τ ^ 2) ^ 2 := by rw [div_pow]

/-- Continuity of the driving multiplier along any vertical line
(`mellinWindow_vert_continuous` at the window `autocorr g`). -/
private lemma zeroTransform_line_continuous (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) :
    Continuous (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)) :=
  mellinWindow_vert_continuous (autocorr g) (autocorr_isWindow x hx g hg) σ

/-- The four-way pointwise split of `logDeriv ξ` on a line `Re = σ > 1`:
`logDeriv ξ = 1/s + 1/(s−1) + logDeriv Γℝ − Σ Λ(n)·n^{−s}`
(`PoleTerms.logDeriv_xi_split` + the germ factorization `Λ = Γℝ·ζ` + Mathlib's
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`). -/
private lemma logDeriv_xi_line_split (σ : ℝ) (hσ : 1 < σ) (τ : ℝ) :
    logDeriv xi ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = 1 / ((σ : ℂ) + (τ : ℂ) * Complex.I)
        + 1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)
        + logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)
        - ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hone : (1 : ℝ) < s.re := by rw [hsre]; exact hσ
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hsre; linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_re] at hsre; linarith
  have hΛs : completedRiemannZeta s ≠ 0 :=
    RiemannHypothesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re hone
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hone
  have hGne : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hsplit := RiemannHypothesis.PoleTerms.logDeriv_xi_split s hs0 hs1 hΛs
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heqf : completedRiemannZeta =ᶠ[nhds s] fun z => Gammaℝ z * riemannZeta z := by
    filter_upwards [hopen.mem_nhds hone] with z hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hz; linarith
    have hGz : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    rw [riemannZeta_def_of_ne_zero hz0]
    field_simp
  have hlogeq : logDeriv completedRiemannZeta s
      = logDeriv (fun z => Gammaℝ z * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, heqf.deriv_eq, heqf.eq_of_nhds]
  have hmul := logDeriv_mul s hGne hζne
    (RiemannHypothesis.ArchWeld.differentiableAt_Gammaℝ (by linarith : 0 < s.re))
    (differentiableAt_riemannZeta hs1)
  have hLS := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hone
  have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
  have hLseq : LSeries (fun n => (Λ n : ℂ)) s
      = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    unfold LSeries
    exact tsum_congr fun n => LSeries.term_def₀ hΛ0 s n
  have hzeta_log : logDeriv riemannZeta s = -∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [logDeriv_apply, ← hLseq, hLS]
    ring
  rw [hsplit, hlogeq, hmul, hzeta_log]
  ring

/-- The four line pieces of the driver are individually integrable — window
decay² against bounded (poles, comb) or linear-growth (Γ) multipliers. -/
private lemma driver_pieces_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg σ
  have hAcont := zeroTransform_line_continuous x hx g hg σ
  have hline : Continuous (fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
  have hre : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I).re = σ := by
    intro τ; simp
  have hsne : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by
    intro τ h
    have := hre τ; rw [h, Complex.zero_re] at this; linarith
  have hs1ne : ∀ τ : ℝ, (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1) ≠ 0 := by
    intro τ h
    have h2 : ((((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)).re = σ - 1 := by simp
    rw [h, Complex.zero_re] at h2; linarith
  have hnorm_s : ∀ τ : ℝ, σ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ := by
    intro τ
    have h := Complex.abs_re_le_norm ((σ : ℂ) + (τ : ℂ) * Complex.I)
    rwa [hre τ, abs_of_pos (by linarith : (0 : ℝ) < σ)] at h
  have hnorm_s1 : ∀ τ : ℝ, σ - 1 ≤ ‖((σ : ℂ) + (τ : ℂ) * Complex.I) - 1‖ := by
    intro τ
    have h := Complex.abs_re_le_norm (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)
    have h2 : ((((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)).re = σ - 1 := by simp
    rwa [h2, abs_of_pos (by linarith : (0 : ℝ) < σ - 1)] at h
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hmaj : ∀ K : ℝ, Integrable (fun τ : ℝ => K * (1 + τ ^ 2)⁻¹) :=
    fun K => integrable_inv_one_add_sq.const_mul K
  have h1 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * (1 / σ)))
      ((hAcont.mul (Continuous.div continuous_const hline hsne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb1 : ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ 1 / σ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnorm_s τ)
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / (1 + τ ^ 2)) * (1 / σ) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb1 (norm_nonneg _) (by positivity)
      _ = C * (1 / σ) * (1 + τ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  have h2 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1))) := by
    refine Integrable.mono' (hmaj (C * (1 / (σ - 1))))
      ((hAcont.mul (Continuous.div continuous_const (hline.sub continuous_const)
        hs1ne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb2 : ‖(1 : ℂ) / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)‖ ≤ 1 / (σ - 1) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnorm_s1 τ)
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖(1 : ℂ) / (((σ : ℂ) + (τ : ℂ) * Complex.I) - 1)‖
        ≤ (C / (1 + τ ^ 2)) * (1 / (σ - 1)) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb2 (norm_nonneg _) (by positivity)
      _ = C * (1 / (σ - 1)) * (1 + τ ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide σ (by linarith)
  have h3 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hp3cont : Continuous (fun τ : ℝ =>
        zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      have hp3eq : (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I))
          = fun τ : ℝ => (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z)
              ((σ : ℂ) + (τ : ℂ) * Complex.I) := by
        funext τ
        rw [zeroTransform_sq x g hg]
      rw [hp3eq]
      refine continuous_iff_continuousAt.mpr fun τ => ?_
      have hFat : ContinuousAt (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z)
          ((fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) τ) :=
        (mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt x hx g hg _
          (by rw [hre τ]; linarith)).continuousAt
      exact ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I)
        hFat hline.continuousAt
    refine Integrable.mono' (hmaj (2 * C * C₁)) hp3cont.aestronglyMeasurable ?_
    filter_upwards with τ
    rw [norm_mul]
    have hgr := hC₁ σ τ (by linarith) le_rfl
    have ht : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have habs : 1 + |τ| ≤ 2 * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖logDeriv Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / ((1 + τ ^ 2) ^ 2)) * (C₁ * (1 + |τ|)) :=
          mul_le_mul (hC τ) hgr (norm_nonneg _) (by positivity)
      _ ≤ 2 * C * C₁ * (1 + τ ^ 2)⁻¹ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hmulkey : C * C₁ * (1 + |τ|) ≤ C * C₁ * (2 * (1 + τ ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg hC0 hC₁0.le)
          have hinv : 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
              = 2 * C * C₁ * (1 + τ ^ 2) := by
            rw [show 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
                = 2 * C * C₁ * (1 + τ ^ 2) * ((1 + τ ^ 2)⁻¹ * (1 + τ ^ 2)) from by ring,
              inv_mul_cancel₀ ht.ne', mul_one]
          rw [hinv]
          nlinarith [hmulkey]
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-σ : ℝ) := by
    intro n τ
    have hre' : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre']; intro h; linarith), hre']
  have hZsum : Summable (fun n : ℕ => Λ n * (n : ℝ) ^ (-σ : ℝ)) := by
    have h := comb_summable (σ - 1) (by linarith)
    refine h.congr fun n => ?_
    rw [show (-(1 + (σ - 1)) : ℝ) = -σ by ring]
  set Z : ℝ := ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ : ℝ) with hZdef
  have hnorm_term : ∀ (τ : ℝ) (n : ℕ),
      ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        = Λ n * (n : ℝ) ^ (-σ : ℝ) := by
    intro τ n
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnormcpow n τ]
  have htsum_bd : ∀ τ : ℝ,
      ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ Z := by
    intro τ
    have hsum_norm : Summable (fun n : ℕ =>
        ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖) :=
      hZsum.congr fun n => (hnorm_term τ n).symm
    calc ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ ∑' n : ℕ, ‖(Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = Z := by rw [hZdef]; exact tsum_congr (hnorm_term τ)
  have htsum_cont : Continuous (fun τ : ℝ =>
      ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine continuous_tsum (fun n => ?_) hZsum (fun n τ => le_of_eq (hnorm_term τ n))
    rcases eq_or_ne n 0 with hn | hn
    · have hΛ0 : ((Λ 0 : ℝ) : ℂ) = 0 := by rw [ArithmeticFunction.map_zero]; simp
      subst hn
      simp only [hΛ0, zero_mul]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact continuous_const.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl hncne))
  have h4 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * Z))
      ((hAcont.mul htsum_cont).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ (C / (1 + τ ^ 2)) * Z := by
          have hZ0 : 0 ≤ Z := tsum_nonneg fun n =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          exact mul_le_mul (le_trans (hC τ) (hquart τ)) (htsum_bd τ) (norm_nonneg _)
            (by positivity)
      _ = C * Z * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  exact ⟨h1, h2, h3, h4⟩

/-- The comb's tsum collapses to `primeComb`: the weights fold
(`n^{−(1+ε)}·e^{(1/2+ε)·log n} = n^{−1/2}`) and the window's own support law
(`autocorr_eq_zero_of_window`) truncates the sum at `n ≤ x`. -/
private lemma comb_tsum_eq_primeComb (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (_hε : 0 < ε) :
    (∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)))
      = ((primeComb x g : ℝ) : ℂ) := by
  have hvanish : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ)
            * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hbig
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hnx : x < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hbig
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hlog : Real.log x < |Real.log n| := by
        have hlt : Real.log x < Real.log n := Real.log_lt_log (by linarith) hnx
        rwa [abs_of_nonneg (Real.log_nonneg hn1)]
      rw [autocorr_eq_zero_of_window x hx g hg _ hlog]
      simp
  rw [tsum_eq_sum hvanish]
  unfold primeComb
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hcpow : (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) = (((n : ℝ) ^ (-(1 + ε) : ℝ) : ℝ) : ℂ) := by
    rw [show -((1 + ε : ℝ) : ℂ) = ((-(1 + ε) : ℝ) : ℂ) by push_cast; ring,
      show (n : ℂ) = (((n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hn0.le]
  have hexp : Real.exp ((1 / 2 + ε) * Real.log n) = (n : ℝ) ^ ((1 / 2 + ε) : ℝ) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hmulr : (n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)
      = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hsqrt : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hreal : Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
        * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
      = Λ n / Real.sqrt n * autocorr g (Real.log n) := by
    rw [show Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
        = Λ n * ((n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
          * autocorr g (Real.log n) from by ring,
      hmulr, hsqrt]
    ring
  calc (Λ n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))
      = ((Λ n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)) : ℝ) : ℂ) := by
        rw [hcpow, hexp]
        push_cast
        ring
    _ = ((Λ n / Real.sqrt n * autocorr g (Real.log n) : ℝ) : ℂ) := by rw [hreal]

end PrivateBricks

/-! ## Leg (A): the right-line evaluation -/

/-- **Leg (A) — the right-line evaluation.**  On `Re = 1+ε`, with `ξ` nonvanishing
via `completedRiemannZeta ≠ 0` (`hΛ`, being proved by another agent), the split
`logDeriv ξ = 1/s + 1/(s−1) + logDeriv Γℝ + logDeriv ζ` integrated against the
autocorrelation transform gives pole `2π M₀²`, Γ-leg `archLine`, and comb
`−2π·primeComb`.

Stands on the corpus reductions:
`PoleTerms.logDeriv_xi_split` (the four-way split, needs `hΛ`),
`PoleTerms.pole_lineIntegrals_sum` (`∫τ M_A·(1/s+1/(s−1)) = 2π·poleMoment A`,
with `poleMoment (autocorr g) = (poleMoment g)²` by `zeroTransform_pole`),
`RightLineComb.rightLine_eq_comb` (`∫τ M_A·Σ Λ n^{-s} = 2π·Σ …`; the weights
collapse `n^{-(1+ε)}·e^{(1/2+ε)log n} = n^{-1/2}` so the sum is exactly
`primeComb x g`, `autocorr g (log n)` vanishing for `n > x`), and
`completedRiemannZeta = Γℝ·ζ` so `logDeriv ζ = −Σ Λ n^{-s}`.

REMAINING: integrability/`integral_add` glue for the four-way split, the
`LSeries Λ = −logDeriv ζ` identity, and the `poleMoment A = (poleMoment g)²`
bridge — all against the named corpus lemmas. -/
lemma driver_eq_rightLine (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε)
    (hΛ : ∀ τ : ℝ, completedRiemannZeta ((1+ε:ℂ)+(τ:ℂ)*Complex.I) ≠ 0) :
    driver g (1+ε)
      = 2*(Real.pi:ℂ)*((poleMoment g:ℝ):ℂ)^2 + archLine g ε
        - 2*(Real.pi:ℂ)*((primeComb x g:ℝ):ℂ) := by
  have _ := hΛ 0   -- the nonvanishing is re-derived internally at every τ
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  obtain ⟨h1, h2, h3, h4⟩ := driver_pieces_integrable x hx g hg (1+ε) hσ1
  -- the pointwise four-way split under the integral
  have hpt : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    intro τ
    rw [logDeriv_xi_line_split (1+ε) hσ1 τ]
    ring
  -- split the driver into the four line integrals
  have h12 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))) := h1.add h2
  have h123 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := h12.add h3
  have hdriver : driver g (1+ε)
      = ((∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1)))
        + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    calc driver g (1+ε)
        = ∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I))) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) :=
          MeasureTheory.integral_sub h123 h4
      _ = ((∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
            + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))))
          + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
          exact congrArg (fun X => X - ∫ τ : ℝ,
              zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
                * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
            (MeasureTheory.integral_add h12 h3)
      _ = ((∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
          + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1)))
        + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
          exact congrArg (fun X => (X
              + (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
                  * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)))
              - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
                  * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
            (MeasureTheory.integral_add h1 h2)
  -- the two pole integrals sum to 2π·M₀(autocorr g) = 2π·M₀(g)²
  have hpole := RiemannHypothesis.PoleTerms.pole_lineIntegrals_sum (x^2) hx2 (autocorr g)
    hgW (1+ε) hσ1
  simp only [mellinWindow_autocorr_eq] at hpole
  have hpole_sq : ((poleMoment (autocorr g) : ℝ) : ℂ) = ((poleMoment g : ℝ) : ℂ)^2 := by
    have hmw := (mellinWindow_pole (x^2) (autocorr g) hgW).1
    have hzt := (zeroTransform_pole x g hg).1
    rw [mellinWindow_autocorr_eq] at hmw
    rw [← hmw, hzt]
  -- the Γ integral is archLine
  have harch : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) = archLine g ε := by
    unfold archLine
    simp only [hcast]
  -- the comb integral evaluates to 2π·primeComb
  have hcomb := rightLine_eq_comb (x := x^2) hx2 (autocorr g) hgW ε hε
  simp only [mellinWindow_autocorr_eq, ← hcast] at hcomb
  have hcombval : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
      = 2 * (Real.pi:ℂ) * ((primeComb x g : ℝ) : ℂ) := by
    rw [hcomb, comb_tsum_eq_primeComb x hx g hg ε hε]
  rw [hdriver, hpole, hpole_sq, harch, hcombval]
  push_cast
  ring

/-! ## Leg (B): the zero-line split (mechanical: S4′ + the swap) -/

/-- **Leg (B) — the zero-side split.**  Substituting S4′ into the driver and
swapping the `τ`-integral with the sum over zeros.

Stands on the corpus reductions:
`Hadamard.logDeriv_xi_eq_add_tsum` (S4′, supplies the constant `B` as `hBS4`) and
`ZeroSideSwap.mellinWindow_zero_tsum_swap` (the `∫τ ↔ Σρ` swap, applied to the
window `autocorr g`).

REMAINING: pull the driver integral through `B + Σρ` (`integral_add`, the
`B·I₀` constant leg, and `integral_const_mul`) and rewrite the swap via
`mellinWindow_autocorr_eq`. -/
lemma driver_split_zeroLine (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s = B + ∑' u : XiZeros,
        ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    driver g (1+ε)
      = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  -- the driving multiplier is integrable on the line
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  -- the driver's integrand is integrable (four-piece assembly, as in leg A)
  obtain ⟨h1, h2, h3, h4⟩ := driver_pieces_integrable x hx g hg (1+ε) hσ1
  have hpt : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - 1))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
              * ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    intro τ
    rw [logDeriv_xi_line_split (1+ε) hσ1 τ]
    ring
  have hDint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine (((((h1.add h2).add h3).sub h4)).congr ?_)
    filter_upwards with τ
    exact (hpt τ).symm
  -- ξ is nonvanishing on the line Re = 1+ε (all its zeros have Re < 1)
  have hxine : ∀ τ : ℝ, xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) ≠ 0 := by
    intro τ h0
    have h' : riemannZeta (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) = 0
        ∧ 0 < ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re
        ∧ ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re < 1 := (xi_zero_iff _).mp h0
    have hre : ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = 1+ε := by simp
    rw [hre] at h'
    linarith [h'.2.2]
  -- pointwise S4′ substitution
  have hsub : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv xi (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) := by
    intro τ
    rw [hBS4 _ (hxine τ)]
    ring
  -- the zero-series piece is integrable: driver integrand minus the constant leg
  have htsum_int : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) := by
    refine ((hDint.sub (hAint.const_mul B)).congr ?_)
    filter_upwards with τ
    simp only [Pi.sub_apply]
    rw [hsub τ]
    ring
  -- split off the B-leg and swap the zero series with the integral
  have hswap := mellinWindow_zero_tsum_swap (x^2) hx2 (autocorr g) hgW (1+ε) hσ1
  simp only [mellinWindow_autocorr_eq] at hswap
  calc driver g (1+ε)
      = ∫ τ : ℝ, (B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsub)
    _ = (∫ τ : ℝ, B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros, ((xiDivisor u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) :=
        MeasureTheory.integral_add (hAint.const_mul B) htsum_int
    _ = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
        rw [MeasureTheory.integral_const_mul, hswap]
        rfl

/-! ## Private bricks for leg (C) (additive helpers, 2026-07-05)

Corpus reductions: `ExplicitFormula.xi_one_sub`/`logDeriv_xi_one_sub` (the
functional equation, PROVED), Mathlib's
`analyticOrderAt_comp_of_deriv_ne_zero` (divisor invariance under the affine
involution), `PoleTerms.inner_tau_integral`/`pole_lineIntegral_pos` (the
Fubini template, re-run with the pole at `ρ`), `Hadamard`'s inline
summability block (exported as `S4_summable_at`), and
`WeilForm.autocorr_neg` (the half-line fold). -/

section LegCBricks

/-- ξ's divisor is `ρ ↦ 1−ρ` symmetric — the functional equation `xi_one_sub`
carried through Mathlib's `analyticOrderAt_comp_of_deriv_ne_zero` at the affine
involution `z ↦ 1−z`. -/
private lemma xiDivisor_one_sub (ρ : ℂ) : xiDivisor (1 - ρ) = xiDivisor ρ := by
  have hord : analyticOrderAt xi (1 - ρ) = analyticOrderAt xi ρ := by
    have hganalytic : AnalyticAt ℂ (fun z : ℂ => 1 - z) ρ := by fun_prop
    have hg' : deriv (fun z : ℂ => 1 - z) ρ ≠ 0 := by
      have h : HasDerivAt (fun z : ℂ => (1:ℂ) - z) (-1) ρ := by
        exact ((hasDerivAt_const ρ (1:ℂ)).sub (hasDerivAt_id ρ)).congr_deriv (by simp)
      rw [h.deriv]
      norm_num
    have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) hganalytic hg'
    have hfun : xi ∘ (fun z : ℂ => 1 - z) = xi := funext fun z => xi_one_sub z
    rw [hfun] at hcomp
    exact hcomp.symm
  have hmero : MeromorphicOn xi (Set.univ : Set ℂ) :=
    fun w _ => (xi_differentiable.analyticAt w).meromorphicAt
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ _),
    MeromorphicOn.divisor_apply hmero (Set.mem_univ _),
    (xi_differentiable.analyticAt (1-ρ)).meromorphicOrderAt_eq,
    (xi_differentiable.analyticAt ρ).meromorphicOrderAt_eq, hord]

/-- The `ρ ↦ 1−ρ` involution on ξ's zero set (`xi_one_sub`). -/
private def xiZerosReflect : XiZeros ≃ XiZeros where
  toFun u := ⟨1 - u.val, by rw [xi_one_sub]; exact u.property⟩
  invFun u := ⟨1 - u.val, by rw [xi_one_sub]; exact u.property⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

/-- S4′'s per-point absolute summability (Hadamard's inline block, exported):
for `s` off the zero set, `Σ_ρ m_ρ·(1/(s−ρ)+1/ρ)` converges absolutely. -/
private lemma S4_summable_at (s : ℂ) (hs : xi s ≠ 0) :
    Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  have hne : ∀ u : XiZeros, s ≠ u.val := fun u h => hs (h ▸ u.property)
  apply Summable.of_norm_bounded_eventually
    (g := fun u : XiZeros => (2 * ‖s‖) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2))
    (xiZeros_summable_divisor_inv_sq.mul_left (2 * ‖s‖))
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (xiZeros_finite_norm_le (2 * ‖s‖ + 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
  have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
  have hu0' : (u.val : ℂ) ≠ 0 := xiZero_ne_zero u
  have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
    field_simp
    ring
  have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
    have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
      calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
        _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
    linarith [hN.le]
  have hZnn : (0 : ℝ) ≤ (xiDivisor u.val : ℝ) := xiDivisor_nonneg u.val
  calc ‖(xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
      = (xiDivisor u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
        rw [norm_mul]
        congr 1
        rw [show ((xiDivisor u.val : ℤ) : ℂ) = (((xiDivisor u.val : ℤ) : ℝ) : ℂ) by
            push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hZnn]
    _ = (xiDivisor u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
        rw [hcollapse, norm_div, norm_mul]
    _ ≤ (xiDivisor u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
        apply mul_le_mul_of_nonneg_left _ hZnn
        apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
        exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
    _ = (2 * ‖s‖) * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
        field_simp

/-- **(D3ρ) the moved-pole line-integral**: for `Re ρ < 1 < σ`,
`∫τ M_g(σ+iτ)·(1/(s−ρ)) = 2π·∫_{Ioi 0} g(u)·e^{(ρ−½)u} du` —
`PoleTerms.pole_lineIntegral_pos`'s Fubini re-run with the pole at `ρ`. -/
private lemma pole_lineIntegral_at (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) (ρ : ℂ) (hρ : ρ.re < 1) :
    (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * (1 / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)))
      = ((2 * Real.pi : ℝ) : ℂ)
          * ∫ u in Set.Ioi (0:ℝ), (g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)) := by
  classical
  have hMcont : Continuous (fun τ : ℝ => mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)) :=
    mellinWindow_vert_continuous g hg σ
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  -- (D1ρ) the representation 1/(s−ρ) = ∫_{Ioi 0} e^{−(s−ρ)u} du
  have hrep : ∀ τ : ℝ, (1:ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)
      = ∫ u in Set.Ioi (0:ℝ),
          Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)) := by
    intro τ
    have hare : (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)).re < 0 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        mul_one, sub_zero, add_zero]
      linarith
    have h := integral_exp_mul_complex_Ioi hare (0:ℝ)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [h, neg_div_neg_eq]
  -- (D2ρ) the inner τ-integral, the pole factor pulled out
  have hinner : ∀ u : ℝ, (∫ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
      * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)) := by
    intro u
    have hpt : ∀ τ : ℝ, mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
        * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))
        = Complex.exp (ρ * (u:ℂ)) * (mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
            * Complex.exp (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ))) := by
      intro τ
      rw [show -(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)
            = ρ * (u:ℂ) + (-((σ:ℂ) + (τ:ℂ) * Complex.I) * (u:ℂ)) from by ring,
        Complex.exp_add]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      RiemannHypothesis.PoleTerms.inner_tau_integral x hx g hg σ u]
    rw [show Complex.exp (ρ * (u:ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ)
          * Complex.exp (-(u:ℂ) / 2))
        = ((2 * Real.pi : ℝ) : ℂ) * (g u : ℂ)
          * (Complex.exp (ρ * (u:ℂ)) * Complex.exp (-(u:ℂ) / 2)) from by ring,
      ← Complex.exp_add]
    congr 2
    ring
  -- Fubini domination
  have hInt : Integrable (Function.uncurry (fun (τ u : ℝ) =>
        mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)
          * Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hφ : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C
    have hψ : Integrable (fun u : ℝ => Real.exp (-(σ - ρ.re) * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    have hG := hφ.mul_prod hψ
    apply hG.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact hMcont.comp continuous_fst
      · exact Complex.continuous_exp.comp (by fun_prop)
    · apply ae_of_all
      rintro ⟨τ, u⟩
      simp only [Function.uncurry]
      rw [norm_mul]
      have h1 : ‖mellinWindow g ((σ:ℂ) + (τ:ℂ) * Complex.I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
        have := hC τ; rwa [div_eq_mul_inv] at this
      have h2 : ‖Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ))‖
          = Real.exp (-(σ - ρ.re) * u) := by
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.add_re,
          Complex.mul_im, Complex.neg_im, Complex.sub_im, Complex.add_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- assemble: rep → pull-in → swap → inner → scale
  simp_rw [show ∀ τ : ℝ, (1:ℂ) / (((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ)
      = ∫ u in Set.Ioi (0:ℝ),
          Complex.exp (-(((σ:ℂ) + (τ:ℂ) * Complex.I) - ρ) * (u:ℂ)) from hrep,
    ← MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hInt]
  simp_rw [hinner, mul_assoc]

/-- The per-zero integral splits into the moved-pole half-line and the `1/ρ`
moment: `perZero(ρ) = 2π·∫_{Ioi 0} A_g(u)e^{(ρ−½)u} du + (1/ρ)·lineMass`. -/
private lemma perZero_eq_halfline_add_moment (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) (ρ : ℂ) (hρre : ρ.re < 1) :
    perZeroIntegral g (1+ε) ρ
      = ((2 * Real.pi : ℝ) : ℂ)
          * (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)))
        + (1/ρ) * lineMass g (1+ε) := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  have hline : Continuous (fun τ : ℝ => ((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) := by fun_prop
  have hsρne : ∀ τ : ℝ, (((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ ≠ 0 := by
    intro τ h
    have h2 : ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ).re = (1+ε) - ρ.re := by simp
    rw [h, Complex.zero_re] at h2
    linarith
  have hnormρ : ∀ τ : ℝ, (1+ε) - ρ.re ≤ ‖(((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ‖ := by
    intro τ
    have h := Complex.abs_re_le_norm ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ)
    have h2 : ((((1+ε:ℝ):ℂ) + (τ:ℂ) * Complex.I) - ρ).re = (1+ε) - ρ.re := by simp
    rwa [h2, abs_of_pos (by linarith)] at h
  have hI1 : Integrable (fun τ : ℝ => zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))) := by
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul (C * (1/((1+ε) - ρ.re))))
      ((hAcont.mul (Continuous.div continuous_const (hline.sub continuous_const)
        hsρne)).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    have hb : ‖(1:ℂ) / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)‖ ≤ 1/((1+ε) - ρ.re) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (hnormρ τ)
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
          * ‖(1:ℂ) / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)‖
        ≤ (C / (1 + τ ^ 2)) * (1/((1+ε) - ρ.re)) :=
          mul_le_mul (le_trans (hC τ) (hquart τ)) hb (norm_nonneg _) (by positivity)
      _ = C * (1/((1+ε) - ρ.re)) * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  have hI2 : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ)) := hAint.mul_const (1/ρ)
  have hpt : ∀ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ) + 1/ρ)
      = zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))
        + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ) := fun τ => by ring
  have hpole := pole_lineIntegral_at (x^2) hx2 (autocorr g) hgW (1+ε) hσ1 ρ hρre
  simp only [mellinWindow_autocorr_eq] at hpole
  have hlm : lineMass g (1+ε)
      = ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := rfl
  calc perZeroIntegral g (1+ε) ρ
      = ∫ τ : ℝ, (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ))
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ)) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - ρ)))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * (1/ρ) :=
        MeasureTheory.integral_add hI1 hI2
    _ = ((2 * Real.pi : ℝ) : ℂ)
          * (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ)
              * Complex.exp ((ρ - 1/2) * (u:ℂ)))
        + (1/ρ) * lineMass g (1+ε) := by
        rw [hpole, MeasureTheory.integral_mul_const, hlm]
        ring

/-- The two half-lines at `ρ` and `1−ρ` rebuild the full transform:
`∫_{Ioi 0} A e^{(ρ−½)u} + ∫_{Ioi 0} A e^{((1−ρ)−½)u} = zeroTransform g ρ`
(the `u ↦ −u` fold through `autocorr_neg`). -/
private lemma halfline_pair (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp ((ρ - 1/2) * (u:ℂ)))
      + (∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ) * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)))
      = zeroTransform g ρ := by
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hAcont : Continuous (autocorr g) := hgW.smooth.continuous
  have hAcs : HasCompactSupport (autocorr g) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log (x^2) / 2)) (Real.log (x^2) / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc, ← abs_le]
    exact not_lt.mp (fun hlt => (Function.mem_support.mp hw) (hgW.support w hlt))
  have hfcont : Continuous (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    (Complex.continuous_ofReal.comp hAcont).mul (Complex.continuous_exp.comp (by fun_prop))
  have hfcs : HasCompactSupport (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    ((hAcs.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero)).mul_right
  have hfint : Integrable (fun w : ℝ =>
      (autocorr g w : ℂ) * Complex.exp ((ρ - 1/2) * (w:ℂ))) :=
    hfcont.integrable_of_hasCompactSupport hfcs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hfint.integrableOn hfint.integrableOn
  have hrefl : (∫ w in Set.Iic (0:ℝ), (autocorr g w : ℂ)
        * Complex.exp ((ρ - 1/2) * (w:ℂ)))
      = ∫ u in Set.Ioi (0:ℝ), (autocorr g u : ℂ)
        * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)) := by
    have h := integral_comp_neg_Iic (0:ℝ)
      (fun u : ℝ => (autocorr g u : ℂ) * Complex.exp (((1 - ρ) - 1/2) * (u:ℂ)))
    simp only [neg_zero] at h
    rw [← h]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
    intro w _
    simp only
    rw [show autocorr g (-w) = autocorr g w from autocorr_neg g w]
    congr 2
    push_cast
    ring
  rw [← hrefl, add_comm, hsplit]
  rfl

/-- **The Hadamard constant from the functional equation**:
`B = −(1/2)·Σ_ρ m_ρ·(1/ρ + 1/(1−ρ))` — S4′ evaluated at `s = 2` and `s = −1`,
the oddness `logDeriv ξ(1−s) = −logDeriv ξ(s)`, and the `ρ ↦ 1−ρ` reindex. -/
private lemma B_eq_neg_half_sum (B : ℂ)
    (hBS4 : ∀ s : ℂ, xi s ≠ 0 → logDeriv xi s = B + ∑' u : XiZeros,
      ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    B = -(1/2) * ∑' u : XiZeros,
      (xiDivisor u.val : ℂ) * (1 / u.val + 1 / (1 - u.val)) := by
  have hxi2 : xi (2:ℂ) ≠ 0 := by
    intro h
    rw [xi_eq_completed (by norm_num) (by norm_num)] at h
    have h2 : completedRiemannZeta (2:ℂ) = 0 := by
      have he : ((2:ℂ) * (2 - 1) / 2) = 1 := by norm_num
      rw [he, one_mul] at h
      exact h
    exact RiemannHypothesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re
      (by norm_num : (1:ℝ) < (2:ℂ).re) h2
  have hximinus : xi (-1:ℂ) ≠ 0 := by
    rw [show (-1:ℂ) = 1 - 2 by ring, xi_one_sub]
    exact hxi2
  have h2 := hBS4 2 hxi2
  have hm1 := hBS4 (-1) hximinus
  have hodd : logDeriv xi (-1:ℂ) = - logDeriv xi 2 := by
    rw [show (-1:ℂ) = 1 - 2 by ring]
    exact logDeriv_xi_one_sub 2
  have hS1 := S4_summable_at 2 hxi2
  have hS2 := S4_summable_at (-1) hximinus
  have hS2' : Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val))) := by
    have h := (xiZerosReflect.summable_iff (f := fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))).mpr hS2
    refine h.congr fun u => ?_
    simp only [Function.comp_apply]
    show (xiDivisor (xiZerosReflect u).val : ℂ)
        * (1 / ((-1:ℂ) - (xiZerosReflect u).val) + 1 / (xiZerosReflect u).val) = _
    rw [show (xiZerosReflect u).val = 1 - u.val from rfl, xiDivisor_one_sub,
      show (-1:ℂ) - (1 - u.val) = u.val - 2 from by ring]
  have hreidx : (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))
      = ∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)) := by
    rw [← Equiv.tsum_eq xiZerosReflect (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))]
    apply tsum_congr
    intro u
    rw [show (xiZerosReflect u).val = 1 - u.val from rfl, xiDivisor_one_sub,
      show (-1:ℂ) - (1 - u.val) = u.val - 2 from by ring]
  have hcomb : (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / ((2:ℂ) - u.val) + 1 / u.val))
      + (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)))
      = ∑' u : XiZeros, (xiDivisor u.val : ℂ) * (1 / u.val + 1 / (1 - u.val)) := by
    rw [← Summable.tsum_add hS1 hS2']
    apply tsum_congr
    intro u
    have hkey : (1:ℂ) / (u.val - 2) = -(1 / ((2:ℂ) - u.val)) := by
      rw [show u.val - 2 = -((2:ℂ) - u.val) from by ring, one_div, inv_neg, one_div]
    rw [hkey]
    ring
  have h3 : logDeriv xi 2 + logDeriv xi (-1:ℂ) = 0 := by
    rw [hodd]
    ring
  rw [h2, hm1, hreidx] at h3
  have h4 : 2 * B + ((∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / ((2:ℂ) - u.val) + 1 / u.val))
      + (∑' u : XiZeros,
        (xiDivisor u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)))) = 0 := by
    linear_combination h3
  rw [hcomb] at h4
  linear_combination h4 / 2

end LegCBricks

/-! ## Leg (C): the collapse — the genuinely new step -/

/-- **Leg (C) — the zero-line collapse (the genuinely NEW piece).**  Each per-zero
integral `∫τ M_A(σ+iτ)·(1/(s−ρ)+1/ρ)` evaluates, via
`1/(s−ρ) = ∫_{Ioi 0} e^{−(s−ρ)u}` (`Re(s−ρ) > 0`) + Fubini + the inner
`τ`-integral (`PoleTerms.inner_tau_integral` for the window `autocorr g`), to a
HALF-line Mellin root `2π·∫_{Ioi 0} A_g(u) e^{(ρ−½)u} du` plus a `1/ρ` moment.
The `ρ ↔ 1−ρ` reflection (`ExplicitFormulaWindows.zeroTransform_reflect`, and
`autocorr` evenness) pairs the half-line at `ρ` with the half-line at `1−ρ` to
rebuild the FULL-line transform `zeroTransform g ρ`, halving the count — so
`Σ_ρ m_ρ·(half-line) = ½·Σ_ρ m_ρ·zeroTransform g ρ`.  The `B`-term `B·I₀` and the
`1/ρ` moments `2π A_g(0)·Σ m_ρ/ρ` are the ξ-Hadamard constant terms; they cancel
(the `B + Σ m_ρ/ρ` bookkeeping of the completed ζ).  Net constant: `π`.

Stands on: `PoleTerms.pole_lineIntegral_pos`/`pole_lineIntegral_twin`,
`PoleTerms.inner_tau_integral`, `LineShift.lineShift_of_differentiable`,
`ExplicitFormulaWindows.zeroTransform_reflect`.

REMAINING (the whole content): the per-zero half-line evaluation, the
reflection pairing, the summability interchange, and the `B`/`1ρ` cancellation. -/
lemma zeroLine_collapse (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, xi s ≠ 0 →
      logDeriv xi s = B + ∑' u : XiZeros,
        ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    B * lineMass g (1+ε)
      + ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val
      = (Real.pi:ℂ) * ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  -- the strip facts per zero
  have hstrip : ∀ u : XiZeros, 0 < (u.val).re ∧ (u.val).re < 1 := by
    intro u
    have h' : riemannZeta u.val = 0 ∧ 0 < (u.val).re ∧ (u.val).re < 1 :=
      (xi_zero_iff u.val).mp u.property
    exact ⟨h'.2.1, h'.2.2⟩
  -- Σ m·perZero converges absolutely (the swap machinery's L¹ masses)
  have hterm_val : ∀ u : XiZeros,
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
        = ∫ τ : ℝ, zeroTerm (autocorr g) (1+ε) u τ := by
    intro u
    unfold perZeroIntegral zeroTerm
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext τ
    simp only [mellinWindow_autocorr_eq]
    ring
  have hpersum : Summable (fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val) := by
    refine Summable.of_norm_bounded
      (zeroTerm_summable_integral_norm (x^2) hx2 (autocorr g) hgW (1+ε) hσ1) ?_
    intro u
    rw [hterm_val u]
    exact norm_integral_le_integral_norm _
  have hfι : Summable (fun u : XiZeros =>
      (xiDivisor (xiZerosReflect u).val : ℂ)
        * perZeroIntegral g (1+ε) (xiZerosReflect u).val) :=
    (xiZerosReflect.summable_iff (f := fun u : XiZeros =>
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)).mpr hpersum
  -- the pairing: Σ f = ½·Σ (f + f∘ι)
  have hpair : (∑' u : XiZeros, (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
      = (1/2) * ∑' u : XiZeros,
          ((xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
            + (xiDivisor (xiZerosReflect u).val : ℂ)
                * perZeroIntegral g (1+ε) (xiZerosReflect u).val) := by
    have hι : (∑' u : XiZeros, (xiDivisor (xiZerosReflect u).val : ℂ)
          * perZeroIntegral g (1+ε) (xiZerosReflect u).val)
        = ∑' u : XiZeros, (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val :=
      Equiv.tsum_eq xiZerosReflect (fun u : XiZeros =>
        (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
    have hadd : (∑' u : XiZeros,
          ((xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
            + (xiDivisor (xiZerosReflect u).val : ℂ)
                * perZeroIntegral g (1+ε) (xiZerosReflect u).val))
        = (∑' u : XiZeros, (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
          + ∑' u : XiZeros, (xiDivisor (xiZerosReflect u).val : ℂ)
              * perZeroIntegral g (1+ε) (xiZerosReflect u).val :=
      Summable.tsum_add hpersum hfι
    rw [hadd, hι]
    ring
  -- the per-pair evaluation: half-lines pair into the full transform
  have hpaireval : ∀ u : XiZeros,
      (xiDivisor u.val : ℂ) * perZeroIntegral g (1+ε) u.val
        + (xiDivisor (xiZerosReflect u).val : ℂ)
            * perZeroIntegral g (1+ε) (xiZerosReflect u).val
      = 2 * (Real.pi:ℂ) * ((xiDivisor u.val:ℂ) * zeroTransform g u.val)
        + lineMass g (1+ε) * ((xiDivisor u.val:ℂ) * (1/u.val + 1/(1 - u.val))) := by
    intro u
    rw [show (xiZerosReflect u).val = 1 - u.val from rfl, xiDivisor_one_sub]
    rw [perZero_eq_halfline_add_moment x hx g hg ε hε u.val (hstrip u).2,
      perZero_eq_halfline_add_moment x hx g hg ε hε (1 - u.val)
        (by rw [Complex.sub_re, Complex.one_re]; linarith [(hstrip u).1])]
    have hhp := halfline_pair x hx g hg u.val
    push_cast
    linear_combination (2 * (Real.pi:ℂ)) * ((xiDivisor u.val : ℂ)) * hhp
  -- the two split summabilities
  have hxi1 : xi (1:ℂ) ≠ 0 := by
    rw [show (1:ℂ) = 1 - 0 by ring, xi_one_sub, xi_zero]
    norm_num
  have hsuminv : Summable (fun u : XiZeros =>
      (xiDivisor u.val:ℂ) * (1/u.val + 1/(1 - u.val))) := by
    refine (S4_summable_at 1 hxi1).congr fun u => ?_
    ring
  -- Σ m·zT summable (the leg-2 window-decay bucket argument, re-run in place:
  -- `zeroSum_summable_complex` is declared below this lemma in file order)
  have hztsum : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val) := by
    obtain ⟨C, hC⟩ := mellinWindow_decay_uniform (x ^ 2) hx2 (autocorr g) hgW 0 1
    have hbound : ∀ ρ : XiZeros, ‖zeroTransform g ρ.val‖ ≤ C / ‖ρ.val‖ ^ 2 := by
      intro ρ
      obtain ⟨hre0, hre1⟩ := hstrip ρ
      have hmem : ρ.val.re ∈ Set.Icc (0:ℝ) 1 := ⟨hre0.le, hre1.le⟩
      have hz : (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I = ρ.val := Complex.re_add_im ρ.val
      have hstep := hC ρ.val.re hmem ρ.val.im
      rw [hz] at hstep
      have hCnn : 0 ≤ C := by
        have hnonneg : 0 ≤ C / (1 + ρ.val.im ^ 2) := le_trans (norm_nonneg _) hstep
        by_contra hneg
        push_neg at hneg
        exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg (by positivity)))
      have hnormsq : ‖ρ.val‖ ^ 2 = ρ.val.re ^ 2 + ρ.val.im ^ 2 := by
        have h := Complex.sq_norm_sub_sq_re ρ.val
        linarith
      have hle : ‖ρ.val‖ ^ 2 ≤ 1 + ρ.val.im ^ 2 := by
        rw [hnormsq]
        nlinarith [hre0, hre1]
      have hnormpos : (0:ℝ) < ‖ρ.val‖ := norm_pos_iff.mpr (xiZero_ne_zero ρ)
      calc ‖zeroTransform g ρ.val‖ = ‖mellinWindow (autocorr g) ρ.val‖ := by
            rw [mellinWindow_autocorr_eq]
        _ ≤ C / (1 + ρ.val.im ^ 2) := hstep
        _ ≤ C / ‖ρ.val‖ ^ 2 := div_le_div_of_nonneg_left hCnn (pow_pos hnormpos 2) hle
    refine Summable.of_norm_bounded (xiZeros_summable_divisor_inv_sq.mul_left C) ?_
    intro ρ
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (xiDivisor_nonneg ρ.val)]
    calc (xiDivisor ρ.val:ℝ) * ‖zeroTransform g ρ.val‖
        ≤ (xiDivisor ρ.val:ℝ) * (C / ‖ρ.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ρ) (xiDivisor_nonneg ρ.val)
      _ = C * ((xiDivisor ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by ring
  have hsumzT : Summable (fun u : XiZeros =>
      2 * (Real.pi:ℂ) * ((xiDivisor u.val:ℂ) * zeroTransform g u.val)) :=
    hztsum.mul_left _
  -- assemble: pair, evaluate, split, and cancel the constant legs
  rw [hpair, tsum_congr hpaireval,
    Summable.tsum_add hsumzT (hsuminv.mul_left (lineMass g (1+ε))),
    tsum_mul_left, tsum_mul_left, B_eq_neg_half_sum B hBS4]
  ring

/-- **Leg (B)+(C) composed** — the zero-side value of the driver.  PROVED from
`driver_split_zeroLine` and `zeroLine_collapse`, threading the S4′ constant. -/
lemma driver_eq_piZeroSum (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    driver g (1+ε)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val := by
  obtain ⟨B, hBS4⟩ := logDeriv_xi_eq_add_tsum
  rw [driver_split_zeroLine x hx g hg ε hε B hBS4]
  exact zeroLine_collapse x hx g hg ε hε B hBS4

/-! ## The Γ-leg identity -/

/-- **Arch leg** — `archLine` on `Re = 1+ε` equals the critical-line arch block
`∫_{Ioi 0} ĝ(τ)² k(τ)`.  The line shift `Re = 1+ε → ½`
(`LineShift.lineShift_of_differentiable`), the fold `ℝ → Ioi 0` with the real
part, and the pointwise weld `archKernel = 2 Re logDeriv Γℝ`
(`ArchWeldForm.archIntegral_eq_normSq_logDeriv`, `cosTransform_sq_eq_normSq_mellinWindow`).

REMAINING: the shift's analyticity + decay hypotheses (from
`mellinWindow_decay` / `GuinandWeil`), the half-line fold, and the real-part
identification through the weld. -/
lemma archLine_eq_archBlock (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    archLine g ε
      = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ : ℝ):ℂ) := by
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  have hhalf : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
  -- differentiability of the driving function on the closed strip
  have hd : ∀ z : ℂ, z.re ∈ Set.Icc (1/2:ℝ) (1+ε) →
      DifferentiableAt ℂ (fun z => (mellinWindow g z) ^ 2 * logDeriv Gammaℝ z) z := by
    intro z hz
    exact mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt x hx g hg z
      (lt_of_lt_of_le (by norm_num) (Set.mem_Icc.mp hz).1)
  -- uniform strip decay: window decay² × Γ-growth
  obtain ⟨C₀, hC₀u⟩ := mellinWindow_decay_uniform x hx g hg (1/2) (1+ε)
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide (1+ε) (by linarith)
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀u (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  have hdecF : ∀ σ' ∈ Set.Icc (1/2:ℝ) (1+ε), ∀ τ : ℝ,
      ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
          * logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ (2*C₀^2*C₁) / (1 + τ^2) := by
    intro σ' hσ' τ
    obtain ⟨hσ'l, hσ'r⟩ := Set.mem_Icc.mp hσ'
    have hmw := hC₀u σ' hσ' τ
    have hgr := hC₁ σ' τ hσ'l hσ'r
    have ht : (0:ℝ) < 1 + τ^2 := by positivity
    have habs : 1 + |τ| ≤ 2*(1+τ^2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
            * logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        = ‖mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ ^ 2
            * ‖logDeriv Gammaℝ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (C₀/(1+τ^2))^2 * (C₁*(1+|τ|)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hmw 2) hgr (norm_nonneg _)
            (by positivity)
      _ ≤ (2*C₀^2*C₁)/(1+τ^2) := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
          have hkey : C₀^2 * (C₁*(1+|τ|)) ≤ C₀^2 * C₁ * (2*(1+τ^2)) := by
            have := mul_le_mul_of_nonneg_left habs (mul_nonneg (sq_nonneg C₀) hC₁0.le)
            nlinarith [this]
          have hkey2 := mul_le_mul_of_nonneg_right hkey ht.le
          nlinarith [hkey2]
  -- the line shift Re = 1/2 ↔ Re = 1+ε
  have hshift : (∫ τ:ℝ, (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) :=
    lineShift_of_differentiable (fun z => (mellinWindow g z)^2 * logDeriv Gammaℝ z)
      (1/2) (1+ε) (by linarith) hd ⟨2*C₀^2*C₁, hdecF⟩
  -- archLine is the right-line integral of the squared window against logDeriv Γℝ
  have harch : archLine g ε
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * logDeriv Gammaℝ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by
    unfold archLine
    simp only [← hcast]
    congr 1
    funext τ
    rw [zeroTransform_sq x g hg]
  rw [harch, ← hshift]
  -- fold the critical line onto the half-line through the conjugation symmetry
  set H : ℝ → ℂ := fun τ => (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
      * logDeriv Gammaℝ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) with hHdef
  have hline2 : Continuous (fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by fun_prop
  have hHcont : Continuous H := by
    rw [hHdef]
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hFat : ContinuousAt (fun z => (mellinWindow g z)^2 * logDeriv Gammaℝ z)
        ((fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) τ) := by
      refine (hd _ ?_).continuousAt
      have : ((((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = (1/2:ℝ) := by simp
      rw [this]
      exact Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩
    exact ContinuousAt.comp (f := fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      hFat hline2.continuousAt
  have hHbd : ∀ τ : ℝ, ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := by
    intro τ
    simp only [hHdef]
    exact hdecF (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) τ
  have hHint : Integrable H := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := hHbd τ
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  have hHnegcont : Continuous (fun τ : ℝ => H (-τ)) := hHcont.comp continuous_neg
  have hHnegint : Integrable (fun τ : ℝ => H (-τ)) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHnegcont.aestronglyMeasurable ?_
    filter_upwards with τ
    have h := hHbd (-τ)
    rw [show (1 + (-τ)^2 : ℝ) = 1 + τ^2 by ring] at h
    calc ‖H (-τ)‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := h
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  -- the pointwise pairing: H(−τ) + H(τ) = ĝ(τ)²·k(τ), via the conjugation symmetry
  have hHadd : ∀ τ : ℝ, H (-τ) + H τ
      = ((cosTransform g τ^2 * archKernel τ : ℝ):ℂ) := by
    intro τ
    simp only [hHdef]
    rw [hhalf]
    have hzre : (0:ℝ) < ((1/2:ℂ)+(τ:ℂ)*Complex.I).re := by
      simp
    have hzconj := logDeriv_Gammaℝ_conj (s := (1/2:ℂ)+(τ:ℂ)*Complex.I) hzre
    have hconj_pt : (starRingEnd ℂ) ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (1/2:ℂ)+((-τ:ℝ):ℂ)*Complex.I := by
      rw [map_add, map_mul, Complex.conj_I,
        show (starRingEnd ℂ) ((1/2:ℂ)) = (1/2:ℂ) from by
          rw [← hhalf, Complex.conj_ofReal],
        Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj_pt] at hzconj
    rw [mellinWindow_critical x g hg (-τ), mellinWindow_critical x g hg τ,
      cosTransform_even g τ, hzconj]
    rw [show (((cosTransform g τ:ℝ):ℂ))^2
          * (starRingEnd ℂ) (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I))
        + (((cosTransform g τ:ℝ):ℂ))^2 * logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (((cosTransform g τ:ℝ):ℂ))^2 * (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
            + (starRingEnd ℂ) (logDeriv Gammaℝ ((1/2:ℂ)+(τ:ℂ)*Complex.I))) from by ring,
      Complex.add_conj, RiemannHypothesis.ArchWeld.archKernel_eq_two_re_logDeriv_Gammaℝ τ]
    push_cast
    ring
  -- assemble: split at 0, reflect the left half, pair, and cast
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hHint.integrableOn hHint.integrableOn
  have hrefl : (∫ τ in Set.Iic (0:ℝ), H τ) = ∫ τ in Set.Ioi (0:ℝ), H (-τ) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y => H (-y))
    simp only [neg_neg, neg_zero] at h
    exact h
  calc (∫ τ:ℝ, H τ)
      = (∫ τ in Set.Iic (0:ℝ), H τ) + ∫ τ in Set.Ioi (0:ℝ), H τ := hsplit.symm
    _ = (∫ τ in Set.Ioi (0:ℝ), H (-τ)) + ∫ τ in Set.Ioi (0:ℝ), H τ := by rw [hrefl]
    _ = ∫ τ in Set.Ioi (0:ℝ), (H (-τ) + H τ) :=
        (MeasureTheory.integral_add hHnegint.integrableOn hHint.integrableOn).symm
    _ = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ^2 * archKernel τ : ℝ):ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hHadd τ)
    _ = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ : ℝ):ℂ) :=
        integral_ofReal

/-! ## Summability -/

/-- **Complex summability of the weighted zero transforms.**  Same dyadic-mass
bucket argument as `Hadamard.xiZeros_summable_divisor_inv_sq` /
`ZeroSideSwap.xiZeros_summable_divisor_log_inv_sq`, with the bounded transform
`‖zeroTransform g ρ‖` (window decay) in place of `1/‖ρ‖²`. -/
lemma zeroSum_summable_complex (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros => (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val) := by
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hgW : IsWindow (x ^ 2) (autocorr g) := autocorr_isWindow x hx g hg
  obtain ⟨C, hC⟩ := mellinWindow_decay_uniform (x ^ 2) hx2 (autocorr g) hgW 0 1
  have hbound : ∀ ρ : XiZeros, ‖zeroTransform g ρ.val‖ ≤ C / ‖ρ.val‖ ^ 2 := by
    intro ρ
    obtain ⟨_, hre0, hre1⟩ := (xi_zero_iff ρ.val).mp ρ.property
    have hmem : ρ.val.re ∈ Set.Icc (0:ℝ) 1 := ⟨hre0.le, hre1.le⟩
    have hz : (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I = ρ.val := Complex.re_add_im ρ.val
    have hstep := hC ρ.val.re hmem ρ.val.im
    rw [hz] at hstep
    have hCnn : 0 ≤ C := by
      have hnonneg : 0 ≤ C / (1 + ρ.val.im ^ 2) := le_trans (norm_nonneg _) hstep
      have hpos : (0:ℝ) < 1 + ρ.val.im ^ 2 := by positivity
      by_contra hneg
      push_neg at hneg
      exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg hpos))
    have hnormsq : ‖ρ.val‖ ^ 2 = ρ.val.re ^ 2 + ρ.val.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_re ρ.val
      linarith
    have hre_sq_le : ρ.val.re ^ 2 ≤ 1 := by nlinarith [hre0, hre1]
    have hle : ‖ρ.val‖ ^ 2 ≤ 1 + ρ.val.im ^ 2 := by rw [hnormsq]; linarith
    have hρ_ne : ρ.val ≠ 0 := by
      intro h0
      rw [h0] at hre0
      simp at hre0
    have hnormpos : (0:ℝ) < ‖ρ.val‖ := norm_pos_iff.mpr hρ_ne
    have hposρ : (0:ℝ) < ‖ρ.val‖ ^ 2 := pow_pos hnormpos 2
    calc ‖zeroTransform g ρ.val‖ = ‖mellinWindow (autocorr g) ρ.val‖ := by
          rw [mellinWindow_autocorr_eq]
      _ ≤ C / (1 + ρ.val.im ^ 2) := hstep
      _ ≤ C / ‖ρ.val‖ ^ 2 := div_le_div_of_nonneg_left hCnn hposρ hle
  have hnormle : ∀ ρ : XiZeros, ‖(xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val‖
      ≤ C * ((xiDivisor ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by
    intro ρ
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (xiDivisor_nonneg ρ.val)]
    calc (xiDivisor ρ.val:ℝ) * ‖zeroTransform g ρ.val‖
        ≤ (xiDivisor ρ.val:ℝ) * (C / ‖ρ.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ρ) (xiDivisor_nonneg ρ.val)
      _ = C * ((xiDivisor ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by ring
  exact Summable.of_norm_bounded (xiZeros_summable_divisor_inv_sq.mul_left C) hnormle

/-- **Real summability** — the frozen target's first conjunct.  PROVED: the real
part of the complex summand, via `Complex.reCLM`. -/
lemma zeroSum_summable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros => (xiDivisor ρ.val:ℝ) * (zeroTransform g ρ.val).re) := by
  have h := (zeroSum_summable_complex x hx g hg).map Complex.reCLM.toAddMonoidHom
    Complex.reCLM.continuous
  refine h.congr (fun ρ => ?_)
  simp [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]

/-! ## (D): the composition — PROVED from the legs -/

/-- **(D) value identity** — `((weilForm x g : ℝ) : ℂ) = Σ_ρ m_ρ·zeroTransform g ρ`.
PROVED: `(1/π)·(A) = weilForm` (the arch weld + `2π M₀² ↦ 2 M₀²`, `2π primeComb ↦
2 primeComb`) and `(1/π)·driver = Σ` (B+C), so both sides multiply `π` to the same
driver; cancel `π`. -/
lemma weilForm_eq_zeroSum_complex (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε)
    (hΛ : ∀ τ : ℝ, completedRiemannZeta ((1+ε:ℂ)+(τ:ℂ)*Complex.I) ≠ 0) :
    ((weilForm x g : ℝ):ℂ)
      = ∑' ρ : XiZeros, (xiDivisor ρ.val:ℂ) * zeroTransform g ρ.val := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA := driver_eq_rightLine x hx g hg ε hε hΛ
  have hB := driver_eq_piZeroSum x hx g hg ε hε
  have harch := archLine_eq_archBlock x hx g hg ε hε
  have hw : weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
      - 2 * primeComb x g := rfl
  have key : (Real.pi:ℂ) * ((weilForm x g : ℝ):ℂ) = driver g (1+ε) := by
    rw [hA, harch, hw]; push_cast; field_simp
  rw [hB] at key
  exact (mul_left_cancel₀ hπ key)

/-- **THE RETIREMENT TARGET — proved modulo the five named legs.**  Byte-identical
to `ExplicitFormula.lean:28`.  Real summability from `zeroSum_summable`; the value
from `weilForm_eq_zeroSum_complex` at `ε = 1` (`completedRiemannZeta ≠ 0` on
`Re = 2` by `PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re`), taking real
parts through the complex tsum. -/
theorem explicit_formula_windows_weighted :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      Summable (fun ρ : XiZeros =>
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
      weilForm x g = ∑' ρ : XiZeros,
        (xiDivisor ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  intro x hx g hg
  refine ⟨zeroSum_summable x hx g hg, ?_⟩
  have hΛ : ∀ τ : ℝ, completedRiemannZeta ((1+(1:ℝ):ℂ)+(τ:ℂ)*Complex.I) ≠ 0 := by
    intro τ
    apply RiemannHypothesis.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re
    simp
  have hval := weilForm_eq_zeroSum_complex x hx g hg 1 one_pos hΛ
  have hre := congrArg Complex.re hval
  rw [Complex.ofReal_re, Complex.re_tsum (zeroSum_summable_complex x hx g hg)] at hre
  rw [hre]
  apply tsum_congr
  intro ρ
  rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

end RiemannHypothesis.Assembly
