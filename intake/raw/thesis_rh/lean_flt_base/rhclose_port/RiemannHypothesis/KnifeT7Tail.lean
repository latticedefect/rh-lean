/-
# KnifeT7Tail — the far-tail bound (Stage T7 of the domination knife)

Rebuild-rule search (SHOWN, per CLAUDE.md's "search sphere packing first" rule,
transposed to this tree's OWN corpus — the project's `RiemannHypothesis/`
library is itself the reduction this file stands on, per `PROOF_SKETCH.md` and
`LIBRARY_MAP.md` read in full at session start): this file stands on
`RiemannHypothesis/KnifeT2.lean`'s `cutoff_error_height_decay_rate` (the T2R
rate, sealed 2026-07-11 — the cutoff leg's `1/(1+γ'²)`-decaying bound, prefactor
and support-restricted tail integral both EXPLICIT), `RiemannHypothesis/
KnifeConstruction.lean`'s `mellinWindow_cosGaussWin_norm_le` (the closed
Gaussian-cosine transform bound), `xiZero_shift_sq_lt_quarter` (the strip cap
`(ρ.re−½)² < ¼` for every zero of ξ), and `zeroTransform_detunedWindow_re_abs_le`
(the `zeroTransform = mellinWindow²` split, `|Re(zT)| ≤ ‖mellinWindow‖²`).
`RiemannHypothesis/Hadamard.lean`'s `xiZeros_summable_divisor_inv_sq`
(`Σ' m_ρ/‖ρ‖² < ∞`) supplies the summability weight. `card_xiZeros_le` and
`xiZeros_tail_sum_le` (also read in full, per the task's read list) were
considered as an alternative finite-band/asymptotic-tail split, but the
construction below composes more directly through
`xiZeros_summable_divisor_inv_sq` alone — no further near/far split is needed
once the Gaussian leg is converted to a genuine `1/‖ρ‖²`-comparable envelope
(Stage 1 below), so those two lemmas are NOT used in the final assembly; this
is recorded honestly rather than forcing an unneeded second route.

## The construction

`zeroTransform g ρ = (mellinWindow g ρ)²` (`ExplicitFormulaWindows.
zeroTransform_sq`, packaged here as `zeroTransform_detunedWindow_re_abs_le`),
so `|Re(zeroTransform g ρ)| ≤ ‖mellinWindow g ρ‖²`. Writing
`mellinWindow g ρ = mellinWindow (cosGaussWin a μ) ρ + (cutoff error)` (the
SAME split `KnifeT2.lean`'s `detunedWindow_cosGaussWin_diff_eq` is built on),
the triangle inequality plus `(x+y)² ≤ 2x²+2y²` gives, at EVERY ρ with
`ρ.re ∈ [0,1]` (true for every zero of ξ, `xiZero_shift_sq_lt_quarter`):

  |Re(zeroTransform g ρ)| ≤ 2·‖mellinWindow(cosGaussWin a μ) ρ‖² + 2·‖cutoff‖²

The CUTOFF leg is already `1/(1+γ'²)`-decaying (T2R, unconditionally — no far
hypothesis needed there). The GAUSSIAN leg needs two ingredients on the
R-FAR zeros (`R < |γ'−μ|` AND `R < |γ'+μ|`, i.e. R-far from BOTH resonances):
(a) the CRUDE cap — both exponentials of `mellinWindow_cosGaussWin_norm_le`'s
closed form are `≤ exp((¼−R²)/(4a))` since `(γ'∓μ)² > R²`; (b) an
UNCONDITIONAL `1/(1+γ'²)`-decaying envelope, from the elementary real-analysis
fact that a Gaussian eventually dominates any fixed polynomial
(`exp_neg_shift_sq_mul_le`, Stage 1 — self-contained, no corpus dependency
beyond `Real.add_one_le_exp`). Multiplying (a) and (b) (both valid upper
bounds on the SAME nonnegative quantity, so their product bounds its square)
gives an R-DEPENDENT prefactor times a `1/(1+γ'²)`-decaying tail, matching the
cutoff leg's shape; both then compare against `xiDivisor(ρ)/‖ρ‖²`
(`xiZero_norm_sq_le_one_add_im_sq`, from the strip cap) and sum via
`xiZeros_summable_divisor_inv_sq`.

## Rules honoured

One new file, self-contained; no axioms, no `native_decide`; every private
helper is elementary (algebra/calculus, `nlinarith`-closable) or a direct
citation of an already-sealed public theorem from `KnifeT2`/`KnifeConstruction`/
`Hadamard`. `KnifeT34.lean`, `KnifeT2.lean`, `KnifeConstruction.lean`,
`XiConj.lean`, `Hadamard.lean` are untouched (read-only).
-/
import RiemannHypothesis.KnifeT2
import RiemannHypothesis.Hadamard

namespace RiemannHypothesis.KnifeT7Tail

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi

/-! ## Stage 1 — elementary real analysis: a Gaussian dominates any fixed
quadratic, uniformly, with an EXPLICIT constant. Self-contained: only
`Real.add_one_le_exp` (the exponential's tangent-line-at-0 bound) and the
elementary quadratic-domination inequality `1+t² ≤ 2(1+μ²)(1+(t−μ)²)`
(from `(t−μ)+μ` expanded via `(x+y)² ≤ 2x²+2y²`, i.e. `sq_nonneg (t−2μ)`). -/

private lemma exp_neg_shift_sq_mul_le (c μ t : ℝ) (hc : 0 < c) :
    (1 + t ^ 2) * Real.exp (-c * (t - μ) ^ 2) ≤ 2 * (1 + μ ^ 2) * (1 / c + 1) := by
  set s : ℝ := (t - μ) ^ 2 with hsdef
  have hsnn : (0 : ℝ) ≤ s := sq_nonneg _
  have hkey : (1 + t ^ 2 : ℝ) ≤ 2 * (1 + μ ^ 2) * (1 + s) := by
    rw [hsdef]
    nlinarith [sq_nonneg (t - 2 * μ), sq_nonneg μ, mul_nonneg (sq_nonneg μ) (sq_nonneg (t - μ))]
  have hexp1 : c * s + 1 ≤ Real.exp (c * s) := by
    have h := Real.add_one_le_exp (c * s); linarith
  have hcs1 : (0 : ℝ) < 1 + c * s := by positivity
  have hexple : Real.exp (-(c * s)) ≤ 1 / (1 + c * s) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hcs1 (by linarith [hexp1])
  have heqarg : -c * (t - μ) ^ 2 = -(c * s) := by rw [hsdef]; ring
  have hratio : (1 + s) / (1 + c * s) ≤ 1 / c + 1 := by
    have heq : (1 : ℝ) / c + 1 = (1 + c) / c := by field_simp
    rw [heq, div_le_div_iff₀ hcs1 hc]
    nlinarith [mul_nonneg (mul_nonneg hc.le hc.le) hsnn]
  calc (1 + t ^ 2) * Real.exp (-c * (t - μ) ^ 2)
      ≤ (2 * (1 + μ ^ 2) * (1 + s)) * Real.exp (-c * (t - μ) ^ 2) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = (2 * (1 + μ ^ 2) * (1 + s)) * Real.exp (-(c * s)) := by rw [heqarg]
    _ ≤ (2 * (1 + μ ^ 2) * (1 + s)) * (1 / (1 + c * s)) :=
        mul_le_mul_of_nonneg_left hexple (by positivity)
    _ = (2 * (1 + μ ^ 2)) * ((1 + s) / (1 + c * s)) := by ring
    _ ≤ (2 * (1 + μ ^ 2)) * (1 / c + 1) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 2 * (1 + μ ^ 2) * (1 / c + 1) := by ring

/-! ## Stage 2 — the strip membership and the norm comparison for `XiZeros` -/

/-- Every zero of ξ has real part strictly in `(0,1)` (the strip cap,
`xiZero_shift_sq_lt_quarter` expanded). -/
private lemma xiZero_re_bounds (ρ' : XiZeros) : 0 < ρ'.val.re ∧ ρ'.val.re < 1 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have h2 : |ρ'.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h1 (by norm_num)
  rw [abs_lt] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma xiZero_re_mem_Icc (ρ' : XiZeros) : ρ'.val.re ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := xiZero_re_bounds ρ'
  exact ⟨h1.le, h2.le⟩

private lemma xiZero_re_sq_le_one (ρ' : XiZeros) : ρ'.val.re ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := xiZero_re_bounds ρ'
  nlinarith [h1, h2]

private lemma xiZero_norm_sq_eq (ρ' : XiZeros) :
    ‖ρ'.val‖ ^ 2 = ρ'.val.re ^ 2 + ρ'.val.im ^ 2 := by
  have h := Complex.sq_norm_sub_sq_im ρ'.val
  linarith [h]

/-- The strip cap turns into a norm comparison: `‖ρ‖² ≤ 1+γ'²` for every zero
of ξ — this is what converts `1/(1+γ'²)`-decaying bounds into
`xiZeros_summable_divisor_inv_sq`-comparable ones. -/
private lemma xiZero_norm_sq_le_one_add_im_sq (ρ' : XiZeros) :
    ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := by
  rw [xiZero_norm_sq_eq]; linarith [xiZero_re_sq_le_one ρ']

private lemma xiZero_norm_sq_pos (ρ' : XiZeros) : 0 < ‖ρ'.val‖ ^ 2 := by
  have h1 := (xiZero_re_bounds ρ').1
  rw [xiZero_norm_sq_eq]
  nlinarith [sq_nonneg ρ'.val.im, sq_nonneg ρ'.val.re]

private lemma xiZero_inv_one_add_im_sq_le_inv_norm_sq (ρ' : XiZeros) :
    1 / (1 + ρ'.val.im ^ 2) ≤ 1 / ‖ρ'.val‖ ^ 2 :=
  one_div_le_one_div_of_le (xiZero_norm_sq_pos ρ') (xiZero_norm_sq_le_one_add_im_sq ρ')

/-! ## Stage 3 — the Gaussian leg: the crude R-far cap and the unconditional
`1/(1+γ'²)` envelope, on `mellinWindow (cosGaussWin a μ)` -/

/-- The CRUDE cap: on an R-far zero (`R < |γ'∓μ|`, both signs), both
exponentials of `mellinWindow_cosGaussWin_norm_le`'s closed form are
`≤ exp((¼−R²)/(4a))` — the strip cap replaces `(ρ.re−½)²` by `¼`, and the
R-far hypothesis replaces `(γ'∓μ)²` by its lower bound `R²`. -/
private lemma gaussianLeg_crude_le (a μ R : ℝ) (ha : 0 < a) (hR : 0 ≤ R) (ρ' : XiZeros)
    (hR1 : R < |ρ'.val.im - μ|) (hR2 : R < |ρ'.val.im + μ|) :
    ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
      ≤ Real.sqrt (Real.pi / a) * 2 * Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
  have hbase := mellinWindow_cosGaussWin_norm_le a ha μ ρ'.val
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have hR1sq : R ^ 2 < (ρ'.val.im - μ) ^ 2 := by
    have h1 : R ^ 2 < |ρ'.val.im - μ| ^ 2 := by
      apply pow_lt_pow_left₀ hR1 hR (by norm_num)
    rwa [sq_abs] at h1
  have hR2sq : R ^ 2 < (ρ'.val.im + μ) ^ 2 := by
    have h1 : R ^ 2 < |ρ'.val.im + μ| ^ 2 := by
      apply pow_lt_pow_left₀ hR2 hR (by norm_num)
    rwa [sq_abs] at h1
  have he1 : Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
      ≤ Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    · linarith [hstrip, hR2sq]
  have he2 : Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))
      ≤ Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    · linarith [hstrip, hR1sq]
  calc ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
      ≤ Real.sqrt (Real.pi / a) *
          (Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
            + Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))) := hbase
    _ ≤ Real.sqrt (Real.pi / a) *
          (Real.exp ((1 / 4 - R ^ 2) / (4 * a)) + Real.exp ((1 / 4 - R ^ 2) / (4 * a))) :=
        mul_le_mul_of_nonneg_left (add_le_add he1 he2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.pi / a) * 2 * Real.exp ((1 / 4 - R ^ 2) / (4 * a)) := by ring

/-- The UNCONDITIONAL `1/(1+γ'²)`-decaying envelope (no far hypothesis): from
`exp_neg_shift_sq_mul_le` with `c = 1/(4a)`, applied to both `±μ` shifts. -/
private lemma gaussianLeg_decay_le (a μ : ℝ) (ha : 0 < a) (ρ' : XiZeros) :
    ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
      ≤ (4 * Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * (1 + μ ^ 2) * (4 * a + 1))
          / (1 + ρ'.val.im ^ 2) := by
  have hbase := mellinWindow_cosGaussWin_norm_le a ha μ ρ'.val
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have haNe : a ≠ 0 := ha.ne'
  have hc : (0 : ℝ) < 1 / (4 * a) := by positivity
  have hd1 := exp_neg_shift_sq_mul_le (1 / (4 * a)) (-μ) ρ'.val.im hc
  have hd2 := exp_neg_shift_sq_mul_le (1 / (4 * a)) μ ρ'.val.im hc
  have hrw1 : ρ'.val.im - -μ = ρ'.val.im + μ := by ring
  have hrw2 : (1 / (1 / (4 * a)) : ℝ) + 1 = 4 * a + 1 := by field_simp
  rw [hrw1] at hd1
  rw [hrw2] at hd1 hd2
  have hden : (0 : ℝ) < 1 + ρ'.val.im ^ 2 := by positivity
  have hle0 : ((ρ'.val.re - 1 / 2) ^ 2 - 1 / 4) / (4 * a) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith [hstrip]
  have hDbound : Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - 1 / 4) / (4 * a)) ≤ 1 := by
    calc Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - 1 / 4) / (4 * a)) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr hle0
      _ = 1 := Real.exp_zero
  have hEbound1 : Real.exp (-(1 / (4 * a)) * (ρ'.val.im + μ) ^ 2)
      ≤ (2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2) := by
    rw [le_div_iff₀ hden]; nlinarith [hd1]
  have hEbound2 : Real.exp (-(1 / (4 * a)) * (ρ'.val.im - μ) ^ 2)
      ≤ (2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2) := by
    rw [le_div_iff₀ hden]; nlinarith [hd2]
  have he1 : Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
      ≤ Real.exp (1 / (16 * a)) * (2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2) := by
    have hsplit : ((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a)
        = 1 / (16 * a)
          + (-(1 / (4 * a)) * (ρ'.val.im + μ) ^ 2 + ((ρ'.val.re - 1/2)^2 - 1/4) / (4*a)) := by
      field_simp; ring
    calc Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
        = Real.exp (1 / (16 * a)) * Real.exp (-(1 / (4 * a)) * (ρ'.val.im + μ) ^ 2)
            * Real.exp (((ρ'.val.re - 1/2)^2 - 1/4) / (4*a)) := by
          rw [hsplit, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (1 / (16 * a))
            * ((2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2)) * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hEbound1 (Real.exp_pos _).le) hDbound
            (Real.exp_pos _).le (by positivity)
      _ = Real.exp (1 / (16 * a)) * (2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2) := by
          ring
  have he2 : Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))
      ≤ Real.exp (1 / (16 * a)) * (2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2) := by
    have hsplit : ((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a)
        = 1 / (16 * a)
          + (-(1 / (4 * a)) * (ρ'.val.im - μ) ^ 2 + ((ρ'.val.re - 1/2)^2 - 1/4) / (4*a)) := by
      field_simp; ring
    calc Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))
        = Real.exp (1 / (16 * a)) * Real.exp (-(1 / (4 * a)) * (ρ'.val.im - μ) ^ 2)
            * Real.exp (((ρ'.val.re - 1/2)^2 - 1/4) / (4*a)) := by
          rw [hsplit, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (1 / (16 * a))
            * ((2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2)) * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hEbound2 (Real.exp_pos _).le) hDbound
            (Real.exp_pos _).le (by positivity)
      _ = Real.exp (1 / (16 * a)) * (2 * (1 + μ ^ 2) * (4 * a + 1)) / (1 + ρ'.val.im ^ 2) := by
          ring
  calc ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
      ≤ Real.sqrt (Real.pi / a) *
          (Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
            + Real.exp (((ρ'.val.re - 1 / 2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))) := hbase
    _ ≤ Real.sqrt (Real.pi / a) *
          ((Real.exp (1 / (16 * a)) * (2 * (1 + μ ^ 2) * (4 * a + 1))) / (1 + ρ'.val.im ^ 2)
            + (Real.exp (1 / (16 * a)) * (2 * (1 + μ ^ 2) * (4 * a + 1))) / (1 + ρ'.val.im ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add he1 he2) (Real.sqrt_nonneg _)
    _ = (4 * Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * (1 + μ ^ 2) * (4 * a + 1))
          / (1 + ρ'.val.im ^ 2) := by ring

/-! ## Stage 4 — assembly: the far-tail bound -/

set_option maxHeartbeats 1000000 in
/-- **The far-tail bound (Stage T7).** For fixed `(a, μ, x)` and any
height-band radius `R > 0`, the divisor-weighted `|Re(zeroTransform)|` sum
over zeros of ξ that are R-far from BOTH resonances `±μ` is bounded by an
EXPLICIT function of `(a, μ, x, R)` (plus the two abstractly-bounded bump
derivative sup-norms `M1, M2` inherited unavoidably from `KnifeT2.
cutoff_error_height_decay_rate`'s own existential — their formula-role stays
fully VISIBLE in the bound, not folded behind a fresh existential):
`2·[Gaussian-leg constant] + 2·[T2R cutoff-leg constant]²`, both multiplied
against the SAME fixed total `Σ' m_ρ/‖ρ‖²`
(`Hadamard.xiZeros_summable_divisor_inv_sq`). The Gaussian-leg constant is
the product of the CRUDE R-far cap (`gaussianLeg_crude_le`,
`exp((¼−R²)/(4a))`-shaped, shrinking as `R → ∞`) and the UNCONDITIONAL
`1/(1+γ'²)`-envelope's own prefactor (`gaussianLeg_decay_le`); the cutoff-leg
constant is T2R's own rate (`cutoff_error_height_decay_rate`), squared. -/
theorem farTail_zeroTransform_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (R : ℝ) (hR : 0 < R) :
    ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ w, |deriv (Payment.mirrorBump x hx) w| ≤ M1) ∧
      (∀ w, |deriv (deriv (Payment.mirrorBump x hx)) w| ≤ M2) ∧
      ∑' ρ : XiZeros,
          (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
              |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
            else 0)
        ≤ (2 * ((Real.sqrt (Real.pi / a) * 2 * Real.exp ((1 / 4 - R ^ 2) / (4 * a)))
              * (4 * Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * (1 + μ ^ 2)
                  * (4 * a + 1)))
            + 2 * (2 * Real.exp (1 / (8 * a))
                * (1 + ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1)
                    + 4 * a ^ 2))
                * (∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
                    (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2))) ^ 2)
          * (∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by
  obtain ⟨M1, M2, hM1, hM2, hM1b, hM2b, hT2R⟩ := KnifeT2.cutoff_error_height_decay_rate a μ x hx ha
  set CG : ℝ := (Real.sqrt (Real.pi / a) * 2 * Real.exp ((1 / 4 - R ^ 2) / (4 * a)))
      * (4 * Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * (1 + μ ^ 2) * (4 * a + 1))
    with hCGdef
  set CC : ℝ := 2 * Real.exp (1 / (8 * a))
      * (1 + ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1) + 4 * a ^ 2))
      * (∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
          (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2))
    with hCCdef
  refine ⟨M1, M2, hM1, hM2, hM1b, hM2b, ?_⟩
  have hCGnonneg : (0 : ℝ) ≤ CG := by rw [hCGdef]; positivity
  have hItailnonneg : (0 : ℝ) ≤ ∫ w in {w : ℝ | (Payment.mirrorBump x hx).rIn ≤ |w|},
      (1 + |w| + w ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
    apply setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
    intro w _; positivity
  have hCCnonneg : (0 : ℝ) ≤ CC := by
    rw [hCCdef]
    have h1 : (0 : ℝ) ≤ 1 + ((2 * a + μ ^ 2 + 2 * M1 * |μ| + M2) + (4 * a * |μ| + 4 * a * M1)
        + 4 * a ^ 2) := by positivity
    positivity
  set W : XiZeros → ℝ := fun ρ => (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2 with hWdef
  have hWnonneg : ∀ ρ : XiZeros, 0 ≤ W ρ := by
    intro ρ
    show (0 : ℝ) ≤ (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2
    exact div_nonneg (xiDivisor_nonneg ρ.val) (sq_nonneg _)
  have hWsummable : Summable W := xiZeros_summable_divisor_inv_sq
  set K : ℝ := 2 * CG + 2 * CC ^ 2 with hKdef
  have hKnonneg : (0 : ℝ) ≤ K := by rw [hKdef]; positivity
  set g : XiZeros → ℝ := fun ρ => K * W ρ with hgdef
  have hgsummable : Summable g := hWsummable.mul_left K
  have hpt : ∀ ρ : XiZeros,
      (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
          |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
        else 0) ≤ g ρ := by
    intro ρ
    by_cases hfar : R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ|
    · rw [if_pos hfar]
      obtain ⟨hR1, hR2⟩ := hfar
      have hre : ρ.val.re ∈ Set.Icc (0 : ℝ) 1 := xiZero_re_mem_Icc ρ
      have hzt := zeroTransform_detunedWindow_re_abs_le a μ x hx ha ρ.val
      have hNGcrude := gaussianLeg_crude_le a μ R ha hR.le ρ hR1 hR2
      have hNGdecay := gaussianLeg_decay_le a μ ha ρ
      have hNC := hT2R ρ.val hre
      have hNGnn : (0 : ℝ) ≤ ‖mellinWindow (cosGaussWin a μ) ρ.val‖ := norm_nonneg _
      have hNGcrudenn : (0:ℝ) ≤ Real.sqrt (Real.pi / a) * 2 * Real.exp ((1/4 - R^2)/(4*a)) := by
        positivity
      have hNGsq : ‖mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2 ≤ CG / (1 + ρ.val.im ^ 2) := by
        calc ‖mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2
            = ‖mellinWindow (cosGaussWin a μ) ρ.val‖
                * ‖mellinWindow (cosGaussWin a μ) ρ.val‖ := by ring
          _ ≤ (Real.sqrt (Real.pi / a) * 2 * Real.exp ((1/4 - R^2)/(4*a)))
                * ‖mellinWindow (cosGaussWin a μ) ρ.val‖ :=
              mul_le_mul_of_nonneg_right hNGcrude hNGnn
          _ ≤ (Real.sqrt (Real.pi / a) * 2 * Real.exp ((1/4 - R^2)/(4*a)))
                * ((4 * Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * (1 + μ ^ 2)
                    * (4 * a + 1)) / (1 + ρ.val.im ^ 2)) :=
              mul_le_mul_of_nonneg_left hNGdecay hNGcrudenn
          _ = CG / (1 + ρ.val.im ^ 2) := by rw [hCGdef]; ring
      have hNCnn : (0 : ℝ) ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ.val
          - mellinWindow (cosGaussWin a μ) ρ.val‖ := norm_nonneg _
      have hCCnn : (0:ℝ) ≤ CC / (1 + ρ.val.im ^ 2) := by
        apply div_nonneg hCCnonneg (by positivity)
      have hNCsq : ‖mellinWindow (detunedWindow a μ x hx) ρ.val
          - mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2 ≤ CC ^ 2 / (1 + ρ.val.im ^ 2) := by
        have h1 : ‖mellinWindow (detunedWindow a μ x hx) ρ.val
            - mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2 ≤ (CC / (1 + ρ.val.im ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hNCnn hNC 2
        have h2 : (CC / (1 + ρ.val.im ^ 2)) ^ 2 ≤ CC ^ 2 / (1 + ρ.val.im ^ 2) := by
          rw [div_pow]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [sq_nonneg ρ.val.im]
        linarith [h1, h2]
      have htri : ‖mellinWindow (detunedWindow a μ x hx) ρ.val‖
          ≤ ‖mellinWindow (cosGaussWin a μ) ρ.val‖
            + ‖mellinWindow (detunedWindow a μ x hx) ρ.val
                - mellinWindow (cosGaussWin a μ) ρ.val‖ := by
        have hsplit : mellinWindow (detunedWindow a μ x hx) ρ.val
            = mellinWindow (cosGaussWin a μ) ρ.val
              + (mellinWindow (detunedWindow a μ x hx) ρ.val
                  - mellinWindow (cosGaussWin a μ) ρ.val) := by ring
        calc ‖mellinWindow (detunedWindow a μ x hx) ρ.val‖
            = ‖mellinWindow (cosGaussWin a μ) ρ.val
                + (mellinWindow (detunedWindow a μ x hx) ρ.val
                    - mellinWindow (cosGaussWin a μ) ρ.val)‖ := by rw [← hsplit]
          _ ≤ _ := norm_add_le _ _
      have hsqtri : ‖mellinWindow (detunedWindow a μ x hx) ρ.val‖ ^ 2
          ≤ 2 * ‖mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2
            + 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ.val
                - mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2 := by
        have hnn : (0:ℝ) ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ.val‖ := norm_nonneg _
        have hnn2 : (0:ℝ) ≤ ‖mellinWindow (cosGaussWin a μ) ρ.val‖
            + ‖mellinWindow (detunedWindow a μ x hx) ρ.val
                - mellinWindow (cosGaussWin a μ) ρ.val‖ := by positivity
        have hstep := pow_le_pow_left₀ hnn htri 2
        nlinarith [hstep, sq_nonneg (‖mellinWindow (cosGaussWin a μ) ρ.val‖
          - ‖mellinWindow (detunedWindow a μ x hx) ρ.val
              - mellinWindow (cosGaussWin a μ) ρ.val‖)]
      have hfinal : |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
          ≤ (xiDivisor ρ.val : ℝ) * (K * (1 / (1 + ρ.val.im ^ 2))) := by
        have hxd0 : (0:ℝ) ≤ (xiDivisor ρ.val : ℝ) := xiDivisor_nonneg ρ.val
        rw [abs_mul, abs_of_nonneg hxd0]
        apply mul_le_mul_of_nonneg_left _ hxd0
        calc |(zeroTransform (detunedWindow a μ x hx) ρ.val).re|
            ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ.val‖ ^ 2 := hzt
          _ ≤ 2 * ‖mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2
                + 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ.val
                    - mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2 := hsqtri
          _ ≤ 2 * (CG / (1 + ρ.val.im ^ 2)) + 2 * (CC ^ 2 / (1 + ρ.val.im ^ 2)) :=
              add_le_add (by linarith [hNGsq]) (by linarith [hNCsq])
          _ = K * (1 / (1 + ρ.val.im ^ 2)) := by rw [hKdef]; ring
      have hxd0 : (0:ℝ) ≤ (xiDivisor ρ.val : ℝ) := xiDivisor_nonneg ρ.val
      have hidiv : (xiDivisor ρ.val : ℝ) * (1 / (1 + ρ.val.im ^ 2))
          ≤ (xiDivisor ρ.val : ℝ) * (1 / ‖ρ.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (xiZero_inv_one_add_im_sq_le_inv_norm_sq ρ) hxd0
      calc |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
          ≤ (xiDivisor ρ.val : ℝ) * (K * (1 / (1 + ρ.val.im ^ 2))) := hfinal
        _ = K * ((xiDivisor ρ.val : ℝ) * (1 / (1 + ρ.val.im ^ 2))) := by ring
        _ ≤ K * ((xiDivisor ρ.val : ℝ) * (1 / ‖ρ.val‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hidiv hKnonneg
        _ = g ρ := by rw [hgdef, hWdef]; ring
    · rw [if_neg hfar]
      rw [hgdef]
      exact mul_nonneg hKnonneg (hWnonneg ρ)
  have hlhs_nonneg : ∀ ρ : XiZeros, (0:ℝ) ≤
      (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
          |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
        else 0) := by
    intro ρ
    by_cases hfar : R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ|
    · rw [if_pos hfar]; exact abs_nonneg _
    · rw [if_neg hfar]
  have hlhs_summable : Summable (fun ρ : XiZeros =>
      if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
          |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
        else 0) :=
    Summable.of_nonneg_of_le hlhs_nonneg hpt hgsummable
  calc ∑' ρ : XiZeros,
        (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
            |(xiDivisor ρ.val : ℝ) * (zeroTransform (detunedWindow a μ x hx) ρ.val).re|
          else 0)
      ≤ ∑' ρ : XiZeros, g ρ := Summable.tsum_le_tsum hpt hlhs_summable hgsummable
    _ = K * ∑' ρ : XiZeros, W ρ := by rw [hgdef]; exact tsum_mul_left
    _ = (2 * CG + 2 * CC ^ 2) * (∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by
        rw [hKdef, hWdef]

end RiemannHypothesis.KnifeT7Tail
