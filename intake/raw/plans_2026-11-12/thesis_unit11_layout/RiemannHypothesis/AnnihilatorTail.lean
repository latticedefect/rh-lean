/-
# AnnihilatorTail — the polynomial-dressed far-tail bound (C1 of the annihilator campaign)

Rebuild-rule search (SHOWN, per CLAUDE.md's "search sphere packing first" rule,
transposed to this tree's OWN corpus, per `PROOF_SKETCH.md` and `LIBRARY_MAP.md`
read in full at session start): this file stands on `RiemannHypothesis/
Annihilator.lean`'s `annihilatorOp` / `isWindow_annihilatorOp` /
`mellinWindow_annihilatorOp` (Piece B, SEALED — the polynomial-multiplier
identity `mellinWindow (annihilatorOp rs g) ρ = Prs(ρ) · mellinWindow g ρ`,
`Prs(ρ) := (rs.map (fun r => ((ρ−½)² − r)·((ρ−½)² − r̄))).prod`), and on
`RiemannHypothesis/KnifeT7Tail.lean`'s far-tail template (`farTail_
zeroTransform_bound`, the two-leg Gaussian/cutoff split against
`Hadamard.xiZeros_summable_divisor_inv_sq`) — reproved here rather than
imported where the source lemmas are `private` (T7Tail's `exp_neg_shift_sq_
mul_le`, `xiZero_re_bounds`, `xiZero_norm_sq_le_one_add_im_sq` are file-local;
the PUBLIC lemmas actually reused are `KnifeConstruction.mellinWindow_
cosGaussWin_norm_le`, `KnifeConstruction.xiZero_shift_sq_lt_quarter`,
`KnifeConstruction.detunedWindow_isWindow`, `ExplicitFormulaWindows.
zeroTransform_sq`, `Hadamard.xiZeros_summable_divisor_inv_sq`,
`Hadamard.xiDivisor_nonneg`). No axioms beyond the tree's; no `native_decide`.

## The construction

**KEY STRUCTURE** (sorry-free): `annihilatorOp`'s multiplier theorem plus the
window-square identity give, at every ρ and for the DRESSED window
`annihilatorOp rs g`:
  `|Re(zeroTransform (annihilatorOp rs g) ρ)| ≤ ‖Prs(ρ)‖² · ‖mellinWindow g ρ‖²`
(`zeroTransform_annihilator_dressed_bound` below) — the same
`zeroTransform_sq` + `|Re(z²)| ≤ ‖z‖²` bridge KnifeConstruction's Phase 10 uses
for the undressed window, composed with the multiplier identity's norm.

**POLYNOMIAL BOUND** (sorry-free): each quartic root factor obeys
`‖((ρ−½)²−r)((ρ−½)²−r̄)‖ ≤ (‖ρ‖+1)⁴·(1+‖r‖)²` (triangle inequality twice,
`Complex.norm_conj` for the conjugate factor); the list product then obeys
`‖Prs(ρ)‖ ≤ Crs·(‖ρ‖+1)^(4·rs.length)`, `Crs := (rs.map (fun r ↦
(1+‖r‖)²)).prod` a FIXED constant (`annihilatorPoly_norm_le`, by induction on
`rs`) — the `(1+‖ρ‖)^(8·rs.length)` growth rate (after squaring) named in the
dispatch is exactly this bound's shape.

**ABSORPTION, the Gaussian leg** (sorry-free): the per-zero polynomial degree
is finite (`4·rs.length`) but the exponent `K` in the generalized elementary
lemma below is a FREE choice — picking `K := 2·rs.length + 1` makes the
Gaussian's `(1+γ'²)^(-2K)` decay beat the polynomial's `(1+γ'²)^(2·rs.length)`
growth (from the strip-cap norm bound `(‖ρ‖+1)² ≤ 4(1+γ'²)`) with TWO full
powers of `1/(1+γ'²)` to spare, so the product is `≤ C/(1+γ'²)`, matching
`Hadamard.xiZeros_summable_divisor_inv_sq`'s weight exactly. The elementary
engine (`pow_one_add_sq_mul_exp_le`) is T7Tail's `exp_neg_shift_sq_mul_le`
(k = 1 case) GENERALIZED to arbitrary power `k`, proved by splitting the rate
`c` into `k` equal pieces `c/k` and applying the `k = 1` bound `k` times via
`mul_pow` / `Real.exp_nat_mul` — the "iterate" route named in the dispatch.

**ABSORPTION, the cutoff leg — CLOSED (H2 of the domination_2026 retirement,
2026-07-11), via a NEW general engine, `RiemannHypothesis/KnifeT2Pow.lean`
(`mellinWindow_decay_uniform_pow`), rather than the "dress the amplitude"
route the original design note anticipated.** T2R's cutoff-error bound
(`KnifeT2.cutoff_error_height_decay_rate`) decays only like `1/(1+γ'²)`, ONE
power — not enough to absorb the annihilator polynomial's own
`(1+γ'²)^(2·rs.length)`-shaped growth once `rs` is nonempty, confirming the
design note's diagnosis. The ECONOMY route sidesteps it entirely: the target
statement is already an UNDRESSED difference `‖detuned − cosGauss‖²`
(`detunedWindow a μ x hx` IS a genuine window, `detunedWindow_isWindow` —
unlike T2R's non-compactly-supported `gTilde = cosGaussWin·(mirrorBump−1)`),
so `KnifeT2Pow.mellinWindow_decay_uniform_pow` gives `‖mellinWindow
(detunedWindow …) ρ‖` arbitrary polynomial height decay directly (an m-fold
generalization of `GuinandWeil`'s own `k=1` compact-support IBP template, NOT
a re-derivation of T2R's gTilde construction); the triangle-square split
`‖detuned−cosGauss‖² ≤ 2‖detuned‖²+2‖cosGauss‖²` then routes the polynomial's
`(1+γ'²)^(4n)` growth (`annihilatorPolyBound_sq_le`, Stage 5) against
`‖detuned‖²`'s `(1+γ'²)^(-(4n+2))` decay at `k := 2·rs.length+1` (matching the
dispatch's own "choose k := 2·rs.length+1" prediction) while the Gaussian leg
is reused verbatim from Stage 4.

## Rules honoured

One new file (`AnnihilatorTail.lean` itself) plus ONE further new helper file
(`KnifeT2Pow.lean`, the k-fold generalization, per the H2 dispatch's explicit
"work in AnnihilatorTail.lean and/or ONE new helper file" rule); no axioms;
no `native_decide`; every private helper is elementary (algebra/calculus
closable by `nlinarith`/`positivity`/`ring`) or a direct citation of an
already-sealed PUBLIC theorem from `Annihilator`/`KnifeConstruction`/
`ExplicitFormulaWindows`/`Hadamard`/`GuinandWeil`/`KnifeT2Pow`.
`Annihilator.lean`, `KnifeConstruction.lean`, `KnifeT2.lean`,
`KnifeT7Tail.lean`, `Hadamard.lean`, `GuinandWeil.lean` are untouched
(read-only). Zero sorries (`#print axioms` on both `annihilatorCutoffLeg_
bound` and `annihilatorFarTail_zeroTransform_bound` prints the pure trio:
`propext, Classical.choice, Quot.sound` — no `sorryAx`, no custom axioms).
-/
import RiemannHypothesis.Annihilator
import RiemannHypothesis.KnifeT7Tail
import RiemannHypothesis.KnifeT2Pow

namespace RiemannHypothesis.AnnihilatorTail

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi RiemannHypothesis.Annihilator

/-! ## Stage 0 — the polynomial dressing's crude norm bound -/

/-- The annihilator's multiplier polynomial, named (matches `Annihilator.
mellinWindow_annihilatorOp`'s RHS multiplier exactly, by `rfl`). -/
noncomputable def annihilatorPoly (rs : List ℂ) (ρ : ℂ) : ℂ :=
  (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod

theorem annihilatorPoly_apply (rs : List ℂ) (ρ : ℂ) :
    annihilatorPoly rs ρ
      = (rs.map (fun r => ((ρ - 1 / 2) ^ 2 - r)
          * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r))).prod := rfl

/-- The FIXED (ρ-independent) constant of the polynomial's crude norm bound:
the product of each root's own contribution `(1+‖r‖)²`. -/
noncomputable def annihilatorPolyBoundConst (rs : List ℂ) : ℝ :=
  (rs.map (fun r => (1 + ‖r‖) ^ 2)).prod

theorem annihilatorPolyBoundConst_nonneg (rs : List ℂ) : 0 ≤ annihilatorPolyBoundConst rs := by
  unfold annihilatorPolyBoundConst
  induction rs with
  | nil => simp
  | cons r rs ih => rw [List.map_cons, List.prod_cons]; positivity

/-- The crude norm bound: `Crs · (‖ρ‖+1)^(4·rs.length)`. -/
noncomputable def annihilatorPolyBound (rs : List ℂ) (ρ : ℂ) : ℝ :=
  annihilatorPolyBoundConst rs * (‖ρ‖ + 1) ^ (4 * rs.length)

theorem annihilatorPolyBound_nonneg (rs : List ℂ) (ρ : ℂ) : 0 ≤ annihilatorPolyBound rs ρ := by
  unfold annihilatorPolyBound
  have h1 := annihilatorPolyBoundConst_nonneg rs
  positivity

private lemma norm_ofReal_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

private lemma norm_shift_half_sq_le (ρ : ℂ) : ‖(ρ - 1 / 2) ^ 2‖ ≤ (‖ρ‖ + 1) ^ 2 := by
  have h1 : ‖ρ - 1 / 2‖ ≤ ‖ρ‖ + 1 / 2 := by
    calc ‖ρ - 1 / 2‖ ≤ ‖ρ‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ρ‖ + 1 / 2 := by rw [norm_ofReal_half]
  have h2 : ‖ρ - 1 / 2‖ ≤ ‖ρ‖ + 1 := by linarith
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

private lemma quadratic_root_factor_norm_le (r ρ : ℂ) :
    ‖(ρ - 1 / 2) ^ 2 - r‖ ≤ (‖ρ‖ + 1) ^ 2 * (1 + ‖r‖) := by
  have hbase : ‖(ρ - 1 / 2) ^ 2 - r‖ ≤ (‖ρ‖ + 1) ^ 2 + ‖r‖ :=
    le_trans (norm_sub_le _ _) (add_le_add (norm_shift_half_sq_le ρ) le_rfl)
  have h1 : (1 : ℝ) ≤ (‖ρ‖ + 1) ^ 2 := by nlinarith [norm_nonneg ρ]
  nlinarith [norm_nonneg r, h1, hbase]

private lemma quarticRootFactor_norm_le (r ρ : ℂ) :
    ‖((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)‖
      ≤ (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 := by
  rw [norm_mul]
  have h1 := quadratic_root_factor_norm_le r ρ
  have h2 := quadratic_root_factor_norm_le ((starRingEnd ℂ) r) ρ
  rw [Complex.norm_conj] at h2
  calc ‖(ρ - 1 / 2) ^ 2 - r‖ * ‖(ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r‖
      ≤ ((‖ρ‖ + 1) ^ 2 * (1 + ‖r‖)) * ((‖ρ‖ + 1) ^ 2 * (1 + ‖r‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 := by ring

/-- **The polynomial dressing's crude norm bound.** `‖Prs(ρ)‖ ≤ Crs·(‖ρ‖+1)^(4n)`,
by induction on the root list (each `cons` step multiplies the bound by one
quartic factor's own `quarticRootFactor_norm_le`). -/
theorem annihilatorPoly_norm_le (rs : List ℂ) (ρ : ℂ) :
    ‖annihilatorPoly rs ρ‖ ≤ annihilatorPolyBound rs ρ := by
  induction rs with
  | nil =>
    simp [annihilatorPoly_apply, annihilatorPolyBound, annihilatorPolyBoundConst]
  | cons r rs ih =>
    have hcons : annihilatorPoly (r :: rs) ρ
        = ((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r) * annihilatorPoly rs ρ := by
      rw [annihilatorPoly_apply, annihilatorPoly_apply, List.map_cons, List.prod_cons]
    have hbound : annihilatorPolyBound (r :: rs) ρ
        = (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 * annihilatorPolyBound rs ρ := by
      unfold annihilatorPolyBound annihilatorPolyBoundConst
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hlen : 4 * (rs.length + 1) = 4 * rs.length + 4 := by ring
      rw [hlen, pow_add]
      ring
    rw [hcons, hbound, norm_mul]
    have hstep := quarticRootFactor_norm_le r ρ
    calc ‖((ρ - 1 / 2) ^ 2 - r) * ((ρ - 1 / 2) ^ 2 - (starRingEnd ℂ) r)‖ * ‖annihilatorPoly rs ρ‖
        ≤ ((‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2) * annihilatorPolyBound rs ρ :=
          mul_le_mul hstep ih (norm_nonneg _) (by positivity)
      _ = (‖ρ‖ + 1) ^ 4 * (1 + ‖r‖) ^ 2 * annihilatorPolyBound rs ρ := by ring

/-! ## Stage 1 — the structural bridge: `zeroTransform` of the dressed window is
still a genuine square, and its norm is the polynomial times the undressed
window's norm (KEY STRUCTURE, sorry-free). -/

/-- Real part of a complex square is bounded by the square of the norm
(reproved: `KnifeConstruction.abs_re_sq_le_normSq` is `private` upstream). -/
private lemma abs_re_sq_le_normSq (z : ℂ) : |(z ^ 2).re| ≤ ‖z‖ ^ 2 := by
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, pow_two, Complex.mul_re]; ring
  have hnormsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    have := Complex.sq_norm_sub_sq_re z; linarith
  rw [hre, abs_le]
  constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- **The dressed structural bridge**: for ANY window `g` and ANY root list
`rs`, `zeroTransform (annihilatorOp rs g)` at any `ρ` is still a genuine
square (`Annihilator.isWindow_annihilatorOp` + `zeroTransform_sq`), so its
real part is bounded by the dressed window's own transform norm squared. -/
theorem zeroTransform_annihilator_re_abs_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ : ℂ) :
    |(zeroTransform (annihilatorOp rs g) ρ).re| ≤ ‖mellinWindow (annihilatorOp rs g) ρ‖ ^ 2 := by
  rw [zeroTransform_sq x _ (isWindow_annihilatorOp hg rs) ρ]
  exact abs_re_sq_le_normSq _

/-- **The multiplier's norm identity**: `‖mellinWindow (annihilatorOp rs g) ρ‖
= ‖Prs(ρ)‖ · ‖mellinWindow g ρ‖ ≤ annihilatorPolyBound rs ρ · ‖mellinWindow g ρ‖`
(`Annihilator.mellinWindow_annihilatorOp` + Stage 0's polynomial bound). -/
theorem mellinWindow_annihilatorOp_norm_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ : ℂ) :
    ‖mellinWindow (annihilatorOp rs g) ρ‖ ≤ annihilatorPolyBound rs ρ * ‖mellinWindow g ρ‖ := by
  have heq : mellinWindow (annihilatorOp rs g) ρ = annihilatorPoly rs ρ * mellinWindow g ρ :=
    mellinWindow_annihilatorOp hg rs ρ
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_right (annihilatorPoly_norm_le rs ρ) (norm_nonneg _)

/-- **KEY STRUCTURE, assembled.** The dispatch's headline per-zero bound:
`|Re(zeroTransform (annihilatorOp rs g) ρ)| ≤ (annihilatorPolyBound rs ρ)² ·
‖mellinWindow g ρ‖²` — the polynomial's growth is now an explicit factor
multiplying the UNDRESSED window's own transform-norm bound, for ANY window. -/
theorem zeroTransform_annihilator_dressed_bound {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (rs : List ℂ) (ρ : ℂ) :
    |(zeroTransform (annihilatorOp rs g) ρ).re|
      ≤ (annihilatorPolyBound rs ρ) ^ 2 * ‖mellinWindow g ρ‖ ^ 2 := by
  calc |(zeroTransform (annihilatorOp rs g) ρ).re|
      ≤ ‖mellinWindow (annihilatorOp rs g) ρ‖ ^ 2 := zeroTransform_annihilator_re_abs_le hg rs ρ
    _ ≤ (annihilatorPolyBound rs ρ * ‖mellinWindow g ρ‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) (mellinWindow_annihilatorOp_norm_le hg rs ρ)
    _ = (annihilatorPolyBound rs ρ) ^ 2 * ‖mellinWindow g ρ‖ ^ 2 := by ring

/-! ## Stage 2 — the generalized elementary lemma: a Gaussian beats ANY fixed
polynomial degree, uniformly, with an EXPLICIT constant (the "iterate" route:
T7Tail's `k = 1` bound `exp_neg_shift_sq_mul_le`, generalized to power `k` by
splitting the rate `c` into `k` equal pieces and applying the base bound `k`
times). Self-contained: `Real.add_one_le_exp`, `Real.exp_nat_mul`, and the
elementary quadratic-domination inequality (same as T7Tail's Stage 1). -/

/-- The `k = 1` base case (reproved: T7Tail's `exp_neg_shift_sq_mul_le` is
`private` upstream). -/
private lemma base_gaussian_shift_bound (c μ t : ℝ) (hc : 0 < c) :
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

/-- **The generalized elementary lemma** (Stage 2's engine): `(1+t²)^k ·
exp(−c(t−μ)²) ≤ (2(1+μ²)(k/c+1))^k` for EVERY natural `k`, uniformly in `t`.
Proof: split `c = k·(c/k)` (trivial for `k = 0`; `Real.exp_nat_mul` +
`mul_pow` combine `k` applications of `base_gaussian_shift_bound` at the
reduced rate `c/k` for `k ≥ 1`). -/
theorem pow_one_add_sq_mul_exp_le (k : ℕ) (c μ t : ℝ) (hc : 0 < c) :
    (1 + t ^ 2) ^ k * Real.exp (-c * (t - μ) ^ 2) ≤ (2 * (1 + μ ^ 2) * ((k : ℝ) / c + 1)) ^ k := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - μ)])
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hck : (0 : ℝ) < c / (k : ℝ) := by positivity
    have hbase := base_gaussian_shift_bound (c / (k : ℝ)) μ t hck
    have hkne : (k : ℝ) ≠ 0 := hkR.ne'
    have hexp_eq : Real.exp (-c * (t - μ) ^ 2)
        = (Real.exp (-(c / (k : ℝ)) * (t - μ) ^ 2)) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have hbase' : (1 + t ^ 2) * Real.exp (-(c / (k : ℝ)) * (t - μ) ^ 2)
        ≤ 2 * (1 + μ ^ 2) * ((k : ℝ) / c + 1) := by
      have heqconst : (1 : ℝ) / (c / (k : ℝ)) + 1 = (k : ℝ) / c + 1 := by field_simp
      rwa [heqconst] at hbase
    calc (1 + t ^ 2) ^ k * Real.exp (-c * (t - μ) ^ 2)
        = (1 + t ^ 2) ^ k * (Real.exp (-(c / (k : ℝ)) * (t - μ) ^ 2)) ^ k := by rw [hexp_eq]
      _ = ((1 + t ^ 2) * Real.exp (-(c / (k : ℝ)) * (t - μ) ^ 2)) ^ k := by rw [mul_pow]
      _ ≤ (2 * (1 + μ ^ 2) * ((k : ℝ) / c + 1)) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase' k

/-! ## Stage 3 — the strip-cap norm comparisons for `XiZeros` (reproved: T7Tail's
`xiZero_re_bounds` / `xiZero_norm_sq_le_one_add_im_sq` are `private` upstream). -/

private lemma xiZero_re_bounds (ρ' : XiZeros) : 0 < ρ'.val.re ∧ ρ'.val.re < 1 := by
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have h1 : (ρ'.val.re - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hstrip]
  have h2 : |ρ'.val.re - 1 / 2| < 1 / 2 := abs_lt_of_sq_lt_sq h1 (by norm_num)
  rw [abs_lt] at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma xiZero_re_sq_le_one (ρ' : XiZeros) : ρ'.val.re ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := xiZero_re_bounds ρ'
  nlinarith

/-- The strip cap turns into a norm comparison: `‖ρ‖² ≤ 1+γ'²` for every zero
of ξ. -/
private lemma xiZero_norm_sq_le_one_add_im_sq (ρ' : XiZeros) :
    ‖ρ'.val‖ ^ 2 ≤ 1 + ρ'.val.im ^ 2 := by
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  have hre := xiZero_re_sq_le_one ρ'
  linarith [heq, hre]

/-- **The sqrt-free norm-squared bound**: `(‖ρ‖+1)² ≤ 4(1+γ'²)` for every zero
of ξ — via AM-GM (`2‖ρ‖ ≤ ‖ρ‖²+1`) against the strip-cap norm comparison, no
`Real.sqrt` needed. -/
private lemma xiZero_norm_add_one_sq_le (ρ' : XiZeros) :
    (‖ρ'.val‖ + 1) ^ 2 ≤ 4 * (1 + ρ'.val.im ^ 2) := by
  have hns := xiZero_norm_sq_le_one_add_im_sq ρ'
  nlinarith [sq_nonneg (‖ρ'.val‖ - 1), norm_nonneg ρ'.val, sq_nonneg ρ'.val.im]

/-! ## Stage 4 — the Gaussian leg: the dressed polynomial times the resonant
family's own transform norm, absorbed to `C/(1+γ'²)` by the generalized
elementary lemma (Stage 2), UNCONDITIONALLY (no R-far hypothesis needed: the
polynomial's finite degree `4·rs.length` is beaten by choosing the elementary
lemma's power `K := 2·rs.length + 1` large enough — TWO full powers of
`1/(1+γ'²)` to spare after the polynomial's own `(1+γ'²)^(2·rs.length)`
growth is subtracted). -/

/-- The Gaussian leg's explicit constant, `C_gauss(rs,a,μ)`. -/
noncomputable def gaussianLegConst (rs : List ℂ) (a μ : ℝ) : ℝ :=
  (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length) *
    (Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * 2 *
      (2 * (1 + μ ^ 2) * ((2 * (rs.length : ℝ) + 1) / (1 / (4 * a)) + 1))
        ^ (2 * rs.length + 1)) ^ 2

theorem gaussianLegConst_nonneg (rs : List ℂ) (a μ : ℝ) :
    0 ≤ gaussianLegConst rs a μ := by
  unfold gaussianLegConst
  have h1 := annihilatorPolyBoundConst_nonneg rs
  positivity

/-- **The Gaussian leg's per-zero bound**, sorry-free. -/
theorem gaussianLeg_dressed_bound_le (a μ : ℝ) (ha : 0 < a) (rs : List ℂ) (ρ' : XiZeros) :
    (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
      ≤ gaussianLegConst rs a μ / (1 + ρ'.val.im ^ 2) := by
  set n : ℕ := rs.length with hndef
  set K : ℕ := 2 * n + 1 with hKdef
  set c : ℝ := 1 / (4 * a) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  set Dk : ℝ := (2 * (1 + μ ^ 2) * ((K : ℝ) / c + 1)) ^ K with hDkdef
  set Dgauss : ℝ := Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * 2 * Dk with hDgaussdef
  have hCrsnn := annihilatorPolyBoundConst_nonneg rs
  have hDknn : (0:ℝ) ≤ Dk := by rw [hDkdef]; positivity
  have hDgaussnn : (0:ℝ) ≤ Dgauss := by rw [hDgaussdef]; positivity
  have hgconst_eq : gaussianLegConst rs a μ
      = (annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2 := by
    unfold gaussianLegConst
    rw [hDgaussdef, hDkdef, hKdef, hcdef, hndef]
    push_cast
    ring_nf
  rw [hgconst_eq]
  have hpos : (0:ℝ) < 1 + ρ'.val.im ^ 2 := by positivity
  -- Step A: the polynomial bound in terms of `(1+γ'²)`, base 4
  have hpoly1 : annihilatorPolyBound rs ρ'.val
      ≤ annihilatorPolyBoundConst rs * (4:ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n) := by
    unfold annihilatorPolyBound
    rw [← hndef]
    have hsq := xiZero_norm_add_one_sq_le ρ'
    have hstep : (‖ρ'.val‖ + 1) ^ (4 * n) ≤ (4 * (1 + ρ'.val.im ^ 2)) ^ (2 * n) := by
      have h4n : 4 * n = 2 * (2 * n) := by ring
      rw [h4n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq (2 * n)
    calc annihilatorPolyBoundConst rs * (‖ρ'.val‖ + 1) ^ (4 * n)
        ≤ annihilatorPolyBoundConst rs * (4 * (1 + ρ'.val.im ^ 2)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hstep hCrsnn
      _ = annihilatorPolyBoundConst rs * (4:ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n) := by
          rw [mul_pow]; ring
  have hpoly2 : (annihilatorPolyBound rs ρ'.val) ^ 2
      ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
    have hbnn : 0 ≤ annihilatorPolyBound rs ρ'.val := annihilatorPolyBound_nonneg rs ρ'.val
    have hsq := pow_le_pow_left₀ hbnn hpoly1 2
    calc (annihilatorPolyBound rs ρ'.val) ^ 2
        ≤ (annihilatorPolyBoundConst rs * (4:ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 :=
          hsq
      _ = (annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
          have e1 : ((4:ℝ) ^ (2 * n)) ^ 2 = (4:ℝ) ^ (4 * n) := by
            rw [← pow_mul]; congr 1; ring
          have e2 : ((1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 = (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
            rw [← pow_mul]; congr 1; ring
          calc (annihilatorPolyBoundConst rs * (4:ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2
              = (annihilatorPolyBoundConst rs) ^ 2 * ((4:ℝ) ^ (2 * n)) ^ 2
                  * ((1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 := by ring
            _ = (annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n)
                  * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by rw [e1, e2]
  -- Step B: the Gaussian bound, via the strip cap + the generalized elementary lemma
  have hstrip := xiZero_shift_sq_lt_quarter ρ'
  have hshift_le : (ρ'.val.re - 1/2) ^ 2 / (4 * a) ≤ 1 / (16 * a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hstrip]
  have hexp_pref : Real.exp ((ρ'.val.re - 1/2) ^ 2 / (4 * a)) ≤ Real.exp (1 / (16 * a)) :=
    Real.exp_le_exp.mpr hshift_le
  have hKpow : ∀ μ' : ℝ, (1 + ρ'.val.im ^ 2) ^ K * Real.exp (-c * (ρ'.val.im - μ') ^ 2)
      ≤ (2 * (1 + μ' ^ 2) * ((K : ℝ) / c + 1)) ^ K :=
    fun μ' => pow_one_add_sq_mul_exp_le K c μ' ρ'.val.im hc
  have hKpownn : (0:ℝ) < (1 + ρ'.val.im ^ 2) ^ K := by positivity
  have hexp_far1 : Real.exp (-c * (ρ'.val.im + μ) ^ 2) ≤ Dk / (1 + ρ'.val.im ^ 2) ^ K := by
    have h := hKpow (-μ)
    rw [show ρ'.val.im - (-μ) = ρ'.val.im + μ by ring, neg_sq] at h
    rw [le_div_iff₀ hKpownn, hDkdef]
    calc Real.exp (-c * (ρ'.val.im + μ) ^ 2) * (1 + ρ'.val.im ^ 2) ^ K
        = (1 + ρ'.val.im ^ 2) ^ K * Real.exp (-c * (ρ'.val.im + μ) ^ 2) := by ring
      _ ≤ (2 * (1 + μ ^ 2) * ((K : ℝ) / c + 1)) ^ K := h
  have hexp_far2 : Real.exp (-c * (ρ'.val.im - μ) ^ 2) ≤ Dk / (1 + ρ'.val.im ^ 2) ^ K := by
    have h := hKpow μ
    rw [le_div_iff₀ hKpownn, hDkdef]
    calc Real.exp (-c * (ρ'.val.im - μ) ^ 2) * (1 + ρ'.val.im ^ 2) ^ K
        = (1 + ρ'.val.im ^ 2) ^ K * Real.exp (-c * (ρ'.val.im - μ) ^ 2) := by ring
      _ ≤ (2 * (1 + μ ^ 2) * ((K : ℝ) / c + 1)) ^ K := h
  have hsplit1 : Real.exp (((ρ'.val.re - 1/2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
      = Real.exp ((ρ'.val.re - 1/2) ^ 2 / (4 * a)) * Real.exp (-c * (ρ'.val.im + μ) ^ 2) := by
    rw [← Real.exp_add, hcdef]; congr 1; field_simp; ring
  have hsplit2 : Real.exp (((ρ'.val.re - 1/2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))
      = Real.exp ((ρ'.val.re - 1/2) ^ 2 / (4 * a)) * Real.exp (-c * (ρ'.val.im - μ) ^ 2) := by
    rw [← Real.exp_add, hcdef]; congr 1; field_simp; ring
  have he1 : Real.exp (((ρ'.val.re - 1/2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
      ≤ Real.exp (1 / (16 * a)) * (Dk / (1 + ρ'.val.im ^ 2) ^ K) := by
    rw [hsplit1]
    exact mul_le_mul hexp_pref hexp_far1 (Real.exp_pos _).le (Real.exp_pos _).le
  have he2 : Real.exp (((ρ'.val.re - 1/2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))
      ≤ Real.exp (1 / (16 * a)) * (Dk / (1 + ρ'.val.im ^ 2) ^ K) := by
    rw [hsplit2]
    exact mul_le_mul hexp_pref hexp_far2 (Real.exp_pos _).le (Real.exp_pos _).le
  have hgaussbase := mellinWindow_cosGaussWin_norm_le a ha μ ρ'.val
  have hgaussnn : (0:ℝ) ≤ ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ := norm_nonneg _
  have hgauss1 : ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
      ≤ Real.sqrt (Real.pi / a) * (2 * (Real.exp (1 / (16 * a))
          * (Dk / (1 + ρ'.val.im ^ 2) ^ K))) := by
    calc ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
        ≤ Real.sqrt (Real.pi / a) *
            (Real.exp (((ρ'.val.re - 1/2) ^ 2 - (ρ'.val.im + μ) ^ 2) / (4 * a))
              + Real.exp (((ρ'.val.re - 1/2) ^ 2 - (ρ'.val.im - μ) ^ 2) / (4 * a))) := hgaussbase
      _ ≤ Real.sqrt (Real.pi / a) *
            (Real.exp (1 / (16 * a)) * (Dk / (1 + ρ'.val.im ^ 2) ^ K)
              + Real.exp (1 / (16 * a)) * (Dk / (1 + ρ'.val.im ^ 2) ^ K)) :=
          mul_le_mul_of_nonneg_left (add_le_add he1 he2) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Real.pi / a) * (2 * (Real.exp (1 / (16 * a))
            * (Dk / (1 + ρ'.val.im ^ 2) ^ K))) := by ring
  have hgauss2 : ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ≤ Dgauss / (1 + ρ'.val.im ^ 2) ^ K := by
    rw [hDgaussdef]
    calc ‖mellinWindow (cosGaussWin a μ) ρ'.val‖
        ≤ Real.sqrt (Real.pi / a) * (2 * (Real.exp (1 / (16 * a))
            * (Dk / (1 + ρ'.val.im ^ 2) ^ K))) := hgauss1
      _ = (Real.sqrt (Real.pi / a) * Real.exp (1 / (16 * a)) * 2 * Dk)
            / (1 + ρ'.val.im ^ 2) ^ K := by ring
  have hgauss3 : ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
      ≤ Dgauss ^ 2 / (1 + ρ'.val.im ^ 2) ^ (2 * K) := by
    have hsq := pow_le_pow_left₀ hgaussnn hgauss2 2
    rw [div_pow, ← pow_mul] at hsq
    rwa [show K * 2 = 2 * K by ring] at hsq
  -- Step C: combine
  have hprod : (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
      ≤ ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * (1 + ρ'.val.im ^ 2) ^ (4 * n))
          * (Dgauss ^ 2 / (1 + ρ'.val.im ^ 2) ^ (2 * K)) := by
    have hlhs2nn : (0:ℝ) ≤ ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2 := sq_nonneg _
    have hrhs1nn : (0:ℝ) ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n)
        * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by positivity
    exact mul_le_mul hpoly2 hgauss3 hlhs2nn hrhs1nn
  have hKeq : 2 * K = 4 * n + 2 := by rw [hKdef]; ring
  have hcancel : (1 + ρ'.val.im ^ 2) ^ (4 * n) / (1 + ρ'.val.im ^ 2) ^ (2 * K)
      = 1 / (1 + ρ'.val.im ^ 2) ^ 2 := by
    rw [hKeq, pow_add]
    field_simp
  have hfinal_eq : ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n)
        * (1 + ρ'.val.im ^ 2) ^ (4 * n)) * (Dgauss ^ 2 / (1 + ρ'.val.im ^ 2) ^ (2 * K))
      = ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2)
          / (1 + ρ'.val.im ^ 2) ^ 2 := by
    rw [show ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n)
          * (1 + ρ'.val.im ^ 2) ^ (4 * n)) * (Dgauss ^ 2 / (1 + ρ'.val.im ^ 2) ^ (2 * K))
        = ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2)
          * ((1 + ρ'.val.im ^ 2) ^ (4 * n) / (1 + ρ'.val.im ^ 2) ^ (2 * K)) by ring]
    rw [hcancel]; ring
  have hlast : ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2)
        / (1 + ρ'.val.im ^ 2) ^ 2
      ≤ ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2)
        / (1 + ρ'.val.im ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) hpos
    nlinarith [sq_nonneg ρ'.val.im, hpos]
  calc (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
      ≤ ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * (1 + ρ'.val.im ^ 2) ^ (4 * n))
          * (Dgauss ^ 2 / (1 + ρ'.val.im ^ 2) ^ (2 * K)) := hprod
    _ = ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2)
          / (1 + ρ'.val.im ^ 2) ^ 2 := hfinal_eq
    _ ≤ ((annihilatorPolyBoundConst rs) ^ 2 * (4:ℝ) ^ (4 * n) * Dgauss ^ 2)
          / (1 + ρ'.val.im ^ 2) := hlast

/-! ## Stage 5 — the cutoff leg: CLOSED (H2 of the domination_2026 retirement,
2026-07-11), via `KnifeT2Pow.mellinWindow_decay_uniform_pow` (the k-fold
generalization of `GuinandWeil.mellinWindow_decay_uniform`, a NEW general
oscillatory-decay engine — see `KnifeT2Pow.lean`'s header for the corpus
account). Route (the ECONOMY option, not the "dress the amplitude" route):
`detunedWindow a μ x hx` is ITSELF a genuine window (`detunedWindow_isWindow`
— compactly supported, unlike T2R's non-compactly-supported `gTilde =
cosGaussWin·(mirrorBump−1)`), so its OWN Mellin transform admits arbitrary
polynomial height decay via `mellinWindow_decay_uniform_pow`, sidestepping
the "dress the amplitude" obstruction the header docstring names (that
obstruction is specific to isolating the ERROR via a single non-compact
amplitude integral — irrelevant here since the target statement is already
factored as `(poly)²·‖detuned − cosGauss‖²`, an UNDRESSED difference the
triangle inequality splits cleanly). Split `‖detuned−cosGauss‖² ≤
2‖detuned‖² + 2‖cosGauss‖²`; bound `(poly)²·‖cosGauss‖²` by REUSING Stage 4's
`gaussianLeg_dressed_bound_le` verbatim (no change); bound
`(poly)²·‖detuned‖²` by choosing `k := 2·rs.length + 1` in
`mellinWindow_decay_uniform_pow` (order `2k = 4n+2` decay in `‖detuned‖²`)
against `annihilatorPolyBound`'s own `(1+γ'²)^(4n)` growth (Stage 4's
`hpoly2` bound, extracted below as `annihilatorPolyBound_sq_le` — the SAME
"K := 2n+1" choice the H2 dispatch names). -/

/-- **The polynomial-dressing's squared growth bound**, extracted from Stage
4's own inline derivation (`hpoly1`/`hpoly2` there) as a standalone reusable
fact: `(annihilatorPolyBound rs ρ')² ≤ Crs²·4^(4n)·(1+γ'²)^(4n)`. -/
theorem annihilatorPolyBound_sq_le (rs : List ℂ) (ρ' : XiZeros) :
    (annihilatorPolyBound rs ρ'.val) ^ 2
      ≤ (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * rs.length)
          * (1 + ρ'.val.im ^ 2) ^ (4 * rs.length) := by
  set n : ℕ := rs.length with hndef
  have hCrsnn := annihilatorPolyBoundConst_nonneg rs
  have hpoly1 : annihilatorPolyBound rs ρ'.val
      ≤ annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n) := by
    unfold annihilatorPolyBound
    rw [← hndef]
    have hsq := xiZero_norm_add_one_sq_le ρ'
    have hstep : (‖ρ'.val‖ + 1) ^ (4 * n) ≤ (4 * (1 + ρ'.val.im ^ 2)) ^ (2 * n) := by
      have h4n : 4 * n = 2 * (2 * n) := by ring
      rw [h4n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq (2 * n)
    calc annihilatorPolyBoundConst rs * (‖ρ'.val‖ + 1) ^ (4 * n)
        ≤ annihilatorPolyBoundConst rs * (4 * (1 + ρ'.val.im ^ 2)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hstep hCrsnn
      _ = annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n) := by
          rw [mul_pow]; ring
  have hbnn : 0 ≤ annihilatorPolyBound rs ρ'.val := annihilatorPolyBound_nonneg rs ρ'.val
  have hsq := pow_le_pow_left₀ hbnn hpoly1 2
  calc (annihilatorPolyBound rs ρ'.val) ^ 2
      ≤ (annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 := hsq
    _ = (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * n) * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
        have e1 : ((4 : ℝ) ^ (2 * n)) ^ 2 = (4 : ℝ) ^ (4 * n) := by
          rw [← pow_mul]; congr 1; ring
        have e2 : ((1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 = (1 + ρ'.val.im ^ 2) ^ (4 * n) := by
          rw [← pow_mul]; congr 1; ring
        calc (annihilatorPolyBoundConst rs * (4 : ℝ) ^ (2 * n) * (1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2
            = (annihilatorPolyBoundConst rs) ^ 2 * ((4 : ℝ) ^ (2 * n)) ^ 2
                * ((1 + ρ'.val.im ^ 2) ^ (2 * n)) ^ 2 := by ring
          _ = (annihilatorPolyBoundConst rs) ^ 2 * (4 : ℝ) ^ (4 * n)
                * (1 + ρ'.val.im ^ 2) ^ (4 * n) := by rw [e1, e2]

/-- **The dressed cutoff leg, CLOSED.** The annihilator polynomial's squared
crude bound times the (undressed) cutoff error's squared norm is
`C/(1+γ'²)`-dominated, uniformly over zeros of ξ, with `C` fully explicit in
`(a,μ,x,rs)` up to `mellinWindow_decay_uniform_pow`'s own (unevaluated
integral) constant. -/
theorem annihilatorCutoffLeg_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (rs : List ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ' : XiZeros,
      (annihilatorPolyBound rs ρ'.val) ^ 2 *
        ‖mellinWindow (detunedWindow a μ x hx) ρ'.val - mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
        ≤ C / (1 + ρ'.val.im ^ 2) := by
  set n : ℕ := rs.length with hndef
  set k : ℕ := 2 * n + 1 with hkdef
  obtain ⟨Cd, hCdnn, hCd⟩ :=
    RiemannHypothesis.KnifeT2Pow.mellinWindow_decay_uniform_pow k x hx
      (detunedWindow a μ x hx) (detunedWindow_isWindow a μ x hx) 0 1
  set Crs : ℝ := annihilatorPolyBoundConst rs with hCrsdef
  have hCrsnn : 0 ≤ Crs := annihilatorPolyBoundConst_nonneg rs
  have hgLegnn : 0 ≤ gaussianLegConst rs a μ := gaussianLegConst_nonneg rs a μ
  refine ⟨2 * Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 + 2 * gaussianLegConst rs a μ,
    by positivity, fun ρ' => ?_⟩
  set γ' : ℝ := ρ'.val.im with hγdef
  have hpos : (0 : ℝ) < 1 + γ' ^ 2 := by positivity
  -- (I) `‖detuned‖` decays to order `k` uniformly (`σ ∈ [0,1]` covers `ρ'.val.re`)
  have hre := xiZero_re_bounds ρ'
  have hσmem : ρ'.val.re ∈ Set.Icc (0 : ℝ) 1 := ⟨hre.1.le, hre.2.le⟩
  have hdecomp : (ρ'.val.re : ℂ) + (ρ'.val.im : ℂ) * Complex.I = ρ'.val := Complex.re_add_im ρ'.val
  have hDbound : ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ≤ Cd / (1 + γ' ^ 2) ^ k := by
    have hraw := hCd ρ'.val.re hσmem ρ'.val.im
    rwa [hdecomp] at hraw
  -- (II) the triangle-square split
  have htri : ‖mellinWindow (detunedWindow a μ x hx) ρ'.val - mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
      ≤ 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ^ 2
        + 2 * ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2 := by
    have h1 : ‖mellinWindow (detunedWindow a μ x hx) ρ'.val
          - mellinWindow (cosGaussWin a μ) ρ'.val‖
        ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖
          + ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ := norm_sub_le _ _
    have hnn : (0 : ℝ) ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ'.val
        - mellinWindow (cosGaussWin a μ) ρ'.val‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖
      - ‖mellinWindow (cosGaussWin a μ) ρ'.val‖), h1, hnn]
  -- (III) the dressed detuned leg: `(poly)²·(4n)-growth` against `‖detuned‖²`'s `2k = (4n+2)`-decay
  have hpolysq := annihilatorPolyBound_sq_le rs ρ'
  rw [← hCrsdef, ← hndef] at hpolysq
  have hDsq : ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ^ 2 ≤ Cd ^ 2 / (1 + γ' ^ 2) ^ (2 * k) := by
    have hDnn : (0 : ℝ) ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ := norm_nonneg _
    have hsq := pow_le_pow_left₀ hDnn hDbound 2
    rwa [div_pow, ← pow_mul, mul_comm k 2] at hsq
  have hDressedDetuned :
      (annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ^ 2
        ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 / (1 + γ' ^ 2) := by
    have hprod : (annihilatorPolyBound rs ρ'.val) ^ 2
        * ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ^ 2
        ≤ (Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (1 + γ' ^ 2) ^ (4 * n))
          * (Cd ^ 2 / (1 + γ' ^ 2) ^ (2 * k)) :=
      mul_le_mul hpolysq hDsq (sq_nonneg _) (by positivity)
    have heq : (Crs ^ 2 * (4 : ℝ) ^ (4 * n) * (1 + γ' ^ 2) ^ (4 * n)) * (Cd ^ 2 / (1 + γ' ^ 2) ^ (2 * k))
        = Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 / (1 + γ' ^ 2) ^ 2 := by
      have hkeq : 2 * k = 4 * n + 2 := by rw [hkdef]; ring
      rw [hkeq, show (1 + γ' ^ 2) ^ (4 * n + 2) = (1 + γ' ^ 2) ^ (4 * n) * (1 + γ' ^ 2) ^ 2 by
        rw [pow_add]]
      have hne : (1 + γ' ^ 2) ^ (4 * n) ≠ 0 := by positivity
      field_simp
    rw [heq] at hprod
    have hfinal : Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 / (1 + γ' ^ 2) ^ 2
        ≤ Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 / (1 + γ' ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) hpos
      nlinarith [sq_nonneg γ', hpos]
    linarith [hprod, hfinal]
  -- (IV) the Gaussian leg, REUSED verbatim from Stage 4
  have hGauss := gaussianLeg_dressed_bound_le a μ ha rs ρ'
  rw [← hγdef] at hGauss
  -- (V) assemble
  have hpolynn : (0 : ℝ) ≤ (annihilatorPolyBound rs ρ'.val) ^ 2 := sq_nonneg _
  calc (annihilatorPolyBound rs ρ'.val) ^ 2 *
        ‖mellinWindow (detunedWindow a μ x hx) ρ'.val - mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2
      ≤ (annihilatorPolyBound rs ρ'.val) ^ 2 *
          (2 * ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ^ 2
            + 2 * ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htri hpolynn
    _ = 2 * ((annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ'.val‖ ^ 2)
        + 2 * ((annihilatorPolyBound rs ρ'.val) ^ 2 * ‖mellinWindow (cosGaussWin a μ) ρ'.val‖ ^ 2) := by
        ring
    _ ≤ 2 * (Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 / (1 + γ' ^ 2))
        + 2 * (gaussianLegConst rs a μ / (1 + γ' ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hDressedDetuned (by norm_num))
          (mul_le_mul_of_nonneg_left hGauss (by norm_num))
    _ = (2 * Crs ^ 2 * (4 : ℝ) ^ (4 * n) * Cd ^ 2 + 2 * gaussianLegConst rs a μ) / (1 + γ' ^ 2) := by
        ring

/-! ## Stage 6 — the triangle split (generic in `ρ`, sorry-free): the dressed
window's polynomial multiplies EITHER the Gaussian leg or the cutoff leg —
`(x+y)² ≤ 2x²+2y²` applied to `mellinWindow(detunedWindow) = mellinWindow
(cosGaussWin) + cutoff`. -/

theorem detunedWindow_norm_sq_le_split (a μ x : ℝ) (hx : 1 < x) (ρ : ℂ) :
    ‖mellinWindow (detunedWindow a μ x hx) ρ‖ ^ 2
      ≤ 2 * ‖mellinWindow (cosGaussWin a μ) ρ‖ ^ 2
        + 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖ ^ 2 := by
  have hsplit : mellinWindow (detunedWindow a μ x hx) ρ
      = mellinWindow (cosGaussWin a μ) ρ
        + (mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ) := by ring
  have htri : ‖mellinWindow (detunedWindow a μ x hx) ρ‖
      ≤ ‖mellinWindow (cosGaussWin a μ) ρ‖
        + ‖mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖ := by
    calc ‖mellinWindow (detunedWindow a μ x hx) ρ‖
        = ‖mellinWindow (cosGaussWin a μ) ρ
            + (mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ)‖ := by
          rw [← hsplit]
      _ ≤ _ := norm_add_le _ _
  have hnn : (0:ℝ) ≤ ‖mellinWindow (detunedWindow a μ x hx) ρ‖ := norm_nonneg _
  have hstep := pow_le_pow_left₀ hnn htri 2
  nlinarith [hstep, sq_nonneg (‖mellinWindow (cosGaussWin a μ) ρ‖
    - ‖mellinWindow (detunedWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖)]

/-! ## Stage 7 — the strip-cap divisor comparison (reproved: T7Tail's
`xiZero_norm_sq_pos` / `xiZero_inv_one_add_im_sq_le_inv_norm_sq` are `private`
upstream) and the final assembly, matching the TARGET SHAPE. -/

private lemma xiZero_norm_sq_pos (ρ' : XiZeros) : 0 < ‖ρ'.val‖ ^ 2 := by
  have h1 := (xiZero_re_bounds ρ').1
  have heq := Complex.sq_norm_sub_sq_im ρ'.val
  have hre2 : 0 < ρ'.val.re ^ 2 := pow_pos h1 2
  linarith [heq, hre2, sq_nonneg ρ'.val.im]

private lemma xiZero_inv_one_add_im_sq_le_inv_norm_sq (ρ' : XiZeros) :
    1 / (1 + ρ'.val.im ^ 2) ≤ 1 / ‖ρ'.val‖ ^ 2 :=
  one_div_le_one_div_of_le (xiZero_norm_sq_pos ρ') (xiZero_norm_sq_le_one_add_im_sq ρ')

set_option maxHeartbeats 1000000 in
/-- **The polynomial-dressed far-tail bound** (matches the dispatch's TARGET
SHAPE): for fixed `(a, μ, x, rs)` and any height-band radius `R > 0`, the
divisor-weighted `|Re(zeroTransform)|` sum over zeros of ξ that are R-far from
BOTH resonances `±μ` — for the DRESSED window `annihilatorOp rs (detunedWindow
a μ x hx)` — is bounded by an EXPLICIT constant times the SAME fixed total
`Σ' m_ρ/‖ρ‖²` (`Hadamard.xiZeros_summable_divisor_inv_sq`) that the undressed
`KnifeT7Tail.farTail_zeroTransform_bound` uses. The Gaussian-leg constant
(`gaussianLegConst rs a μ`) is FULLY EXPLICIT and sorry-free (Stage 4); the
cutoff-leg constant `Ccut` is carried through the ONE open existential
(`annihilatorCutoffLeg_bound`, Stage 5) — its formula-role stays fully
VISIBLE in the bound (matching T7Tail's own `M1, M2` existential-threading
discipline), not folded behind a fresh unnamed gap. R-farness is NOT needed
by either leg's own bound (the Gaussian leg's decay beats the polynomial
UNCONDITIONALLY, Stage 4's docstring; the cutoff leg's bound, whatever closes
it, is stated uniformly too) — R is carried only to match the target shape's
own filter, and the bound trivially covers the filtered-out (`R`-near) zeros
via the `0 ≤ ·` branch. -/
theorem annihilatorFarTail_zeroTransform_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a)
    (rs : List ℂ) (R : ℝ) (hR : 0 < R) :
    ∃ Ccut : ℝ, 0 ≤ Ccut ∧
      ∑' ρ : XiZeros,
          (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
              |(xiDivisor ρ.val : ℝ)
                * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
            else 0)
        ≤ (2 * gaussianLegConst rs a μ + 2 * Ccut)
            * (∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by
  obtain ⟨Ccut, hCcutnn, hCcut⟩ := annihilatorCutoffLeg_bound a μ x hx ha rs
  refine ⟨Ccut, hCcutnn, ?_⟩
  set K : ℝ := 2 * gaussianLegConst rs a μ + 2 * Ccut with hKdef
  have hKnn : (0:ℝ) ≤ K := by
    rw [hKdef]
    have := gaussianLegConst_nonneg rs a μ
    linarith
  set W : XiZeros → ℝ := fun ρ => (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2 with hWdef
  have hWnonneg : ∀ ρ : XiZeros, 0 ≤ W ρ := fun ρ =>
    div_nonneg (xiDivisor_nonneg ρ.val) (sq_nonneg _)
  have hWsummable : Summable W := xiZeros_summable_divisor_inv_sq
  set g : XiZeros → ℝ := fun ρ => K * W ρ with hgdef
  have hgsummable : Summable g := hWsummable.mul_left K
  have hpt : ∀ ρ : XiZeros,
      (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
          |(xiDivisor ρ.val : ℝ)
            * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
        else 0) ≤ g ρ := by
    intro ρ
    have hxd0 : (0:ℝ) ≤ (xiDivisor ρ.val : ℝ) := xiDivisor_nonneg ρ.val
    have hcore : |(xiDivisor ρ.val : ℝ)
        * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re| ≤ g ρ := by
      have hstruct := zeroTransform_annihilator_dressed_bound
        (detunedWindow_isWindow a μ x hx) rs ρ.val
      have hsplit := detunedWindow_norm_sq_le_split a μ x hx ρ.val
      have hgauss := gaussianLeg_dressed_bound_le a μ ha rs ρ
      have hcut := hCcut ρ
      have hpolynn : (0:ℝ) ≤ (annihilatorPolyBound rs ρ.val) ^ 2 := sq_nonneg _
      have hcombine : |(zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
          ≤ (2 * gaussianLegConst rs a μ + 2 * Ccut) / (1 + ρ.val.im ^ 2) := by
        calc |(zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
            ≤ (annihilatorPolyBound rs ρ.val) ^ 2
                * ‖mellinWindow (detunedWindow a μ x hx) ρ.val‖ ^ 2 := hstruct
          _ ≤ (annihilatorPolyBound rs ρ.val) ^ 2 *
                (2 * ‖mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2
                  + 2 * ‖mellinWindow (detunedWindow a μ x hx) ρ.val
                      - mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsplit hpolynn
          _ = 2 * ((annihilatorPolyBound rs ρ.val) ^ 2
                * ‖mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2)
              + 2 * ((annihilatorPolyBound rs ρ.val) ^ 2
                  * ‖mellinWindow (detunedWindow a μ x hx) ρ.val
                      - mellinWindow (cosGaussWin a μ) ρ.val‖ ^ 2) := by ring
          _ ≤ 2 * (gaussianLegConst rs a μ / (1 + ρ.val.im ^ 2))
                + 2 * (Ccut / (1 + ρ.val.im ^ 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left hgauss (by norm_num))
                (mul_le_mul_of_nonneg_left hcut (by norm_num))
          _ = (2 * gaussianLegConst rs a μ + 2 * Ccut) / (1 + ρ.val.im ^ 2) := by ring
      have hidiv : (xiDivisor ρ.val : ℝ) * (1 / (1 + ρ.val.im ^ 2))
          ≤ (xiDivisor ρ.val : ℝ) * (1 / ‖ρ.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (xiZero_inv_one_add_im_sq_le_inv_norm_sq ρ) hxd0
      calc |(xiDivisor ρ.val : ℝ)
          * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
          = (xiDivisor ρ.val : ℝ)
            * |(zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re| := by
            rw [abs_mul, abs_of_nonneg hxd0]
        _ ≤ (xiDivisor ρ.val : ℝ)
              * ((2 * gaussianLegConst rs a μ + 2 * Ccut) / (1 + ρ.val.im ^ 2)) :=
            mul_le_mul_of_nonneg_left hcombine hxd0
        _ = K * ((xiDivisor ρ.val : ℝ) * (1 / (1 + ρ.val.im ^ 2))) := by rw [hKdef]; ring
        _ ≤ K * ((xiDivisor ρ.val : ℝ) * (1 / ‖ρ.val‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hidiv hKnn
        _ = g ρ := by rw [hgdef, hWdef]; ring
    by_cases hfar : R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ|
    · rw [if_pos hfar]; exact hcore
    · rw [if_neg hfar]; rw [hgdef]; exact mul_nonneg hKnn (hWnonneg ρ)
  have hlhs_nonneg : ∀ ρ : XiZeros, (0:ℝ) ≤
      (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
          |(xiDivisor ρ.val : ℝ)
            * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
        else 0) := by
    intro ρ
    by_cases hfar : R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ|
    · rw [if_pos hfar]; exact abs_nonneg _
    · rw [if_neg hfar]
  have hlhs_summable : Summable (fun ρ : XiZeros =>
      if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
          |(xiDivisor ρ.val : ℝ)
            * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
        else 0) :=
    Summable.of_nonneg_of_le hlhs_nonneg hpt hgsummable
  calc ∑' ρ : XiZeros,
        (if R < |ρ.val.im - μ| ∧ R < |ρ.val.im + μ| then
            |(xiDivisor ρ.val : ℝ)
              * (zeroTransform (annihilatorOp rs (detunedWindow a μ x hx)) ρ.val).re|
          else 0)
      ≤ ∑' ρ : XiZeros, g ρ := Summable.tsum_le_tsum hpt hlhs_summable hgsummable
    _ = K * ∑' ρ : XiZeros, W ρ := by rw [hgdef]; exact tsum_mul_left
    _ = (2 * gaussianLegConst rs a μ + 2 * Ccut)
          * (∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by rw [hKdef, hWdef]

end RiemannHypothesis.AnnihilatorTail
