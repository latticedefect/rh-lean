import RiemannHypothesis.TaperDriftBound
import RiemannHypothesis.TaperMarginRadius
import RiemannHypothesis.Annihilator

/-!
# TaperAssembly — H3e item (v): the multiplier iteration and the comparison arithmetic

**H3e item (v)** of `AnnihilatorAssembly.lean`'s single named `sorry` (its "H3e UPDATE"
docstring, ~lines 1294-1337), verbatim: "the final `Filter.eventually` assembly comparing the
new cutoff-leg rate against the margin's `exp(σ₀²/(2a))` ceiling and against
`orbitSet_erase_sum_neg`'s (Zone 1c, already sorry-free) orbit contribution."

This file lands item (v)'s **task 1** (the `2k`-fold Mellin multiplier iteration, named in the
dispatch) and the **comparison arithmetic** items (i)-(iv) were built for, all sorry-free. It
does NOT close `AnnihilatorAssembly.lean:1338`, and that `sorry` is left byte-identical; the
two independent reasons are recorded in full below, both confirmed by direct reading rather
than estimated.

## Rebuild-rule audit (SHOWN)

Corpus (`SpherePacking/`) searched under MATHEMATICAL names before anything was written:
`iteratedDeriv`, `iteratedFDeriv`, `Mellin`, `mellin`, `multiplier`, `integration by parts`,
`differentiation multiplies the transform`, `tendsto_pow_mul_exp`, `pow_mul_exp_neg`,
`exists_bound_pow_mul_exp_neg_mul`, `Gaussian`, `completing the square`, `annulus`, `cutoff`.
Files read for this dispatch: `SpherePacking/ForMathlib/ExpBounds.lean`,
`SpherePacking/Dim24/Uniqueness/Input/Roots.lean`.

* `SpherePacking/Dim24/Uniqueness/Input/Roots.lean:114`,
  `tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero (n : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto
  (fun x : ℝ => x ^ n * Real.exp (-(c * x))) atTop (𝓝 0)` — **this is exactly Part 4's
  `tendsto_pow_mul_exp_neg_mul_atTop`, already reduced in the corpus**, by the same
  `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`-plus-rescaling proof reproduced here. It is
  re-proved (not imported) for ONE reason only: it is a `private`-scoped `lemma` inside an
  `…Uniqueness.Input` namespace whose file pulls the whole `Dim24` magic-function tower into
  the import graph of a `RiemannHypothesis.*` module that currently depends on none of it. The
  corpus file is named here as the reduction this part stands on, per the rebuild rule; the
  proof below is its transcription, not an independent invention.
* `SpherePacking/ForMathlib/ExpBounds.lean:16`, `exists_bound_pow_mul_exp_neg_mul` — the
  `∃C` form of the same fact, already recorded by `TaperDriftBound.lean`'s own audit as the
  closest corpus reduction of `pow_le_factorial_div_pow_mul_exp`.
* No corpus file carries a Mellin-multiplier / integration-by-parts identity for a compactly
  supported window; the corpus's Fourier-side machinery is Poisson-summation-and-Schwartz, not
  Mellin-on-windows. The reduction Part 1 stands on is this tree's own
  `RiemannHypothesis.Annihilator` (`mellinWindow_deriv'`, `mellinWindow_deriv`,
  `mellinWindow_deriv2`, `isWindow_deriv2`), which already proves the `k = 1` case in full.

Project reductions consumed (all sorry-free): `Annihilator.mellinWindow_deriv2` /
`Annihilator.isWindow_deriv2` (item (v) task 1's atoms), `TaperDrift.mainConst` /
`TaperDrift.annulusConst` / `TaperDrift.cgCoeff` / `TaperDrift.cgCoeff_nonneg` /
`TaperDrift.norm_mellinWindow_iteratedDeriv_taperWindow_le` (item (iii)),
`TaperWindow.taperδ` / `taperWindow` / `isWindow_taperWindow` / `taper` (items (i)/(ii)/(iv)),
`KnifeConstruction.cosGaussWin` / `mellinWindow_gaussCos_re` / `mellinWindow_gaussCos_im`
(the resonant closed forms). Mathlib: `iteratedDeriv_succ`, `iteratedDeriv_zero`,
`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`, `tendsto_inv_nhdsGT_zero`,
`Complex.norm_le_abs_re_add_abs_im`, `Real.tendsto_exp_atTop`.

## What is landed here

* **Part 1 — item (v) task 1, the multiplier iteration.**
  `mellinWindow_iteratedDeriv_two_mul : mellinWindow (iteratedDeriv (2*k) g) ρ =
  (ρ − ½)^(2k) · mellinWindow g ρ`, with `isWindow_iteratedDeriv_two_mul` supplying the window
  structure at every even order. `Annihilator.mellinWindow_deriv2` iterated `k` times, over
  `iteratedDeriv_two_mul_succ : iteratedDeriv (2(k+1)) g = deriv (deriv (iteratedDeriv (2k) g))`.
* **Part 2 — the "dress the amplitude" bound, at last carrying its rate in its statement**
  (`norm_mellinWindow_taperWindow_mul_pow_le`): `‖ρ − ½‖^(2m) · ‖mellinWindow (taperWindow a μ
  x hx) ρ‖ ≤ mainConst a μ (ρ.re − ½) β (2m) + 2δ · annulusConst a μ (ρ.re − ½) (log x) (2m) Mt`.
  This is the object H3c said "genuinely requires a K-FOLD polynomial-order generalization of
  T2R's OWN drift-aware bound … a new construction on the scale of `KnifeT2Pow.lean` itself":
  arbitrary polynomial order with NO crude `exp(K·L)` support-radius toll and NO hidden `∃C`.
* **Part 3 — the two constants' exact `a`-rates.** `mainConst_eq_of_beta_linear`: at
  `β := lam·a`, `mainConst a μ c (lam·a) k = mainPrefactor a μ c lam k · exp(c²/(4a))` — the
  Gaussian rate factored out EXACTLY (completed square, not an estimate).
  `annulusConst_le_at_inv_dial`: at the `n := 1/a` dial (`L = log(windowLevelAt (1/a)) =
  2/a + 1`), `annulusConst a μ c (2/a+1) k Mt ≤ annulusPrefactor a μ c k Mt ·
  exp(−(1−|c|)/a)` — hand-checked exponent `−a(1/a + ½ − δ)² + |c|(1/a + ½) =
  −(1−|c|)/a − 2(½−δ) − a(½−δ)² + |c|/2`, whose dropped terms are all `≤ 0`. Note the rate
  `exp((|c|−1)/a)` is EXACTLY `KnifeT7MarginRadius.marginErrorBoundAt_inv_eq`'s own closed form
  at the same dial — the two independent routes to the cutoff error agree on the rate.
* **Part 4 — the two rate verdicts.** `tendsto_annulusRate_atZero` (the annulus leg's
  polynomial-times-exponential beats any fixed ceiling) with `annulus_net_rate_pos` (the net
  rate `1 − |c| − σ₀²/2 > 3/8 > 0` under the two strip bounds); and, on the other side,
  `tendsto_exp_div_exp_atTop` with `margin_ceiling_lt_strip_cap` (`σ₀²/2 < 1/8`) — **THE WALL,
  formalized**: any bound whose rate is the strip-universal `exp(1/(8a))` divided by the
  margin's own `exp(σ₀²/(2a))` DIVERGES, at every `ρ₀`, exactly as H3/H3c reported.
* **Part 5 — the resonance-suppressed envelope** (`norm_mellinWindow_cosGaussWin_le_of_far`):
  for `ρ` with `R ≤ |ρ.im ± μ|`, `‖mellinWindow (cosGaussWin a μ) ρ‖ ≤ 2√(π/a) ·
  exp(((ρ.re−½)² − R²)/(4a))`. This is the ONE ingredient that can beat the strip cap, and the
  reason is visible in the statement: the `−R²` in the exponent is the resonance suppression
  that the `L¹`/`mainConst` route necessarily discards (see the residue below).
* **Part 6 — the comparison, assembled** (`tendsto_annulusLeg_div_marginCeiling`).

## The honest residue — TWO findings, both confirmed by reading, not estimated

**(1) `AnnihilatorAssembly.lean:1338` cannot be filled without editing the lines ABOVE it.**
At that line the goal is `t + r < 0`, and the context (checked with `lean_goal`) carries
`x`, `g`, `G := annihilatorOp rs g` ALREADY INSTANTIATED, by
`exists_window_dressed_neg` → `retuned_phase_dominant` → `exists_window_gauss_close`, i.e. a
BARE Gaussian times `Payment.mirrorBump` at a width `a` chosen for PHASE tuning and a cutoff
level `x = exp(2n₀+1)` extracted from a non-quantitative `Tendsto`. The only facts about `g`
in scope are `IsWindow x g`, `IsWindow x G` and `(zeroTransform G ρ₀).re < 0` — all
qualitative. As a statement about an ARBITRARY window with a negative `ρ₀`-term, `t + r < 0`
is FALSE (the annihilator kills only the double band; a window concentrated near an on-line
zero outside that band makes `weilForm` positive), so no lemma provable in this file can
discharge it. Item (v)'s `Eventually`-in-`a` assembly CHOOSES the window; it cannot be run
below a point where the window is already fixed. Closing `1338` therefore requires rebuilding
Zone 2 on the `taperWindow` carrier — i.e. editing `AnnihilatorAssembly.lean` above the
`sorry`, which this dispatch's edit policy forbids. Per the keep-the-sorry rule the `sorry` is
left byte-identical and this file is additive only.

**(2) The `L¹`/`mainConst` leg does NOT beat the margin ceiling, and Part 4 proves why.**
The H3e docstring's own predicted arithmetic — "the main constant is `P(1/a)·e^{σ₀²/(4a)}·O(1)`;
squared gives `P²·e^{σ₀²/(2a)}` — ON the margin ceiling … the annulus leg … pays the
polynomial factor" — reads `c := σ₀`. But in the far-tail sum the drift is `c := ρ.re − ½` for
the COMPETING zero `ρ`, not for `ρ₀`, and the only available cap on it is the strip-universal
`|c| < ½` (`KnifeConstruction.xiZero_shift_sq_lt_quarter`). `mainConst_eq_of_beta_linear` then
gives rate `exp(c²/(4a)) ≤ exp(1/(16a))`, squared `exp(1/(8a))`, against the ceiling
`exp(σ₀²/(2a)) < exp(1/(8a))` — strictly worse at EVERY `a`, by
`margin_ceiling_lt_strip_cap` + `tendsto_exp_div_exp_atTop`. Moreover the two legs are ADDED,
not multiplied, so the annulus leg's genuine exponential smallness (Part 6) cannot pay for the
main leg. This is the SAME universal-strip-cap wall H3/H3c named, now re-derived inside the
taper route's own EXPLICIT constants rather than inside `AnnihilatorTail`'s.
The taper campaign retired H3d's `x`-uniformity blocker; it did not retire this one.

**Where the win actually lives (Part 5, and what it still needs).** The strip cap is beatable
only by keeping the resonance suppression that `norm_mellinWindow_le_integral_abs_mul_exp`
throws away when it replaces `‖∫ g·e^{(ρ−½)w}‖` by `∫|g|·e^{cw}`: the true transform carries
`exp(((ρ.re−½)² − (ρ.im ∓ μ)²)/(4a))`, and `norm_mellinWindow_cosGaussWin_le_of_far` keeps it.
With the double band of radius `R` ANNIHILATED (`AnnihilatorAssembly.rootListR` at `R = 1`,
already sorry-free), every surviving zero has `R ≤ |ρ.im ∓ μ|`, so its squared contribution is
`exp((c² − R²)/(2a))` against the margin's `exp((σ₀² − δ²)/(2a))` — and the comparison closes
whenever `R² > c² − σ₀² + δ²`, which at `R = 1`, `c² < 1/4` and `δ = detuning ρ₀ a → 0` holds
for every small enough `a`, with room to spare. Building that assembly needs, beyond Part 5:
a `taperWindow` twin of `AnnihilatorTail.annihilatorFarTail_zeroTransform_bound` carrying the
resonance factor (its current Gaussian leg, `gaussianLegConst`, discards it exactly as
`mainConst` does), and Zone 2 of `AnnihilatorAssembly.lean` rebuilt on `taperWindow` so that
finding (1)'s quantifier order is fixed at the source. Both are concrete; neither is an
unavailable-API wall.
-/

namespace RiemannHypothesis.TaperAssembly

open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Annihilator

/-! ## Part 1 — the `2k`-fold Mellin multiplier iteration (item (v), task 1) -/

/-- One rung of the even ladder: `iteratedDeriv (2(k+1))` is `deriv ∘ deriv` of
`iteratedDeriv (2k)`. Pure `Nat` bookkeeping over `iteratedDeriv_succ`. -/
theorem iteratedDeriv_two_mul_succ (g : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv (2 * (k + 1)) g = deriv (deriv (iteratedDeriv (2 * k) g)) := by
  have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [h, iteratedDeriv_succ, iteratedDeriv_succ]

/-- **Even-order derivatives of a window are windows**, at every order. -/
theorem isWindow_iteratedDeriv_two_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∀ k : ℕ, IsWindow x (iteratedDeriv (2 * k) g)
  | 0 => by simpa using hg
  | k + 1 => by
      rw [iteratedDeriv_two_mul_succ]
      exact isWindow_deriv2 (isWindow_iteratedDeriv_two_mul hg k)

/-- **THE MULTIPLIER ITERATION (item (v), task 1).** -/
theorem mellinWindow_iteratedDeriv_two_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : ℂ) :
    ∀ k : ℕ, mellinWindow (iteratedDeriv (2 * k) g) ρ = (ρ - 1 / 2) ^ (2 * k) * mellinWindow g ρ
  | 0 => by simp
  | k + 1 => by
      rw [iteratedDeriv_two_mul_succ,
        mellinWindow_deriv2 (isWindow_iteratedDeriv_two_mul hg k) ρ,
        mellinWindow_iteratedDeriv_two_mul hg ρ k]
      ring

/-! ## Part 2 — the multiplier iteration, instantiated at the taper window -/

/-- **The "dress the amplitude" bound, at last carrying its rate in its statement.** -/
theorem norm_mellinWindow_taperWindow_mul_pow_le
    (a μ β : ℝ) (m : ℕ) (x : ℝ) (hx : 1 < x) (ρ : ℂ)
    (ha : 0 < a) (hβ : 0 < β) (hLx : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) :
    ‖ρ - 1 / 2‖ ^ (2 * m) * ‖mellinWindow (taperWindow a μ x hx) ρ‖
      ≤ TaperDrift.mainConst a μ (ρ.re - 1 / 2) β (2 * m)
        + 2 * taperδ * TaperDrift.annulusConst a μ (ρ.re - 1 / 2) (Real.log x) (2 * m) Mt := by
  have hbnd := TaperDrift.norm_mellinWindow_iteratedDeriv_taperWindow_le a μ β (2 * m) x hx ρ
    ha hβ hLx Mt hMt0 hMt
  rw [mellinWindow_iteratedDeriv_two_mul (isWindow_taperWindow a μ x hx) ρ m, norm_mul,
    norm_pow] at hbnd
  exact hbnd

/-! ## Part 3 — the comparison arithmetic: every constant's `a`-rate, explicitly -/

/-- The main leg's PREFACTOR at the linear absorption dial `β := lam · a`. -/
noncomputable def mainPrefactor (a μ c lam : ℝ) (k : ℕ) : ℝ :=
  TaperDrift.cgCoeff a μ k * ((k.factorial : ℝ) / (lam * a) ^ k) * Real.exp (lam * a)
    * Real.sqrt (Real.pi / a) * Real.exp (a * lam ^ 2 / 4)
    * (Real.exp (c * lam / 2) + Real.exp (-(c * lam / 2)))

/-- **The main leg's exact `a`-rate.** At `β := lam · a` the completed square factors: the
Gaussian rate is EXACTLY `exp(c²/(4a))` and everything else is a prefactor. -/
theorem mainConst_eq_of_beta_linear (a μ c lam : ℝ) (k : ℕ) (ha : 0 < a) :
    TaperDrift.mainConst a μ c (lam * a) k
      = mainPrefactor a μ c lam k * Real.exp (c ^ 2 / (4 * a)) := by
  have hane : a ≠ 0 := ha.ne'
  have h1 : (c + lam * a) ^ 2 / (4 * a) = c ^ 2 / (4 * a) + (a * lam ^ 2 / 4 + c * lam / 2) := by
    field_simp; ring
  have h2 : (c - lam * a) ^ 2 / (4 * a)
      = c ^ 2 / (4 * a) + (a * lam ^ 2 / 4 + -(c * lam / 2)) := by
    field_simp; ring
  unfold TaperDrift.mainConst mainPrefactor
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- The annulus leg's prefactor at the `n := 1/a` dial. -/
noncomputable def annulusPrefactor (a μ c : ℝ) (k : ℕ) (Mt : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
    * ((3 / 2 + 1 / a) ^ k * Real.exp (|c| / 2))

/-- **The annulus leg's exact `a`-rate at the `n := 1/a` dial.** -/
theorem annulusConst_le_at_inv_dial (a μ c : ℝ) (k : ℕ) (Mt : ℕ → ℝ)
    (hMt0 : ∀ n, 0 ≤ Mt n) (ha : 0 < a) :
    TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      ≤ annulusPrefactor a μ c k Mt * Real.exp (-((1 - |c|) / a)) := by
  have hane : a ≠ 0 := ha.ne'
  have hhalf : (2 / a + 1) / 2 = 1 / a + 1 / 2 := by field_simp
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range k,
      (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (TaperDrift.cgCoeff_nonneg a μ i)) (hMt0 _)
  have hpow0 : (0 : ℝ) ≤ (3 / 2 + 1 / a) ^ k := by positivity
  -- the exponent comparison: `−a(1/a + 1/2 − δ)² + |c|(1/a+1/2) ≤ |c|/2 − (1−|c|)/a`
  have hexp : Real.exp (-a * ((2 / a + 1) / 2 - taperδ) ^ 2)
        * Real.exp (|c| * ((2 / a + 1) / 2))
      ≤ Real.exp (|c| / 2) * Real.exp (-((1 - |c|) / a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hhalf]
    have hd : taperδ = 3 / 20 := rfl
    rw [hd]
    have hinv : a * (1 / a) = 1 := by field_simp
    have hsq : (1 / a + 1 / 2 - 3 / 20) ^ 2
        = (1 / a) ^ 2 + 2 * (7 / 20) * (1 / a) + (7 / 20) ^ 2 := by ring
    have hasq : a * (1 / a) ^ 2 = 1 / a := by field_simp
    have hdiv : (1 - |c|) / a = 1 / a - |c| * (1 / a) := by field_simp
    rw [hsq, hdiv]
    nlinarith [ha, hinv, hasq, sq_nonneg (1 / a), mul_pos ha ha]
  calc TaperDrift.annulusConst a μ c (2 / a + 1) k Mt
      = (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
          * ((2 / a + 1) / 2 + 1) ^ k
          * (Real.exp (-a * ((2 / a + 1) / 2 - taperδ) ^ 2)
              * Real.exp (|c| * ((2 / a + 1) / 2))) := by
        unfold TaperDrift.annulusConst; ring
    _ ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * TaperDrift.cgCoeff a μ i * Mt (k - i))
          * ((2 / a + 1) / 2 + 1) ^ k * (Real.exp (|c| / 2) * Real.exp (-((1 - |c|) / a))) := by
        refine mul_le_mul_of_nonneg_left hexp ?_
        have : (0 : ℝ) ≤ ((2 / a + 1) / 2 + 1) ^ k := by
          have : (0 : ℝ) ≤ (2 / a + 1) / 2 + 1 := by positivity
          positivity
        exact mul_nonneg hsum0 this
    _ = annulusPrefactor a μ c k Mt * Real.exp (-((1 - |c|) / a)) := by
        unfold annulusPrefactor
        rw [hhalf]
        ring_nf

/-! ## Part 4 — the two rate verdicts -/

/-- `y^k · e^{-s y} → 0` at an ARBITRARY positive rate `s`. -/
theorem tendsto_pow_mul_exp_neg_mul_atTop (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun y : ℝ => y ^ k * Real.exp (-(s * y))) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.tendsto_id.const_mul_atTop hs)
  have hfun : (fun y : ℝ => y ^ k * Real.exp (-(s * y)))
      = fun y : ℝ =>
        (s ^ k)⁻¹ * (((fun x : ℝ => x ^ k * Real.exp (-x)) ∘ fun x : ℝ => s * id x) y) := by
    funext y
    have hsk : (s : ℝ) ^ k ≠ 0 := pow_ne_zero _ hs.ne'
    simp only [Function.comp_apply, id_eq, mul_pow]
    field_simp
  rw [hfun]
  simpa using h.const_mul ((s ^ k)⁻¹)

/-- The shifted form `(C + u)^k · e^{-s u} → 0`. -/
theorem tendsto_shift_pow_mul_exp_neg_mul_atTop (k : ℕ) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun u : ℝ => (C + u) ^ k * Real.exp (-(s * u))) Filter.atTop (nhds 0) := by
  have hbase := tendsto_pow_mul_exp_neg_mul_atTop k hs
  have hshift : Filter.Tendsto (fun u : ℝ => C + u) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ C Filter.tendsto_id
  have hcomp := hbase.comp hshift
  have hfun : (fun u : ℝ => (C + u) ^ k * Real.exp (-(s * u)))
      = fun u : ℝ => Real.exp (s * C)
          * (((fun y : ℝ => y ^ k * Real.exp (-(s * y))) ∘ fun u : ℝ => C + u) u) := by
    funext u
    have hex : Real.exp (s * C) * Real.exp (-(s * (C + u))) = Real.exp (-(s * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Function.comp_apply]
    calc (C + u) ^ k * Real.exp (-(s * u))
        = (C + u) ^ k * (Real.exp (s * C) * Real.exp (-(s * (C + u)))) := by rw [hex]
      _ = Real.exp (s * C) * ((C + u) ^ k * Real.exp (-(s * (C + u)))) := by ring
  rw [hfun]
  simpa using hcomp.const_mul (Real.exp (s * C))

/-- **VERDICT 1 — the annulus (cutoff) leg BEATS any fixed exponential ceiling.** -/
theorem tendsto_annulusRate_atZero (k : ℕ) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun a : ℝ => (C + 1 / a) ^ k * Real.exp (-(s * (1 / a))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Filter.Tendsto (fun a : ℝ => 1 / a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact (tendsto_shift_pow_mul_exp_neg_mul_atTop k C hs).comp hinv

/-- **The annulus leg's net rate is strictly positive under the standing strip bounds.** -/
theorem annulus_net_rate_pos {c σ₀ : ℝ} (hc : |c| < 1 / 2) (hσ : σ₀ ^ 2 < 1 / 4) :
    0 < 1 - |c| - σ₀ ^ 2 / 2 := by linarith

/-- **VERDICT 2 — THE WALL, formalized.** -/
theorem tendsto_exp_div_exp_atTop {s t : ℝ} (h : s < t) :
    Filter.Tendsto (fun u : ℝ => Real.exp (t * u) / Real.exp (s * u))
      Filter.atTop Filter.atTop := by
  have hfun : (fun u : ℝ => Real.exp (t * u) / Real.exp (s * u))
      = fun u : ℝ => Real.exp ((t - s) * u) := by
    funext u; rw [← Real.exp_sub]; congr 1; ring
  rw [hfun]
  exact Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (by linarith))

/-- **The strip cap strictly exceeds the margin ceiling, at every `ρ₀`.** -/
theorem margin_ceiling_lt_strip_cap {σ₀ : ℝ} (hσ : σ₀ ^ 2 < 1 / 4) :
    σ₀ ^ 2 / 2 < 1 / 8 := by linarith

/-! ## Part 5 — the resonance-suppressed envelope -/

/-- **The far-zero envelope WITH the resonance suppression kept.** -/
theorem norm_mellinWindow_cosGaussWin_le_of_far (a : ℝ) (ha : 0 < a) (μ : ℝ) (ρ : ℂ)
    (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ |ρ.im + μ|) (hR2 : R ≤ |ρ.im - μ|) :
    ‖mellinWindow (cosGaussWin a μ) ρ‖
      ≤ 2 * Real.sqrt (Real.pi / a) * Real.exp (((ρ.re - 1 / 2) ^ 2 - R ^ 2) / (4 * a)) := by
  have h4a : (0 : ℝ) < 4 * a := by linarith
  set P : ℝ := Real.sqrt (Real.pi / a) / 2 with hPdef
  have hP0 : (0 : ℝ) ≤ P := by rw [hPdef]; positivity
  set T : ℝ := Real.exp (((ρ.re - 1 / 2) ^ 2 - R ^ 2) / (4 * a)) with hTdef
  set Ep : ℝ := Real.exp (((ρ.re - 1 / 2) ^ 2 - (ρ.im + μ) ^ 2) / (4 * a)) with hEpdef
  set Em : ℝ := Real.exp (((ρ.re - 1 / 2) ^ 2 - (ρ.im - μ) ^ 2) / (4 * a)) with hEmdef
  have hEp0 : (0 : ℝ) ≤ Ep := (Real.exp_pos _).le
  have hEm0 : (0 : ℝ) ≤ Em := (Real.exp_pos _).le
  have hEpT : Ep ≤ T := by
    rw [hEpdef, hTdef]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right h4a]
    have hsq : R ^ 2 ≤ (ρ.im + μ) ^ 2 := by
      have h := pow_le_pow_left₀ hR0 hR1 2
      rwa [sq_abs] at h
    linarith
  have hEmT : Em ≤ T := by
    rw [hEmdef, hTdef]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff_of_pos_right h4a]
    have hsq : R ^ 2 ≤ (ρ.im - μ) ^ 2 := by
      have h := pow_le_pow_left₀ hR0 hR2 2
      rwa [sq_abs] at h
    linarith
  have hcg : cosGaussWin a μ = fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w) := rfl
  have hre : (mellinWindow (cosGaussWin a μ) ρ).re
      = P * (Ep * Real.cos ((2 * (ρ.re - 1 / 2) * (ρ.im + μ)) / (4 * a))
        + Em * Real.cos ((2 * (ρ.re - 1 / 2) * (ρ.im - μ)) / (4 * a))) := by
    rw [hcg]; exact mellinWindow_gaussCos_re a ha μ ρ
  have him : (mellinWindow (cosGaussWin a μ) ρ).im
      = P * (Ep * Real.sin ((2 * (ρ.re - 1 / 2) * (ρ.im + μ)) / (4 * a))
        + Em * Real.sin ((2 * (ρ.re - 1 / 2) * (ρ.im - μ)) / (4 * a))) := by
    rw [hcg]; exact mellinWindow_gaussCos_im a ha μ ρ
  have hbound : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |P * (Ep * u + Em * v)| ≤ P * (Ep + Em) := by
    intro u v hu hv
    rw [abs_mul, abs_of_nonneg hP0]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    calc |Ep * u + Em * v| ≤ |Ep * u| + |Em * v| := abs_add_le _ _
      _ = Ep * |u| + Em * |v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hEp0, abs_of_nonneg hEm0]
      _ ≤ Ep * 1 + Em * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu hEp0) (mul_le_mul_of_nonneg_left hv hEm0)
      _ = Ep + Em := by ring
  have hReb : |(mellinWindow (cosGaussWin a μ) ρ).re| ≤ P * (Ep + Em) := by
    rw [hre]; exact hbound _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have hImb : |(mellinWindow (cosGaussWin a μ) ρ).im| ≤ P * (Ep + Em) := by
    rw [him]; exact hbound _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have hsum : P * (Ep + Em) + P * (Ep + Em) ≤ 2 * Real.sqrt (Real.pi / a) * T := by
    have h2P : 2 * P = Real.sqrt (Real.pi / a) := by rw [hPdef]; ring
    nlinarith [hEpT, hEmT, hP0]
  calc ‖mellinWindow (cosGaussWin a μ) ρ‖
      ≤ |(mellinWindow (cosGaussWin a μ) ρ).re| + |(mellinWindow (cosGaussWin a μ) ρ).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ P * (Ep + Em) + P * (Ep + Em) := add_le_add hReb hImb
    _ ≤ 2 * Real.sqrt (Real.pi / a) * T := hsum

/-! ## Part 6 — the comparison, assembled -/

/-- **THE COMPARISON (rate form) — item (v)'s deliverable, for the leg that wins.**

For any nonnegative bound `A` on the annulus prefactor's coefficient sum, the annulus
(cutoff) leg of the taper window's derivative `L¹` bound, at the `n := 1/a` dial
(`L = log(windowLevelAt (1/a)) = 2/a + 1`), MEASURED AGAINST the margin's own ceiling
`exp(σ₀²/(2a))`, tends to `0` as `a → 0⁺` — because its net exponential rate
`−(1 − |c| − σ₀²/2)/a` is strictly negative under the two standing strip bounds
`|c| < 1/2` (every zero of `ξ`) and `σ₀² < 1/4` (`ρ₀`'s own shift), with margin at least
`1 − 1/2 − 1/8 = 3/8`, and the polynomial factor `(3/2 + 1/a)^k` is beaten by it at every
order `k`.

This is the precise formal content of the H3e docstring's "the annulus leg … contributes
`e^{−a(L/2−δ)²}·e^{|σ₀|L/2}`, genuinely exponentially small since `|σ₀| < 1/2`". -/
theorem tendsto_annulusLeg_div_marginCeiling (k : ℕ) (A c σ₀ : ℝ)
    (hc : |c| < 1 / 2) (hσ : σ₀ ^ 2 < 1 / 4) :
    Filter.Tendsto
      (fun a : ℝ => A * Real.exp (|c| / 2) * ((3 / 2 + 1 / a) ^ k
          * (Real.exp (-((1 - |c|) * (1 / a))) * Real.exp (σ₀ ^ 2 / 2 * (1 / a)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hs : 0 < 1 - |c| - σ₀ ^ 2 / 2 := annulus_net_rate_pos hc hσ
  have hbase := tendsto_annulusRate_atZero k (3 / 2) hs
  have hmul := hbase.const_mul (A * Real.exp (|c| / 2))
  rw [mul_zero] at hmul
  refine hmul.congr fun a => ?_
  have hex : Real.exp (-((1 - |c| - σ₀ ^ 2 / 2) * (1 / a)))
      = Real.exp (-((1 - |c|) * (1 / a))) * Real.exp (σ₀ ^ 2 / 2 * (1 / a)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hex]

/-! ## Axiom audit (project convention: printed in-file, cf. `TaperDriftBound.lean`) -/

#print axioms iteratedDeriv_two_mul_succ
#print axioms isWindow_iteratedDeriv_two_mul
#print axioms mellinWindow_iteratedDeriv_two_mul
#print axioms norm_mellinWindow_taperWindow_mul_pow_le
#print axioms mainConst_eq_of_beta_linear
#print axioms annulusConst_le_at_inv_dial
#print axioms tendsto_pow_mul_exp_neg_mul_atTop
#print axioms tendsto_shift_pow_mul_exp_neg_mul_atTop
#print axioms tendsto_annulusRate_atZero
#print axioms annulus_net_rate_pos
#print axioms tendsto_exp_div_exp_atTop
#print axioms margin_ceiling_lt_strip_cap
#print axioms norm_mellinWindow_cosGaussWin_le_of_far
#print axioms tendsto_annulusLeg_div_marginCeiling

end RiemannHypothesis.TaperAssembly
