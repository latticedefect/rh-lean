import RiemannHypothesis.CosGaussLadder
import RiemannHypothesis.TaperAnnulus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The completing-the-square `L¹` bound on the taper window's iterated derivatives

**H3e item (iii)** of `AnnihilatorAssembly.lean`'s single named `sorry` (its "H3e UPDATE"
docstring, ~lines 1294-1337), verbatim: "the completing-the-square `L¹` bound itself, threading
`gaussTail_drift_bound`'s existing closed form (or a whole-line variant of it) against
(i)+(ii)'s polynomial envelope."

The object bounded is the drift-tilted `L¹` norm of the `k`-th derivative of the taper window,

  `∫ |iteratedDeriv k (taperWindow a μ x hx) w| · e^{c·w} dw`,

which is exactly what the Mellin route consumes: `mellinWindow h ρ = ∫ h(w)·e^{(ρ−½)w} dw`, so
`‖mellinWindow (iteratedDeriv k g) ρ‖` is bounded by this integral at `c = ρ.re − ½`
(`norm_mellinWindow_iteratedDeriv_taperWindow_le` below), and `mellinWindow_deriv2`'s exact
multiplier identity then converts derivative order into Mellin decay.

## The split, and where each piece comes from

Leibniz (`iteratedDeriv_fun_mul`, Mathlib, stated directly for `iteratedDeriv` on a field) on
`taperWindow a μ x hx = cosGaussWin a μ · taper (log x)` gives `k+1` terms.

* **The `i = k` term** (taper undifferentiated, `|taper| ≤ 1` by `taper_le_one`/`taper_nonneg`)
  lives on the WHOLE LINE. Item (i)'s envelope (`iteratedDeriv_cosGaussWin_le`,
  `CosGaussLadder.lean`) bounds it by `e^{-aw²}·cgCoeff a μ k·(1+|w|)^k`, and the
  polynomial factor is absorbed into the Gaussian by completing the square. This is the MAIN
  term: `mainConst a μ c β k`, explicit in `(a, μ, c, β, k)`.
* **The `i < k` terms** (taper differentiated at order `≥ 1`) VANISH off the annulus
  `L/2 − δ ≤ |w| ≤ L/2` by item (ii) (`taper_iteratedDeriv_eq_zero_of_not_mem_annulus`,
  `TaperAnnulus.lean`), and on the annulus the Gaussian is already `e^{-a(L/2−δ)²}`-small while
  the taper's own derivatives are bounded `L`-uniformly by item (iv)
  (`taper_iteratedDeriv_bounded`, `TaperWindow.lean`). The annulus has measure exactly `2δ`.
  This is the REMAINDER: `2·taperδ · annulusConst a μ c L k Mt`, explicit in `(a, μ, c, L, k)`
  and carrying the factor `e^{-a(L/2−δ)²}` — QUADRATICALLY decaying in `L`, hence beating the
  drift toll `e^{|c|L/2}` it also carries. **This is the route that does not pay the
  `exp(K·L)` toll** the `AnnihilatorTail.lean` "economy route" pays: the annulus terms are not
  bounded by a support-radius sup, they are bounded by the Gaussian's value AT the support
  radius.

## Why every constant is explicit (the `∃C` trap, named in `CosGaussLadder.lean`'s header)

Item (v) must compare this bound against the margin's own ceiling `exp(σ₀²/(2a))` as
`a → 0⁺`, so a constant whose `a`-dependence is hidden behind an existential is useless
however true it is. Accordingly:

* `mainConst a μ c β k = cgCoeff a μ k · (k!/β^k) · e^β · √(π/a) ·
  (e^{(c+β)²/(4a)} + e^{(c−β)²/(4a)})` — every factor is a formula in `(a, μ, c, β, k)`, with
  `cgCoeff` a coefficient sum of `hermiteLadder a μ k` (item (i)'s ladder). The free parameter
  `β > 0` is exposed deliberately: at `β := a·λ` one gets
  `(c ± β)²/(4a) = c²/(4a) ± cλ/2 + aλ²/4`, i.e. `mainConst = P(1/a)·e^{c²/(4a)}·O(1)` with
  `P` polynomial of degree `k + 1/2` — the shape item (v) needs, with the Gaussian rate
  `e^{c²/(4a)}` EXACT (it is the completed square, not an estimate) and a genuine
  `e^{c²/(4a)}` of headroom against `e^{2·c²/(4a)} = e^{c²/(2a)}`.
* `annulusConst` depends on `a` only through `e^{-a(L/2−δ)²}` (a suppression, never a growth)
  and on the ladder coefficient sums.
* The ONLY existential in sight is the taper's own derivative-magnitude family `Mt : ℕ → ℝ`,
  which is taken as an explicit HYPOTHESIS here (so it cannot silently depend on anything) and
  is supplied by item (iv)'s `taper_iteratedDeriv_bounded`, whose bound is provably independent
  of `a`, `μ`, `c`, `L` and `w` — `taper_iteratedDeriv_uniform_bound` below packages that with
  the existential pulled OUT in front of all of them, which is the honest shape (contrast
  `KnifeT2Pow.mellinWindow_decay_uniform_pow`, whose `∃C` sits INSIDE the `a`-quantifier).

## Rebuild-rule audit (SHOWN)

Corpus (`SpherePacking/`) searched for: `integral_gaussian`, `exp_neg_mul_sq`, `gaussian`,
`Gaussian`, `iteratedDeriv`, `iteratedFDeriv`, `SchwartzMap`, `Leibniz`, `moment`,
`integral_mono`, `eLpNorm`, `Integrable`, `complet`(ing the square), `annulus`. Files read
WHOLE: `ForMathlib/ExpBounds.lean`, `ForMathlib/GaussianRexpIntegral.lean`,
`ForMathlib/GaussianRexpIntegrable.lean`, `Contour/GaussianIntegral.lean`.

* `ForMathlib/ExpBounds.lean` carries the CLOSEST corpus reduction:
  `exists_bound_pow_mul_exp_neg_mul (k) {b} (hb : 0 < b) : ∃ C, ∀ x ≥ 0, x^k · e^{-b x} ≤ C`
  — mathematically the same fact as `pow_le_factorial_div_pow_mul_exp` below, and used all over
  the magic-function Schwartz-decay files (`Dim24/.../I1Decay.lean`,
  `Dim8/.../SmoothJ6/Bounds.lean`, `Integration/SmoothIntegralCommon.lean`, …) — but always at
  the FIXED rate `b = π` or `b = 2π`, and stated with `C` existential, so its `b`-dependence is
  unrecoverable. Here `b` IS the free parameter `β` whose interplay with the Gaussian width `a`
  is the entire content of item (v)'s comparison. This file therefore proves the
  EXPLICIT-CONSTANT strengthening `y^k ≤ (k!/β^k)·e^{β y}` (from `Real.sum_le_exp_of_nonneg`,
  one term of the exponential series), which the corpus does not carry in that form.
* `ForMathlib/GaussianRexpIntegral.lean` / `Contour/GaussianIntegral.lean` evaluate
  `∫ e^{-π‖x‖²/s}` over `EuclideanSpace ℝ (Fin (2k))` (via
  `GaussianFourier.integral_rexp_neg_mul_sq_norm`) — π-normalized, even-dimensional, and with NO
  linear drift term `e^{cw}`. The one-dimensional DRIFTED closed form
  `∫ e^{-aw²}e^{cw} dw = √(π/a)·e^{c²/(4a)}` needed here is not in the corpus; it is proved
  below (`integral_gaussDrift_closed`) from Mathlib's `integral_gaussian` plus translation
  invariance (`integral_sub_right_eq_self`) — the whole-line variant of
  `KnifeConstruction.gaussTail_drift_bound`'s own completing-the-square, as item (iii) names.
* No corpus file carries a Leibniz-plus-cutoff `L¹` derivative bound; `Cutoff.lean`'s
  `Real.smoothTransition` cutoff is used only at order `0` (already recorded by
  `TaperAnnulus.lean`'s audit).

Mathlib reductions this file stands on: `iteratedDeriv_fun_mul`, `integral_gaussian`,
`MeasureTheory.integral_sub_right_eq_self`, `MeasureTheory.integral_mono_of_nonneg`,
`Real.sum_le_exp_of_nonneg`, `MeasureTheory.integral_indicator`/`setIntegral_const`/
`Real.volume_real_Icc`. Project reductions: `iteratedDeriv_cosGaussWin_le` +
`hermiteLadder` (item (i)), `taper_iteratedDeriv_eq_zero_of_not_mem_annulus` (item (ii)),
`taper_iteratedDeriv_bounded`/`taper_le_one`/`taper_nonneg` (item (iv)/`TaperWindow.lean`),
`KnifeConstruction.integrable_gaussTail`.

ADDITIVE ONLY: no existing file is touched, and `AnnihilatorAssembly.lean:1338`'s `sorry` is
unchanged (this file supplies an INPUT to it, it does not close it — items (iv)'s port and
(v)'s assembly remain).
-/

namespace RiemannHypothesis.TaperDrift

open MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows

/-! ## Ingredient 0 — smoothness of the resonant family at every finite order

(`TaperWindow.lean`/`KnifeConstruction.lean` prove this inline at `⊤` inside
`isWindow_taperWindow`/`detunedWindow_isWindow`; Leibniz needs it at each finite `n`, as a
standalone lemma. Same three-line combinator proof.) -/

theorem cosGaussWin_contDiff (a μ : ℝ) {n : ℕ∞} : ContDiff ℝ n (cosGaussWin a μ) := by
  show ContDiff ℝ n (fun w => Real.exp (-a * w ^ 2) * Real.cos (μ * w))
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-! ## Ingredient 1 — the whole-line drifted Gaussian, in closed form

The whole-line variant of `KnifeConstruction.gaussTail_drift_bound`'s completing-the-square:
where that lemma bounds the tail `∫_{|w|>n}` by a closed form in the drift-corrected radius,
here the FULL line integral is evaluated EXACTLY, `√(π/a)·e^{c²/(4a)}`. Same algebraic step
(`-aw² + cw = c²/(4a) − a(w − c/(2a))²`), no inequality lost. -/

/-- **The completing-the-square closed form on the whole line.**
`∫ e^{-a w²} e^{d w} dw = √(π/a) · e^{d²/(4a)}` — Mathlib's `integral_gaussian` transported
by the translation `w ↦ w − d/(2a)` (`integral_sub_right_eq_self`). -/
theorem integral_gaussDrift_closed (a d : ℝ) (ha : 0 < a) :
    ∫ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp (d * w)
      = Real.sqrt (Real.pi / a) * Real.exp (d ^ 2 / (4 * a)) := by
  have key : (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp (d * w))
      = fun w : ℝ => Real.exp (d ^ 2 / (4 * a))
          * (fun u : ℝ => Real.exp (-a * u ^ 2)) (w - d / (2 * a)) := by
    funext w
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [key, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) (d / (2 * a)),
    integral_gaussian]
  ring

/-! ## Ingredient 2 — the polynomial envelope, absorbed with an EXPLICIT constant

The corpus's `SpherePacking.ForMathlib.exists_bound_pow_mul_exp_neg_mul` is this fact with the
constant existentially quantified; here the constant is `k!/β^k`, read off one term of the
exponential series (`Real.sum_le_exp_of_nonneg`). -/

/-- **Explicit polynomial-vs-exponential bound**: `y^k ≤ (k!/β^k)·e^{β y}` for `y ≥ 0`,
`β > 0`. The explicit-constant form of the corpus's `exists_bound_pow_mul_exp_neg_mul`. -/
theorem pow_le_factorial_div_pow_mul_exp (β : ℝ) (hβ : 0 < β) (k : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    y ^ k ≤ (k.factorial : ℝ) / β ^ k * Real.exp (β * y) := by
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hβ.le hy) (k + 1)
  have hterm : (β * y) ^ k / (k.factorial : ℝ)
      ≤ ∑ i ∈ Finset.range (k + 1), (β * y) ^ i / (i.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun i => (β * y) ^ i / (i.factorial : ℝ)) ?_
      (Finset.self_mem_range_succ k)
    intro i _
    positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hbk : (0 : ℝ) < β ^ k := pow_pos hβ k
  have h1 : (β * y) ^ k / (k.factorial : ℝ) ≤ Real.exp (β * y) := le_trans hterm hsum
  rw [div_le_iff₀ hfac] at h1
  rw [show (k.factorial : ℝ) / β ^ k * Real.exp (β * y)
      = ((k.factorial : ℝ) * Real.exp (β * y)) / β ^ k from by ring, le_div_iff₀ hbk]
  calc y ^ k * β ^ k = (β * y) ^ k := by rw [mul_pow]; ring
    _ ≤ Real.exp (β * y) * (k.factorial : ℝ) := h1
    _ = (k.factorial : ℝ) * Real.exp (β * y) := by ring

/-- `e^{β|w|} ≤ e^{βw} + e^{−βw}`: the two-sided split that turns the absorbed polynomial into
two drifted Gaussians (drifts `c + β` and `c − β`). -/
theorem exp_mul_abs_le (β w : ℝ) :
    Real.exp (β * |w|) ≤ Real.exp (β * w) + Real.exp (β * (-w)) := by
  rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    linarith [Real.exp_pos (β * (-w))]
  · rw [h, show β * -w = β * (-w) from by ring]
    linarith [Real.exp_pos (β * w)]

/-! ## The two constants

Both are FORMULAS, not existentials. `cgCoeff` is item (i)'s coefficient sum. -/

/-- **The ladder's coefficient constant** at order `j`: the sum of the absolute values of the
coefficients of both components of `hermiteLadder a μ j`, i.e. exactly the constant appearing
in item (i)'s `iteratedDeriv_cosGaussWin_le`. Computable in `(a, μ, j)` by unrolling the
ladder recursion; never an opaque `∃C`. -/
noncomputable def cgCoeff (a μ : ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).1.coeff i|)
    + ∑ i ∈ Finset.range (j + 1), |(hermiteLadder a μ j).2.coeff i|

theorem cgCoeff_nonneg (a μ : ℝ) (j : ℕ) : 0 ≤ cgCoeff a μ j :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Item (i)'s envelope, restated through `cgCoeff`. -/
theorem abs_iteratedDeriv_cosGaussWin_le (a μ : ℝ) (j : ℕ) (w : ℝ) :
    |iteratedDeriv j (cosGaussWin a μ) w|
      ≤ Real.exp (-a * w ^ 2) * cgCoeff a μ j * (1 + |w|) ^ j :=
  iteratedDeriv_cosGaussWin_le a μ j w

/-- **The main (whole-line) constant.** `cgCoeff a μ k · (k!/β^k) · e^β · √(π/a) ·
(e^{(c+β)²/(4a)} + e^{(c−β)²/(4a)})`: the completed square, exact in the Gaussian rate,
with the free absorption parameter `β > 0` exposed for item (v) (take `β ∝ a`). -/
noncomputable def mainConst (a μ c β : ℝ) (k : ℕ) : ℝ :=
  cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β * Real.sqrt (Real.pi / a)
    * (Real.exp ((c + β) ^ 2 / (4 * a)) + Real.exp ((c - β) ^ 2 / (4 * a)))

/-- **The annulus (cutoff-leg) constant.** The `L`-decaying remainder: the ladder/taper
coefficient sum over the differentiated-taper terms, times the Gaussian evaluated AT the
support radius `e^{-a(L/2−δ)²}`, times the annulus's polynomial and drift tolls
`(1+L/2)^k · e^{|c|L/2}`. The quadratic-in-`L` Gaussian suppression beats both tolls — this is
precisely the `exp(K·L)` toll the economy route pays and this route does not. -/
noncomputable def annulusConst (a μ c L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i))
    * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k * Real.exp (|c| * (L / 2)))

theorem annulusConst_nonneg (a μ c L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hL : 0 ≤ L) : 0 ≤ annulusConst a μ c L k Mt := by
  unfold annulusConst
  have h1 : 0 ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cgCoeff_nonneg a μ i)) (hMt0 _)
  have h2 : (0 : ℝ) ≤ 1 + L / 2 := by linarith
  positivity


/-! ## The dominating function, and its exact integral

The whole estimate is routed through ONE explicit dominating function: two drifted Gaussians
(the completed square, absorbing item (i)'s polynomial envelope) plus two interval indicators
(the annulus, where item (ii) confines every differentiated-taper term). Only the DOMINATING
function needs integrability (`integral_mono_of_nonneg`), which is why no compact-support or
continuity bookkeeping for `iteratedDeriv k (taperWindow …)` itself is needed anywhere below. -/

/-- **The dominating function.** `mainConst`'s integrand plus the annulus indicators. -/
noncomputable def domFun (a μ c β L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) : ℝ → ℝ := fun w =>
  cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
      * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
        + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w))
    + ((Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w
      + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
          (fun _ => annulusConst a μ c L k Mt) w)

theorem integrable_domFun (a μ c β L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) (ha : 0 < a) :
    Integrable (domFun a μ c β L k Mt) := by
  have hg : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
      + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) :=
    (integrable_gaussTail a ha (c + β)).add (integrable_gaussTail a ha (c - β))
  have hi1 : Integrable (fun w : ℝ =>
      (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hi2 : Integrable (fun w : ℝ =>
      (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
        (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  exact (hg.const_mul _).add (hi1.add hi2)

/-- **The dominating function's integral, in closed form**: the main term is the completed
square (`integral_gaussDrift_closed`, exact), the remainder is the annulus constant times the
annulus's measure `2δ` (exactly, via `Real.volume_real_Icc` — the two components of the annulus
each have length `δ`). -/
theorem integral_domFun (a μ c β L : ℝ) (k : ℕ) (Mt : ℕ → ℝ) (ha : 0 < a) :
    ∫ w : ℝ, domFun a μ c β L k Mt w
      = mainConst a μ c β k + 2 * taperδ * annulusConst a μ c L k Mt := by
  have hg1 : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)) :=
    integrable_gaussTail a ha (c + β)
  have hg2 : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) :=
    integrable_gaussTail a ha (c - β)
  have hg : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
      + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := hg1.add hg2
  have hi1 : Integrable (fun w : ℝ =>
      (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hi2 : Integrable (fun w : ℝ =>
      (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
        (fun _ => annulusConst a μ c L k Mt) w) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have step1 : ∫ w : ℝ, domFun a μ c β L k Mt w
      = (∫ w : ℝ, cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
            * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
              + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)))
        + ∫ w : ℝ,
            ((Set.Icc (L / 2 - taperδ) (L / 2)).indicator
                (fun _ => annulusConst a μ c L k Mt) w
              + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
                  (fun _ => annulusConst a μ c L k Mt) w) :=
    MeasureTheory.integral_add (hg.const_mul _) (hi1.add hi2)
  have step2 : (∫ w : ℝ, cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
        * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
          + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)))
      = cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
        * ((∫ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w))
          + ∫ w : ℝ, Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hg1 hg2]
  have step3 : (∫ w : ℝ,
        ((Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w
          + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
              (fun _ => annulusConst a μ c L k Mt) w))
      = (∫ w : ℝ,
            (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w)
        + ∫ w : ℝ, (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator
            (fun _ => annulusConst a μ c L k Mt) w :=
    MeasureTheory.integral_add hi1 hi2
  have hval1 : ∫ w : ℝ,
      (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => annulusConst a μ c L k Mt) w
        = taperδ * annulusConst a μ c L k Mt := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc, show L / 2 - (L / 2 - taperδ) = taperδ from by ring,
      max_eq_left taperδ_pos.le, smul_eq_mul]
  have hval2 : ∫ w : ℝ,
      (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => annulusConst a μ c L k Mt) w
        = taperδ * annulusConst a μ c L k Mt := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc, show -(L / 2 - taperδ) - -(L / 2) = taperδ from by ring,
      max_eq_left taperδ_pos.le, smul_eq_mul]
  rw [step1, step2, step3, hval1, hval2, integral_gaussDrift_closed a (c + β) ha,
    integral_gaussDrift_closed a (c - β) ha]
  unfold mainConst
  ring

/-! ## The pointwise domination — Leibniz, item (i)'s envelope, item (ii)'s annulus -/

/-- **The pointwise bound**, the mathematical heart of item (iii): the Leibniz expansion of
`iteratedDeriv k (taperWindow a μ x hx)`, split into

* the `i = k` term (`taper` undifferentiated, `|taper| ≤ 1`), dominated on the WHOLE line by
  item (i)'s envelope with the polynomial absorbed by `pow_le_factorial_div_pow_mul_exp` and
  the drift split `e^{β|w|} ≤ e^{βw} + e^{−βw}` — this is where completing the square happens;
* the `i < k` terms, which by item (ii) vanish off the annulus and on it are bounded by the
  Gaussian's value AT the support radius, `e^{-a(L/2−δ)²}`.
-/
theorem abs_iteratedDeriv_taperWindow_mul_exp_le
    (a μ c β : ℝ) (k : ℕ) (x : ℝ) (hx : 1 < x)
    (ha : 0 < a) (hβ : 0 < β) (hL : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) (w : ℝ) :
    |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ domFun a μ c β (Real.log x) k Mt w := by
  set L : ℝ := Real.log x with hLdef
  have hδ : (0 : ℝ) < taperδ := taperδ_pos
  have hcore : 0 ≤ L / 2 - taperδ := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  set A : ℝ := annulusConst a μ c L k Mt with hAdef
  have hA0 : 0 ≤ A := annulusConst_nonneg a μ c L k Mt hMt0 hL0
  -- Leibniz (Mathlib's product rule stated directly for `iteratedDeriv` on a field)
  have hleib : iteratedDeriv k (taperWindow a μ x hx) w
      = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i (cosGaussWin a μ) w
          * iteratedDeriv (k - i) (taper L) w :=
    iteratedDeriv_fun_mul (cosGaussWin_contDiff a μ).contDiffAt (taper_contDiff L).contDiffAt
  have habs : |iteratedDeriv k (taperWindow a μ x hx) w|
      ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
            * |iteratedDeriv (k - i) (taper L) w|)
        + |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| := by
    rw [hleib, Finset.sum_range_succ]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast]
    · rw [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul, abs_mul]
  -- the main (whole-line) term: completing the square
  have hmain : |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| * Real.exp (c * w)
      ≤ cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
          * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
            + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := by
    have htap1 : |taper L w| ≤ 1 := by
      rw [abs_of_nonneg (taper_nonneg L w)]; exact taper_le_one L w
    have henv := abs_iteratedDeriv_cosGaussWin_le a μ k w
    have hy : (0 : ℝ) ≤ 1 + |w| := by positivity
    have hfacnn : (0 : ℝ) ≤ (k.factorial : ℝ) / β ^ k := by positivity
    have hXnn : (0 : ℝ) ≤ Real.exp (-a * w ^ 2) * cgCoeff a μ k * (1 + |w|) ^ k :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (cgCoeff_nonneg a μ k)) (pow_nonneg hy k)
    have hpoly : (1 + |w|) ^ k
        ≤ (k.factorial : ℝ) / β ^ k * Real.exp β * (Real.exp (β * w) + Real.exp (β * (-w))) := by
      have hp := pow_le_factorial_div_pow_mul_exp β hβ k (1 + |w|) hy
      have hsplit : Real.exp (β * (1 + |w|)) = Real.exp β * Real.exp (β * |w|) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 + |w|) ^ k ≤ (k.factorial : ℝ) / β ^ k * Real.exp (β * (1 + |w|)) := hp
        _ = (k.factorial : ℝ) / β ^ k * (Real.exp β * Real.exp (β * |w|)) := by rw [hsplit]
        _ ≤ (k.factorial : ℝ) / β ^ k
              * (Real.exp β * (Real.exp (β * w) + Real.exp (β * (-w)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (exp_mul_abs_le β w) (Real.exp_pos β).le) hfacnn
        _ = (k.factorial : ℝ) / β ^ k * Real.exp β
              * (Real.exp (β * w) + Real.exp (β * (-w))) := by ring
    have e1 : Real.exp (β * w) * Real.exp (c * w) = Real.exp ((c + β) * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (β * (-w)) * Real.exp (c * w) = Real.exp ((c - β) * w) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| * Real.exp (c * w)
        ≤ (Real.exp (-a * w ^ 2) * cgCoeff a μ k * (1 + |w|) ^ k) * 1 * Real.exp (c * w) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul henv htap1 (abs_nonneg _) hXnn) (Real.exp_pos _).le
      _ = (cgCoeff a μ k * Real.exp (-a * w ^ 2)) * (1 + |w|) ^ k * Real.exp (c * w) := by ring
      _ ≤ (cgCoeff a μ k * Real.exp (-a * w ^ 2))
            * ((k.factorial : ℝ) / β ^ k * Real.exp β
              * (Real.exp (β * w) + Real.exp (β * (-w)))) * Real.exp (c * w) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly
              (mul_nonneg (cgCoeff_nonneg a μ k) (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ = cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
            * (Real.exp (-a * w ^ 2) * (Real.exp (β * w) * Real.exp (c * w))
              + Real.exp (-a * w ^ 2) * (Real.exp (β * (-w)) * Real.exp (c * w))) := by ring
      _ = cgCoeff a μ k * ((k.factorial : ℝ) / β ^ k) * Real.exp β
            * (Real.exp (-a * w ^ 2) * Real.exp ((c + β) * w)
              + Real.exp (-a * w ^ 2) * Real.exp ((c - β) * w)) := by rw [e1, e2]
  -- the annulus (cutoff-leg) terms
  have hann : (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
          * |iteratedDeriv (k - i) (taper L) w|) * Real.exp (c * w)
      ≤ (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => A) w
        + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => A) w := by
    have hind1 : 0 ≤ (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => A) w :=
      Set.indicator_nonneg (fun _ _ => hA0) w
    have hind2 : 0 ≤ (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => A) w :=
      Set.indicator_nonneg (fun _ _ => hA0) w
    by_cases hmem : L / 2 - taperδ ≤ |w| ∧ |w| ≤ L / 2
    · -- ON the annulus: the Gaussian is already `e^{-a(L/2−δ)²}`-small there
      have hgeq : A ≤ (Set.Icc (L / 2 - taperδ) (L / 2)).indicator (fun _ => A) w
          + (Set.Icc (-(L / 2)) (-(L / 2 - taperδ))).indicator (fun _ => A) w := by
        rcases le_or_gt 0 w with hw | hw
        · have hmem1 : w ∈ Set.Icc (L / 2 - taperδ) (L / 2) := by
            rw [abs_of_nonneg hw] at hmem; exact ⟨hmem.1, hmem.2⟩
          rw [Set.indicator_of_mem hmem1]
          linarith
        · have hmem2 : w ∈ Set.Icc (-(L / 2)) (-(L / 2 - taperδ)) := by
            rw [abs_of_neg hw] at hmem
            exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          rw [Set.indicator_of_mem hmem2]
          linarith
      refine le_trans ?_ hgeq
      have hsq : (L / 2 - taperδ) ^ 2 ≤ w ^ 2 := by
        have h := pow_le_pow_left₀ hcore hmem.1 2
        rwa [sq_abs] at h
      have hexp : Real.exp (-a * w ^ 2) ≤ Real.exp (-a * (L / 2 - taperδ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
      have hdrift : Real.exp (c * w) ≤ Real.exp (|c| * (L / 2)) := by
        apply Real.exp_le_exp.mpr
        calc c * w ≤ |c * w| := le_abs_self _
          _ = |c| * |w| := abs_mul c w
          _ ≤ |c| * (L / 2) := mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg c)
      have hEnn : (0 : ℝ) ≤ Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k :=
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) k)
      have hpoly : ∀ i : ℕ, i ≤ k → (1 + |w|) ^ i ≤ (1 + L / 2) ^ k := by
        intro i hik
        have h1 : 1 + |w| ≤ 1 + L / 2 := by linarith [hmem.2]
        have h2 : (1 : ℝ) ≤ 1 + L / 2 := by linarith
        calc (1 + |w|) ^ i ≤ (1 + L / 2) ^ i := pow_le_pow_left₀ (by positivity) h1 i
          _ ≤ (1 + L / 2) ^ k := pow_le_pow_right₀ h2 hik
      have hterm : ∀ i ∈ Finset.range k,
          (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
              * |iteratedDeriv (k - i) (taper L) w|
            ≤ (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hcg : |iteratedDeriv i (cosGaussWin a μ) w|
            ≤ cgCoeff a μ i * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
          calc |iteratedDeriv i (cosGaussWin a μ) w|
              ≤ Real.exp (-a * w ^ 2) * cgCoeff a μ i * (1 + |w|) ^ i :=
                abs_iteratedDeriv_cosGaussWin_le a μ i w
            _ ≤ Real.exp (-a * (L / 2 - taperδ) ^ 2) * cgCoeff a μ i * (1 + L / 2) ^ k :=
                mul_le_mul (mul_le_mul_of_nonneg_right hexp (cgCoeff_nonneg a μ i))
                  (hpoly i (le_of_lt hik)) (pow_nonneg (by positivity) i)
                  (mul_nonneg (Real.exp_pos _).le (cgCoeff_nonneg a μ i))
            _ = cgCoeff a μ i * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
                ring
        have htap : |iteratedDeriv (k - i) (taper L) w| ≤ Mt (k - i) := hMt _ _ _
        calc (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
              * |iteratedDeriv (k - i) (taper L) w|
            ≤ (k.choose i : ℝ)
                * (cgCoeff a μ i * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k))
                * Mt (k - i) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcg (Nat.cast_nonneg _)) htap (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (cgCoeff_nonneg a μ i) hEnn))
          _ = (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
                * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by ring
      have hsumnn : (0 : ℝ) ≤ ∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
          * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k) := by
        refine Finset.sum_nonneg fun i _ => ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cgCoeff_nonneg a μ i))
          (hMt0 _)) hEnn
      calc (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
              * |iteratedDeriv (k - i) (taper L) w|) * Real.exp (c * w)
          ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k)) * Real.exp (c * w) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) (Real.exp_pos _).le
        _ ≤ (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i)
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k))
              * Real.exp (|c| * (L / 2)) := mul_le_mul_of_nonneg_left hdrift hsumnn
        _ = (∑ i ∈ Finset.range k, (k.choose i : ℝ) * cgCoeff a μ i * Mt (k - i))
              * (Real.exp (-a * (L / 2 - taperδ) ^ 2) * (1 + L / 2) ^ k
                * Real.exp (|c| * (L / 2))) := by
            rw [← Finset.sum_mul]; ring
        _ = A := by rw [hAdef]; unfold annulusConst; ring
    · -- OFF the annulus: item (ii) kills every differentiated-taper term
      have hzero : ∀ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
          * |iteratedDeriv (k - i) (taper L) w| = 0 := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have h1 : 1 ≤ k - i := by omega
        rw [taper_iteratedDeriv_eq_zero_of_not_mem_annulus L w (k - i) h1 hmem]
        simp
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_mul]
      linarith
  -- assemble
  unfold domFun
  calc |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ ((∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
            * |iteratedDeriv (k - i) (taper L) w|)
          + |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w|) * Real.exp (c * w) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = |iteratedDeriv k (cosGaussWin a μ) w| * |taper L w| * Real.exp (c * w)
        + (∑ i ∈ Finset.range k, (k.choose i : ℝ) * |iteratedDeriv i (cosGaussWin a μ) w|
            * |iteratedDeriv (k - i) (taper L) w|) * Real.exp (c * w) := by ring
    _ ≤ _ := add_le_add hmain hann

/-! ## THE DELIVERABLE — H3e item (iii)

The `L¹` bound itself. Note the SPLIT is visible in the statement: `mainConst` (whole line,
explicit in `(a, μ, c, β, k)`, containing the exact completed square `e^{(c±β)²/(4a)}`) plus
`2·taperδ · annulusConst` (the annulus, explicit and carrying `e^{-a(L/2−δ)²}`, hence decaying
in `L` faster than any of the tolls `e^{|c|L/2}`, `(1+L/2)^k` it also carries). -/

/-- **H3e item (iii): the completing-the-square `L¹` bound** on the taper window's `k`-th
iterated derivative against the drift-tilted amplitude `e^{c·w}`.

Every constant is a formula: `mainConst a μ c β k` in `(a, μ, c, β, k)` and
`annulusConst a μ c (log x) k Mt` in `(a, μ, c, log x, k, Mt)`, with `Mt` an explicit
hypothesis (item (iv)'s `L`-uniform taper-derivative family, supplied by
`taper_iteratedDeriv_uniform_bound`; it depends on the derivative ORDER alone).

Only the dominating function's integrability is used (`integral_mono_of_nonneg`), so no
integrability hypothesis on the left-hand integrand is needed. -/
theorem integral_abs_iteratedDeriv_taperWindow_mul_exp_le
    (a μ c β : ℝ) (k : ℕ) (x : ℝ) (hx : 1 < x)
    (ha : 0 < a) (hβ : 0 < β) (hL : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) :
    ∫ w : ℝ, |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ mainConst a μ c β k + 2 * taperδ * annulusConst a μ c (Real.log x) k Mt := by
  calc ∫ w : ℝ, |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
      ≤ ∫ w : ℝ, domFun a μ c β (Real.log x) k Mt w :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall
            fun w => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (integrable_domFun a μ c β (Real.log x) k Mt ha)
          (Filter.Eventually.of_forall
            (abs_iteratedDeriv_taperWindow_mul_exp_le a μ c β k x hx ha hβ hL Mt hMt0 hMt))
    _ = mainConst a μ c β k + 2 * taperδ * annulusConst a μ c (Real.log x) k Mt :=
        integral_domFun a μ c β (Real.log x) k Mt ha

/-- Item (iv)'s taper-derivative family, packaged as ONE function of the derivative order,
with the existential quantifier in FRONT of every analytic parameter (`a`, `μ`, `c`, `β`, and
the level `L = log x`): `taper_iteratedDeriv_bounded`'s bound genuinely cannot depend on them,
which is exactly the property `KnifeT2Pow.mellinWindow_decay_uniform_pow`'s `∃C` lacks. -/
theorem taper_iteratedDeriv_uniform_bound :
    ∃ Mt : ℕ → ℝ, (∀ n, 0 ≤ Mt n) ∧
      ∀ (n : ℕ) (L w : ℝ), |iteratedDeriv n (taper L) w| ≤ Mt n := by
  choose M hM0 hM using taper_iteratedDeriv_bounded
  exact ⟨M, hM0, fun n L w => by simpa [Real.norm_eq_abs] using hM n L w⟩

/-- **The quantifier-ordered form of item (iii).** One taper family `Mt`, chosen ONCE (it
depends on the derivative order alone), then the `L¹` bound holds for EVERY Gaussian width `a`,
detuning `μ`, drift `c`, absorption parameter `β` and level `x` — so the `a`-dependence of the
bound is entirely inside the two explicit formulas `mainConst`/`annulusConst`, available to
item (v)'s comparison against the margin ceiling `exp(σ₀²/(2a))`. -/
theorem exists_uniform_taperWindow_L1_drift_bound :
    ∃ Mt : ℕ → ℝ, (∀ n, 0 ≤ Mt n) ∧
      ∀ (a μ c β x : ℝ) (k : ℕ) (hx : 1 < x), 0 < a → 0 < β → 2 * taperδ ≤ Real.log x →
        ∫ w : ℝ, |iteratedDeriv k (taperWindow a μ x hx) w| * Real.exp (c * w)
          ≤ mainConst a μ c β k + 2 * taperδ * annulusConst a μ c (Real.log x) k Mt := by
  obtain ⟨Mt, hMt0, hMt⟩ := taper_iteratedDeriv_uniform_bound
  exact ⟨Mt, hMt0, fun a μ c β x k hx ha hβ hL =>
    integral_abs_iteratedDeriv_taperWindow_mul_exp_le a μ c β k x hx ha hβ hL Mt hMt0 hMt⟩

/-! ## The Mellin face of the same bound (what item (v) actually consumes)

`mellinWindow g ρ = ∫ g(w)·e^{(ρ−½)w} dw`, so the drift-tilted `L¹` norm above IS a bound on
the window transform of the derivative. Together with `Annihilator.mellinWindow_deriv2`'s exact
multiplier identity (`mellinWindow (g'') ρ = (ρ−½)²·mellinWindow g ρ`), iterated `k` times,
this converts derivative order into Mellin decay at the EXPLICIT rate above — the "dress the
amplitude" route, at last carrying its rate in its statement. -/

/-- `‖mellinWindow g ρ‖` is bounded by the drift-tilted `L¹` norm of `g` at drift
`c = ρ.re − ½` — unconditional (`norm_integral_le_integral_norm` needs no integrability). -/
theorem norm_mellinWindow_le_integral_abs_mul_exp (g : ℝ → ℝ) (ρ : ℂ) :
    ‖mellinWindow g ρ‖ ≤ ∫ w : ℝ, |g w| * Real.exp ((ρ.re - 1 / 2) * w) := by
  unfold mellinWindow
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) (le_of_eq ?_)
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- **Item (iii) in Mellin form**: the taper window's `k`-th derivative has window transform
bounded, at every `ρ`, by the SAME two explicit constants, at drift `c = ρ.re − ½`. This is the
shape the `2k`-fold multiplier route consumes: no `∃C`, and the `a`-rate `e^{(ρ.re−½±β)²/(4a)}`
is on the page. -/
theorem norm_mellinWindow_iteratedDeriv_taperWindow_le
    (a μ β : ℝ) (k : ℕ) (x : ℝ) (hx : 1 < x) (ρ : ℂ)
    (ha : 0 < a) (hβ : 0 < β) (hL : 2 * taperδ ≤ Real.log x)
    (Mt : ℕ → ℝ) (hMt0 : ∀ n, 0 ≤ Mt n)
    (hMt : ∀ (n : ℕ) (K w : ℝ), |iteratedDeriv n (taper K) w| ≤ Mt n) :
    ‖mellinWindow (iteratedDeriv k (taperWindow a μ x hx)) ρ‖
      ≤ mainConst a μ (ρ.re - 1 / 2) β k
        + 2 * taperδ * annulusConst a μ (ρ.re - 1 / 2) (Real.log x) k Mt :=
  le_trans (norm_mellinWindow_le_integral_abs_mul_exp _ ρ)
    (integral_abs_iteratedDeriv_taperWindow_mul_exp_le a μ (ρ.re - 1 / 2) β k x hx ha hβ hL
      Mt hMt0 hMt)

/-! ## Axiom audit (project convention: printed in-file, cf. `PoleTerms.lean`) -/

#print axioms cosGaussWin_contDiff
#print axioms integral_gaussDrift_closed
#print axioms pow_le_factorial_div_pow_mul_exp
#print axioms exp_mul_abs_le
#print axioms cgCoeff_nonneg
#print axioms abs_iteratedDeriv_cosGaussWin_le
#print axioms annulusConst_nonneg
#print axioms integrable_domFun
#print axioms integral_domFun
#print axioms abs_iteratedDeriv_taperWindow_mul_exp_le
#print axioms integral_abs_iteratedDeriv_taperWindow_mul_exp_le
#print axioms taper_iteratedDeriv_uniform_bound
#print axioms exists_uniform_taperWindow_L1_drift_bound
#print axioms norm_mellinWindow_le_integral_abs_mul_exp
#print axioms norm_mellinWindow_iteratedDeriv_taperWindow_le

end RiemannHypothesis.TaperDrift
