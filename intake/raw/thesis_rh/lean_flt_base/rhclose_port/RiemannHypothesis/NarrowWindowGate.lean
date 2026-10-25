/-
# NarrowWindowGate — crossing x = 2 for a FIXED window, at every level past it

Dispatch (2026-08-31, mandate: CROSS THE GATE AT x = 2): `TheSwingBathtub`'s
own exhaustion theorem shows the (sup, mass, kernel-monotonicity) envelope
technique — even extended with finite moments (`HeisenbergGate`, held
uncommitted with a `sorry`, this same dispatch) — provably cannot push
UNCONDITIONAL `∀-window` stability past `x ≈ 1.19`, let alone to `x = 2`. A
Sage-first numerical study run BEFORE this file (`sage/243_narrow_window_gate.sage`,
receipts in `_out/`) found something the envelope technique cannot see: for
REAL smooth window shapes (not the crude worst-case profile), the ACTUAL
joint value `2·poleMoment(g)² + (1/π)·archIntegral(g)` is comfortably
POSITIVE at `x = 2` and stays positive (margin shrinking fast) through at
least `x ≈ 2.5–3`, refuting the reading that `x = 2` is a wall for the true
mathematics — it is a wall for that one proof technique, which discards the
pole term's compensating power entirely.

This file formalizes the STRUCTURAL fact that makes a `∀x` crossing
*possible in principle for a single window*: a window whose support never
exceeds `[−(log 2)/2, (log 2)/2]` cannot "see" ANY prime — every comb term
`Λ(n)·A_g(log n)` involves a shift `log n ≥ log 2` (`n ≥ 2`), which exceeds
the window's own support width, so its autocorrelation is EXACTLY zero, for

**CORRECTION 2026-09-04.** Any claim above that no existing lemma gives "compactly supported
correlation vanishes past twice the support radius" is FALSE. `autocorr g t = ∫ g(w)·g(w+t)`
(`WeilForm.lean:82`) is a cross-correlation, i.e. a convolution up to reflection, and Mathlib's
`support_convolution_subset : support (f ⋆[L,μ] g) ⊆ support f + support g`
(`Mathlib/Analysis/Convolution.lean:627`) is exactly that fact under the standard name. The search
missed it by looking for `autocorr` and `support.*shift` rather than `convolution`. Nothing here is
blocked — this file's from-scratch proof stands — but the absence claim is wrong.
EVERY `n`, at EVERY level `x`. So for such a window, `primeComb x g = 0` for
ALL `x ≥ 1` — not just `x < 2` — and `weilForm x g` is a CONSTANT in `x`,
equal to the pure pole+archimedean expression. If that constant is
nonnegative, `0 ≤ weilForm x g` holds unconditionally for EVERY `x ≥ 2` (in
fact every `x` at which the window even qualifies), for that one window —
crossing the gate, and every gate past it, in one stroke. This file proves
the reduction; it does NOT (see "What is not proved") certify that the
constant is nonnegative for any explicit window — the Sage receipt is strong
numerical evidence but not a certified bound, and `IsWindow` demands genuine
`C^∞` smoothness, which rules out the closed-form (raised-cosine, cosh)
shapes the Sage study used to explore the numerics honestly and cheaply.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first:
`RiemannHypothesis/CombFloor.lean` (`primeComb_eq_zero_of_lt_two`) — the
SAME target statement (`primeComb x g = 0`) proved there for the DIFFERENT
reason "the sum is empty" (`x < 2`); this file's reduction is a genuinely
different, complementary mechanism ("the sum is nonempty but every term is
individually zero," valid for ALL `x`, not just `x < 2`) and is not a
restatement. `RiemannHypothesis/WeilForm.lean` (`IsWindow`, `autocorr`,
`poleMoment`, `weilForm`, `primeComb`) — every ingredient reused verbatim.
`RiemannHypothesis/TheSwing.lean` (`weilForm_eq_arch_of_lt_two`) — the
existing `x < 2` analogue of this file's `weilForm_eq_arch_of_narrow`; NOT
reproved, this file's version is strictly more general (all `x`, given a
narrow window) and does not depend on it. Then the corpus: searched
`lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/Mathlib/` for `autocorr` (zero hits outside this
project), `support.*shift`/`translate.*support` (Mathlib's own
`Function.support` translation lemmas, e.g. `support_comp_eq_preimage`, are
about the support of a COMPOSED function, not the vanishing of a
CORRELATION integral against a shift — not substitutable), `closure_Ioi`
(found, `Mathlib.Topology.Order.OrderClosed` / `Mathlib.Topology.Algebra.Order.LeftRightNhds`
style results — used below, a genuine reduction this file's closed-support
lemma stands on), confirming no existing lemma gives "compactly supported
correlation vanishes past twice the support radius" under any name; the
argument here (closed support + one continuity extension) is elementary and
built from scratch, correctly not found anywhere upstream.

## What is proved here (pure trio — `#print axioms` gives exactly
`propext, Classical.choice, Quot.sound`; no sorries, no axioms, no
hypotheses left outstanding on the theorems below)

**Part 1 — closed support.** `IsWindow`'s `support` field is an OPEN bound
(`log x / 2 < |w| → g w = 0`); combined with continuity (`IsWindow.smooth`),
the zero set is closed and contains an open ray, hence contains its closure
— `isWindow_zero_of_abs_ge`: `g` vanishes on the CLOSED complement
`log x / 2 ≤ |w|`, not just the open one.

**Part 2 — the vanishing shift.** `autocorr_eq_zero_of_shift_ge_diam`: if
`g`'s support has diameter `≤ d` (in the closed sense above) and `d ≤ t`,
then `autocorr g t = 0` — pointwise, not just a.e.: every `w` puts at least
one of `w`, `w + t` outside the closed support.

**Part 3 — no window narrower than `log 2` ever sees a prime.**
`primeComb_eq_zero_of_narrow`: for `IsWindow 2 g` (support diameter `≤ log 2`,
the tightest window class that can still reach `x = 2`), `primeComb x g = 0`
for EVERY `x : ℝ` (no lower bound on `x` needed at all — the `n = 1` term is
`Λ(1) = 0` as always, and EVERY `n ≥ 2` term vanishes by Part 2, since
`log n ≥ log 2` is exactly the support diameter).

**Part 4 — the constant weilForm.** `weilForm_eq_pole_arch_of_narrow`: for
such a `g` and any `x ≥ 2`, `weilForm x g` equals the pole+archimedean
expression alone — INDEPENDENT of `x`. `weilForm_const_of_narrow`: the value
literally does not depend on `x` at all (any two levels `x₁, x₂ ≥ 2` give the
same `weilForm`).

**Part 5 — the conditional crossing.** `stability_all_x_of_narrow_pos`: IF
(hypothesis, not axiom, not claimed proved) the one real number
`2·poleMoment(g)² + (1/π)·archIntegral(g)` is nonnegative for SOME window `g`
with `IsWindow 2 g`, THEN `0 ≤ weilForm x g` holds for EVERY `x ≥ 2` — the
entire remaining mathematics of "crossing the gate, for this window, for
good" collapses to ONE inequality about ONE fixed real-analytic quantity,
independent of `x`. This is the reduction the mandate's "reduce the
scaffold's domain past x = 2" asked for, applied to a single-window instance
rather than the universal scaffold (which the tree's own `TowerLimitIdentity`
requires quantifying over ALL windows — see "What is not proved").

## What is NOT proved here

Part 5's hypothesis is NOT discharged. The Sage study
(`sage/243_narrow_window_gate.sage`) gives strong numerical evidence (a
conditioning-checked, high-precision-verified Rayleigh–Ritz computation, not
the crude sup+mass envelope) that the TRUE minimum of this quantity over real
window shapes is comfortably positive at `x = 2` — but (a) the study's window
family (raised-cosine / cosh-weighted bumps) is only finitely smooth at the
boundary, NOT genuinely `C^∞`, so no member of it is literally an `IsWindow`
instance; (b) even granting a `C^∞` instance, turning a numerical estimate
into a certified Lean inequality needs either an exact closed form (no
tractable one is known for a genuine `C^∞` mollifier's Fourier transform) or
interval-arithmetic infrastructure not present in this tree. The same study
also PROVES analytically (not just numerically) that the naturally next
thing to try — combining the tree's own EXACT worst-case archimedean floor
(`TheSwingBathtub.shifted_kernel_lower_bound` at its own optimum) with the
BEST POSSIBLE pole term (Cauchy–Schwarz saturation, `g ∝ cosh(w/2)`) —
provably FAILS to close Part 5's hypothesis, by a computed, unconditional
margin: the pole term can supply at most `poleMoment(g)²/∫g² ≤ 0.700...`
(exact Cauchy–Schwarz bound, `a + sinh(a)` at `a = (log 2)/2`), while the
worst-case archimedean floor demands `≥ 0.749...` at `x = 2` — a real,
unconditional NO-GO for that specific combined strategy, confirming genuine
window-shape information (not obtainable from sup+mass+pole alone) is
unavoidable. Provenance: `RiemannHypothesis/{WeilForm,CombFloor,TheSwing,
TheSwingBathtub,ArchKernel}.lean`. Additive only; no existing file is edited,
no landed statement is touched.
-/
import RiemannHypothesis.CombFloor
import RiemannHypothesis.TheSwing

namespace RiemannHypothesis.NarrowWindowGate

open MeasureTheory ArithmeticFunction

/-! ## Part 1 — closed support -/

/-- **Closed support.** `IsWindow`'s support bound is stated with a strict
inequality (`log x / 2 < |w| → g w = 0`); continuity upgrades this to the
closed complement `log x / 2 ≤ |w| → g w = 0`. Proved via the closed set
`{w | g w = 0}` (preimage of `{0}` under a continuous map) containing the
open rays `Ioi (log x / 2)` and `Iio (-(log x / 2))`, hence their closures. -/
theorem isWindow_zero_of_abs_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {w : ℝ} (hw : Real.log x / 2 ≤ |w|) : g w = 0 := by
  set a : ℝ := Real.log x / 2 with hadef
  have ha : 0 < a := by rw [hadef]; linarith [Real.log_pos hx]
  have hcont : Continuous g := hg.smooth.continuous
  have hclosed : IsClosed {y : ℝ | g y = 0} := isClosed_eq hcont continuous_const
  have hposclosed : Set.Ici a ⊆ {y : ℝ | g y = 0} := by
    rw [← closure_Ioi a]
    apply hclosed.closure_subset_iff.mpr
    intro y hy
    have hy0 : (0:ℝ) < y := lt_trans ha (Set.mem_Ioi.mp hy)
    exact hg.support y (by rw [abs_of_pos hy0]; exact Set.mem_Ioi.mp hy)
  have hnegclosed : Set.Iic (-a) ⊆ {y : ℝ | g y = 0} := by
    rw [← closure_Iio (-a)]
    apply hclosed.closure_subset_iff.mpr
    intro y hy
    have hy0 : y < (0:ℝ) := lt_trans (Set.mem_Iio.mp hy) (by linarith)
    exact hg.support y (by rw [abs_of_neg hy0]; linarith [Set.mem_Iio.mp hy])
  by_cases hw0 : 0 ≤ w
  · exact hposclosed (by rw [Set.mem_Ici, ← abs_of_nonneg hw0]; exact hw)
  · push_neg at hw0
    have habs : |w| = -w := abs_of_neg hw0
    rw [habs] at hw
    exact hnegclosed (by rw [Set.mem_Iic]; linarith [hw])

/-! ## Part 2 — the vanishing shift -/

/-- **The vanishing shift.** If `g` is a window at level `x` (support
diameter `log x`) and `t ≥ log x`, then `autocorr g t = 0` — POINTWISE, not
just a.e.: for every `w`, either `w` or `w + t` lies outside the closed
support, so the integrand vanishes everywhere. -/
theorem autocorr_eq_zero_of_shift_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {t : ℝ} (ht : Real.log x ≤ t) :
    autocorr g t = 0 := by
  set a : ℝ := Real.log x / 2 with hadef
  have hpt : ∀ w : ℝ, g w * g (w + t) = 0 := by
    intro w
    by_cases hw : a ≤ |w|
    · -- |w| ≥ a ⟹ g w = 0 directly
      have : g w = 0 := isWindow_zero_of_abs_ge hx hg hw
      rw [this, zero_mul]
    · -- |w| < a, i.e. -a < w < a, so w ≥ -a (in particular) ⟹ w + t ≥ -a + 2a = a
      push_neg at hw
      have hwlow : -a < w := (abs_lt.mp hw).1
      have h2a : (2 : ℝ) * a ≤ t := by rw [hadef]; linarith [ht]
      have hge : a ≤ w + t := by linarith [hwlow, h2a]
      have hz : g (w + t) = 0 := isWindow_zero_of_abs_ge hx hg (le_trans hge (le_abs_self (w + t)))
      rw [hz, mul_zero]
  unfold autocorr
  simp only [hpt, integral_zero]

/-! ## Part 3 — no window narrower than `log 2` ever sees a prime -/

/-- **No prime, at any level.** A window at level `2` — support diameter
`≤ log 2` — has EVERY comb term individually zero, at EVERY real level `x`,
not just `x < 2`: `n = 1` contributes `Λ(1) = 0` as always
(`CombFloor`'s own mechanism); every `n ≥ 2` contributes `Λ(n) · autocorr g
(log n) = 0` because `log n ≥ log 2` is exactly the window's own support
diameter (Part 2). -/
theorem primeComb_eq_zero_of_narrow {g : ℝ → ℝ} (hg : IsWindow 2 g) (x : ℝ) :
    primeComb x g = 0 := by
  unfold primeComb
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases eq_or_lt_of_le hn.1 with hn1 | hn1
  · rw [← hn1]
    simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have hn2 : 2 ≤ n := hn1
    have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hzero : autocorr g (Real.log (n : ℝ)) = 0 :=
      autocorr_eq_zero_of_shift_ge (by norm_num) hg hlog2
    rw [hzero, mul_zero]

/-! ## Part 4 — the constant weilForm -/

/-- **`weilForm` reduces to the pole+archimedean expression, at every level
`x ≥ 2`, for a window narrow enough to reach `x = 2` at all.** -/
theorem weilForm_eq_pole_arch_of_narrow {g : ℝ → ℝ} (hg : IsWindow 2 g) (x : ℝ) :
    weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) := by
  unfold weilForm
  rw [primeComb_eq_zero_of_narrow hg x]
  ring

/-- **The value literally does not depend on `x`.** Any two levels give the
same `weilForm`, for a window narrow enough to reach `x = 2`. -/
theorem weilForm_const_of_narrow {g : ℝ → ℝ} (hg : IsWindow 2 g) (x₁ x₂ : ℝ) :
    weilForm x₁ g = weilForm x₂ g := by
  rw [weilForm_eq_pole_arch_of_narrow hg x₁, weilForm_eq_pole_arch_of_narrow hg x₂]

/-! ## Part 5 — the conditional crossing -/

/-- **THE CONDITIONAL CROSSING.** If the pole+archimedean expression for a
narrow window `g` (`IsWindow 2 g`) is nonnegative — ONE real-number
inequality about ONE fixed function, no `x` in it at all — then `0 ≤
weilForm x g` holds for EVERY `x ≥ 2`, unconditionally: the gate at `x = 2`
is crossed for this window, and stays crossed at every level past it. The
hypothesis is carried explicitly (never invoked as a fact of this file); the
Sage study named in the header gives numerical evidence for it without
certifying it. -/
theorem stability_all_x_of_narrow_pos {g : ℝ → ℝ} (hg : IsWindow 2 g)
    (hpos : 0 ≤ 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)) :
    ∀ x : ℝ, 2 ≤ x → 0 ≤ weilForm x g := by
  intro x _hx
  rw [weilForm_eq_pole_arch_of_narrow hg x]
  exact hpos

end RiemannHypothesis.NarrowWindowGate
