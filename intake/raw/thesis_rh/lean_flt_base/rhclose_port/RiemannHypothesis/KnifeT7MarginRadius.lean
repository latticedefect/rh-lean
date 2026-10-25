import RiemannHypothesis.KnifeT7Margin

/-!
# KnifeT7MarginRadius — the cutoff-transfer bound at an ARBITRARY dial radius

**Rebuild-rule search (SHOWN):** stands entirely on `RiemannHypothesis.KnifeT7Margin`
(`marginCutoffRadius`/`marginWindowLevel`'s own `n₀ = |σ₀|/(2a) + C₁/√a` recipe,
generalized here to an arbitrary radius `n`), `RiemannHypothesis.KnifeConstruction`
(`gaussTail_drift_bound`, `mellinWindow_detunedWindow_cutoff_bound`,
`integrable_gaussTail`, `Payment.mirrorBump`), `RiemannHypothesis.ExplicitFormulaWindows`
(`mellinWindow`). No further corpus/Mathlib search needed: the algebra below is the
SAME triangle/monotonicity chain `KnifeT7Margin.mellinWindow_detunedWindow_error_bound_
explicit` already runs, merely un-pinned from the specific `C₁/√a` slack choice.

## Motivation (H3d dispatch, 2026-07-11 — "build the beam")

`KnifeConstruction.gaussTail_drift_bound`'s own hypothesis is the INEQUALITY
`|c|/(2a) < n` — the cutoff radius `n₀` it needs is a LOWER bound, not a forced
value. `KnifeT7Margin.marginCutoffRadius σ₀ a C₁ := |σ₀|/(2a) + C₁/√a` is ONE
valid choice (parametrized by a free slack `C₁`), but NOT the only one: the dial
`n := 1/a` ALSO clears the hypothesis whenever `|σ₀| < 2` (in particular always,
since the standing strip bound gives `|σ₀| < 1/2`), with NO free parameter and a
UNIFORMLY VALID (not just eventually-in-`a`) window-level choice `x := exp(2/a+1)`.
This file builds the cutoff-transfer bound (`KnifeT7Margin` Part 2's own content)
at this GENERAL radius `n`, additively — `KnifeT7Margin.lean` itself is untouched,
its own `marginCutoffRadius`-pinned theorems stand exactly as proved. The `n = 1/a`
instance is recorded in closed form (`marginErrorBoundAt_inv_eq`): the resulting
error bound is `(2/(2-|σ₀|))·exp((|σ₀|-1)/a)` — DECAYING (not growing) as `a → 0⁺`
whenever `|σ₀| < 1`, in particular always on the strip — a genuinely SHARPER
cutoff-transfer bound than the ORIGINAL `marginErrorBound`'s `exp(σ₀²/(4a))`
(which GROWS as `a → 0⁺` for any fixed `σ₀ ≠ 0`), confirming H3c's hole-(i)
diagnosis: `hEim` was never structurally forced to fail at small `a` — the OLD
`marginCutoffRadius` choice merely never tried the smaller dial.
-/

namespace RiemannHypothesis

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi

/-! ## Part 1 — the window level at an arbitrary radius `n` -/

/-- The window level built from an ARBITRARY radius `n` (the `x = e^{2n+1}`
recipe, un-pinned from `marginCutoffRadius`). -/
noncomputable def windowLevelAt (n : ℝ) : ℝ := Real.exp (2 * n + 1)

theorem one_lt_windowLevelAt (n : ℝ) (hn : -(1 / 2) < n) : 1 < windowLevelAt n := by
  unfold windowLevelAt
  exact Real.one_lt_exp_iff.mpr (by linarith)

/-- The radius `n` always clears `mirrorBump`'s own inner taper radius `rIn` —
UNCONDITIONALLY in `n` (the SAME `min(·, 3/20) ≤ 3/20` argument
`KnifeT7Margin.marginCutoffRadius_le_rIn` runs, generalized: it never actually used
anything about `marginCutoffRadius` beyond its role as the `n` plugged into
`x := exp(2n+1)`). -/
theorem windowLevelAt_le_rIn (n : ℝ) (hx : 1 < windowLevelAt n) :
    n ≤ (Payment.mirrorBump (windowLevelAt n) hx).rIn := by
  show n ≤ Real.log (windowLevelAt n) / 2 - min (Real.log (windowLevelAt n) / 4) (3 / 20)
  have hlog : Real.log (windowLevelAt n) = 2 * n + 1 := by
    unfold windowLevelAt; exact Real.log_exp _
  rw [hlog]
  have hmin : min ((2 * n + 1) / 4) (3 / 20 : ℝ) ≤ 3 / 20 := min_le_right _ _
  linarith

/-! ## Part 2 — the cutoff-transfer bound at radius `n` (KnifeT7Margin Part 2's
content, un-pinned from `marginCutoffRadius`) -/

/-- The explicit error bound at an arbitrary radius `n` — exactly
`KnifeConstruction.gaussTail_drift_bound`'s own closed form at `c := ρ₀.re - 1/2`,
named so the transfer theorem below has a clean statement. -/
noncomputable def marginErrorBoundAt (ρ₀ : ℂ) (a n : ℝ) : ℝ :=
  (1 / (a * (n - |ρ₀.re - 1 / 2| / (2 * a)))) * Real.exp ((ρ₀.re - 1 / 2) ^ 2 / (4 * a))
    * Real.exp (-a * (n - |ρ₀.re - 1 / 2| / (2 * a)) ^ 2)

/-- **The cutoff-transfer bound at an arbitrary dial radius `n`** — `KnifeT7Margin.
mellinWindow_detunedWindow_error_bound_explicit`'s SAME proof (widen the domain from
`mirrorBump`'s own `rIn` down to `n`, `Windowlevel_le_rIn`; apply `gaussTail_drift_
bound` at `n`), re-run verbatim with `n` free instead of pinned to
`marginCutoffRadius σ₀ a C₁`. -/
theorem mellinWindow_detunedWindow_error_bound_at_radius
    (ρ₀ : ℂ) (a n : ℝ) (ha : 0 < a) (μ : ℝ)
    (hn : |ρ₀.re - 1 / 2| / (2 * a) < n) (hx : 1 < windowLevelAt n) :
    ‖mellinWindow (detunedWindow a μ (windowLevelAt n) hx) ρ₀
        - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ marginErrorBoundAt ρ₀ a n := by
  set x : ℝ := windowLevelAt n with hxdef
  have hcut := mellinWindow_detunedWindow_cutoff_bound a μ x hx ha ρ₀
  have hrIn : n ≤ (Payment.mirrorBump x hx).rIn := windowLevelAt_le_rIn n hx
  set S : Set ℝ := {w : ℝ | (Payment.mirrorBump x hx).rIn < |w|} with hSdef
  set T : Set ℝ := {w : ℝ | n < |w|} with hTdef
  have hsubset : S ⊆ T := by
    intro w hw
    show n < |w|
    exact lt_of_le_of_lt hrIn hw
  have hTint : IntegrableOn (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w)) T
      := (integrable_gaussTail a ha (ρ₀.re - 1/2)).integrableOn
  have hTnnPt : ∀ w : ℝ, (0:ℝ) ≤ Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) :=
    fun w => by positivity
  have hTnn : (0 : ℝ → ℝ) ≤ᶠ[ae (MeasureTheory.volume.restrict T)]
      (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w)) :=
    Filter.Eventually.of_forall hTnnPt
  have hmono : (∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w))
      ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) :=
    setIntegral_mono_set hTint hTnn hsubset.eventuallyLE
  have hdrift := gaussTail_drift_bound a (ρ₀.re - 1/2) n ha hn
  calc ‖mellinWindow (detunedWindow a μ x hx) ρ₀ - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ ∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hcut
    _ ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hmono
    _ ≤ marginErrorBoundAt ρ₀ a n := hdrift

/-! ## Part 3 — the `n := 1/a` dial: BOTH hypotheses hold UNCONDITIONALLY on the
strip (`|σ₀| < 1/2 < 2`), and the resulting error bound has an EXPLICIT CLOSED
FORM that DECAYS as `a → 0⁺` (the exact opposite behaviour of the OLD
`marginErrorBound`'s `exp(σ₀²/(4a))`, which grows). -/

theorem lt_inv_of_abs_shift_lt_two (a : ℝ) (ha : 0 < a) {c : ℝ} (hc : |c| < 2) :
    |c| / (2 * a) < 1 / a := by
  rw [div_lt_div_iff₀ (by positivity) ha]
  nlinarith [hc]

theorem one_lt_windowLevelAt_inv (a : ℝ) (ha : 0 < a) : 1 < windowLevelAt (1 / a) := by
  have h : (0 : ℝ) < 1 / a := by positivity
  exact one_lt_windowLevelAt (1 / a) (by linarith)

/-- **The dial radius `n := 1/a` closed form.** Whenever `|σ₀| < 2` (in
particular always, from the standing strip bound `|σ₀| < 1/2`), the error bound
at this radius collapses to `(2/(2-|σ₀|))·exp((|σ₀|-1)/a)` — an EXPLICIT,
`a`-DECAYING (for `|σ₀| < 1`) closed form, matching H3c's hole-(i) prediction. -/
theorem marginErrorBoundAt_inv_eq (ρ₀ : ℂ) (a : ℝ) (ha : 0 < a)
    (hσ : |ρ₀.re - 1 / 2| < 2) :
    marginErrorBoundAt ρ₀ a (1 / a)
      = (2 / (2 - |ρ₀.re - 1 / 2|)) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) := by
  unfold marginErrorBoundAt
  set c : ℝ := |ρ₀.re - 1 / 2| with hcdef
  have hane : a ≠ 0 := ha.ne'
  have h2c : (2 : ℝ) - c ≠ 0 := by
    intro h
    apply hσ.ne
    linarith [h]
  have hsq : (ρ₀.re - 1 / 2) ^ 2 = c ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hprefactor : 1 / (a * (1 / a - c / (2 * a))) = 2 / (2 - c) := by
    field_simp
  have hexp : c ^ 2 / (4 * a) + -a * (1 / a - c / (2 * a)) ^ 2 = (c - 1) / a := by
    field_simp
    ring
  rw [hprefactor, mul_assoc, ← Real.exp_add, hexp]

end RiemannHypothesis
