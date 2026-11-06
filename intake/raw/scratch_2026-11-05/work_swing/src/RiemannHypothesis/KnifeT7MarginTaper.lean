import RiemannHypothesis.KnifeT7MarginRadius
import RiemannHypothesis.TaperWindow

/-!
# KnifeT7MarginTaper — `KnifeT7MarginRadius`'s cutoff-transfer bound, ported to `taperWindow`

**Rebuild-rule search (SHOWN):** stands on `RiemannHypothesis.KnifeT7MarginRadius`
(`windowLevelAt`, `one_lt_windowLevelAt`, `marginErrorBoundAt`, `lt_inv_of_abs_shift_lt_two`,
`one_lt_windowLevelAt_inv`, `marginErrorBoundAt_inv_eq` — all reused UNCHANGED below, since
none of their statements mention `detunedWindow`/`Payment.mirrorBump` at all: they are pure
`(a, n, ρ₀)` real-algebra, window-family-agnostic), `RiemannHypothesis.TaperWindow`
(`taper`, `taperδ`, `taper_contDiff`/`_even`/`_eq_one`/`_support`/`_nonneg`/`_le_one`,
`taperWindow`, `isWindow_taperWindow` — the H3e "piece (1)/(2)" interface this file's own
docstring in `AnnihilatorAssembly.lean` names as sufficient), `RiemannHypothesis.KnifeConstruction`
(`cosGaussWin`, `integrable_gaussChar`, `integrable_gaussTail`, `gaussTail_drift_bound`,
`mellinWindow_detunedWindow_cutoff_bound` — read IN FULL as the template this file's own
`mellinWindow_taperWindow_cutoff_bound` transliterates), `RiemannHypothesis.ExplicitFormulaWindows`
(`mellinWindow`), `RiemannHypothesis.WeilForm` (`IsWindow`, fields `smooth`/`even`/`support`).
Mathlib search (loogle/leansearch, terms: "HasCompactSupport.of_support_subset",
"a continuous function whose support is contained in a compact set has compact support",
"Function.support ?f ⊆ ?s → HasCompactSupport ?f"): `HasCompactSupport.intro`
(`Mathlib.Topology.Algebra.Support`, `IsCompact K → (∀ x ∉ K, f x = 0) → HasCompactSupport f`)
supplies exactly the missing "`taper` has compact support" fact (§ below,
`taper_hasCompactSupport`) that `Payment.mirrorBump` got for free as a `ContDiffBump`
structure field (`.hasCompactSupport`) but `taper` — being a bare `Real.smoothTransition`
product, not a `ContDiffBumpBase` term — does not carry natively; `HasCompactSupport.mul_left`/
`isCompact_Icc` (also confirmed present, standard Mathlib) close the rest. No further
Mathlib/corpus search needed: everything else below is the SAME triangle/monotonicity/Leibniz
bookkeeping `KnifeConstruction.lean`/`KnifeT7MarginRadius.lean` already run.

## Verdict on the H3e item (iv) transport claim

**Mostly confirmed, with one precise correction.** Of `KnifeT7MarginRadius.lean`'s
declarations, only TWO genuinely mention the window family and need porting:
`windowLevelAt_le_rIn` (→ `windowLevelAt_le_taperFlatRadius` below) and
`mellinWindow_detunedWindow_error_bound_at_radius` (→
`mellinWindow_taperWindow_error_bound_at_radius` below); the other four
(`windowLevelAt`, `one_lt_windowLevelAt`, `marginErrorBoundAt`, `lt_inv_of_abs_shift_lt_two`,
`one_lt_windowLevelAt_inv`, `marginErrorBoundAt_inv_eq` — six, not four; none of them
reference `detunedWindow`/`mirrorBump`) are pure `(a, n, ρ₀)` algebra and are simply REUSED
from `KnifeT7MarginRadius.lean` here, unchanged, with no new declaration needed.

The docstring's claim that the five lemmas "consume only the bump-interface facts
`taper_eq_one`/`_support`/`_le_one`/`_contDiff`/`_even` … plus Gaussian algebra" is TRUE, but
incomplete in one respect worth naming precisely: `mellinWindow_detunedWindow_error_bound_at_radius`'s
own proof does not consume `Payment.mirrorBump`'s interface directly — it consumes it THROUGH
`KnifeConstruction.mellinWindow_detunedWindow_cutoff_bound`, a ~115-line theorem in
`KnifeConstruction.lean` (not one of the five named declarations, and not mentioned in the H3e
docstring) that is where the actual bump-interface consumption happens. Porting the error-bound
theorem therefore REQUIRES first porting this cutoff-bound theorem — an extra, unnamed
prerequisite. Concretely this dispatch found that prerequisite DOES transport cleanly, using
only the promised `taper_*` facts plus one small derived fact
(`taper_hasCompactSupport`, itself a two-line consequence of `taper_support` via
`HasCompactSupport.intro`, standing in for `Payment.mirrorBump`'s free `.hasCompactSupport`
structure field) — so the H3e docstring's prediction holds, but the honest accounting names
`mellinWindow_taperWindow_cutoff_bound` as a real, separate, ~115-line piece of work the
docstring's "(iv)" bullet did not itself enumerate.

`windowLevelAt_le_rIn`'s taper analogue is in fact SIMPLER than the original: `Payment.mirrorBump`'s
flat radius is `rIn = L/2 - min(L/4, 3/20)` (a `min`, since `Payment.mirrorBump`'s width shrinks
for small `L`), forcing a case-style `min_le_right` argument; `taper`'s flat radius is the
UNCONDITIONAL `L/2 - taperδ` (no `min` — `taperδ = 3/20` is fixed regardless of `L`), so the
analogous inequality `n ≤ Real.log (windowLevelAt n) / 2 - taperδ` reduces to one `linarith`
call with no case split, and needs no `hx : 1 < windowLevelAt n` hypothesis at all (unlike the
original, which needed `hx` only to construct the `Payment.mirrorBump (windowLevelAt n) hx` term
whose `.rIn` field appears in the statement — `taper` carries no such precondition).
-/

namespace RiemannHypothesis

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi

/-! ## Part 0 — the missing compact-support fact for `taper`

`Payment.mirrorBump` is a `ContDiffBump` term and gets `.hasCompactSupport` for free as a
structure field. `taper` is a bare product of two `Real.smoothTransition` reparametrizations
and carries no such field — but `taper_support` (`TaperWindow.lean:107`) supplies exactly the
qualitative fact `HasCompactSupport.intro` needs. -/

/-- **`taper L` has compact support**, contained in `Set.Icc (-(L/2)) (L/2)`. The taper
analogue of `(Payment.mirrorBump x hx).hasCompactSupport`. -/
theorem taper_hasCompactSupport (L : ℝ) : HasCompactSupport (taper L) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(L / 2)) (b := L / 2)) (fun w hw => ?_)
  apply taper_support
  by_contra hcon
  exact hw (abs_le.mp (not_lt.mp hcon))

/-! ## Part 1 — the cutoff-transfer bound, `taperWindow` version

The taper analogue of `KnifeConstruction.mellinWindow_detunedWindow_cutoff_bound`
(`KnifeConstruction.lean:1092`), read in full and transliterated factor for factor: every
`Payment.mirrorBump`-interface use (`.rIn`, `.contDiff`/`.neg` via `IsWindow.smooth`/`.even`,
`.hasCompactSupport`, `.le_one`/`.nonneg`, `.one_of_mem_closedBall`) is replaced by its `taper`
counterpart (`Real.log x / 2 - taperδ`, `isWindow_taperWindow`, `taper_hasCompactSupport`,
`taper_le_one`/`taper_nonneg`, `taper_eq_one`). NOT one of the H3e docstring's named five
lemmas, but the load-bearing prerequisite the error-bound theorem below actually calls. -/

theorem mellinWindow_taperWindow_cutoff_bound (a μ x : ℝ) (hx : 1 < x) (ha : 0 < a) (ρ : ℂ) :
    ‖mellinWindow (taperWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖
      ≤ ∫ w in {w : ℝ | Real.log x / 2 - taperδ < |w|},
          Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w) := by
  have hσre : ∀ w : ℝ, ((ρ - 1 / 2) * (w : ℂ)).re = (ρ.re - 1/2) * w := by
    intro w
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have hSmeas : MeasurableSet {w : ℝ | Real.log x / 2 - taperδ < |w|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hG0int :
      Integrable (fun w : ℝ => (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    have hpt : ∀ w : ℝ, (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        = (1/2) * ((Real.exp (-a * w ^ 2) : ℂ) * Complex.exp ((ρ - 1/2 + μ*Complex.I) * (w:ℂ)))
          + (1/2) * ((Real.exp (-a * w ^ 2) : ℂ)
              * Complex.exp ((ρ - 1/2 - μ*Complex.I) * (w:ℂ))) := by
      intro w
      rw [cosGaussWin_apply]
      have e1 : Complex.exp ((ρ - 1/2 + (μ:ℂ)*Complex.I) * (w:ℂ))
          = Complex.exp ((ρ-1/2)*(w:ℂ)) * Complex.exp (((μ*w:ℝ):ℂ)*Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp ((ρ - 1/2 - (μ:ℂ)*Complex.I) * (w:ℂ))
          = Complex.exp ((ρ-1/2)*(w:ℂ)) * Complex.exp (-((μ*w:ℝ):ℂ)*Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, e1, e2]
      ring
    refine Integrable.congr ?_ (ae_of_all _ (fun w => (hpt w).symm))
    exact ((integrable_gaussChar a ha (ρ - 1/2 + μ*Complex.I)).const_mul _).add
      ((integrable_gaussChar a ha (ρ - 1/2 - μ*Complex.I)).const_mul _)
  have hg_window := isWindow_taperWindow a μ x hx
  have hFint : Integrable
      (fun w : ℝ => (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    have hcont : Continuous
        (fun w : ℝ => (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) :=
      (Complex.continuous_ofReal.comp hg_window.smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hgcs : HasCompactSupport (taperWindow a μ x hx) := by
      show HasCompactSupport (fun w => cosGaussWin a μ w * taper (Real.log x) w)
      exact HasCompactSupport.mul_left (taper_hasCompactSupport (Real.log x))
    have hcs : HasCompactSupport
        (fun w : ℝ => (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) :=
      HasCompactSupport.mul_right (hgcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    exact hcont.integrable_of_hasCompactSupport hcs
  set F : ℝ → ℂ := fun w =>
    ((cosGaussWin a μ w * (taper (Real.log x) w - 1) : ℝ) : ℂ)
      * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) with hFdef
  have hFeq : ∀ w : ℝ, F w
      = (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        - (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := by
    intro w
    simp only [hFdef]
    rw [taperWindow_apply, ← sub_mul]
    congr 1
    push_cast
    ring
  have hDG : mellinWindow (taperWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ
      = ∫ w : ℝ, F w := by
    have hD' : mellinWindow (taperWindow a μ x hx) ρ
        = ∫ w, (taperWindow a μ x hx w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := rfl
    have hG' : mellinWindow (cosGaussWin a μ) ρ
        = ∫ w, (cosGaussWin a μ w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)) := rfl
    rw [hD', hG', ← integral_sub hFint hG0int]
    exact integral_congr_ae (ae_of_all _ (fun w => (hFeq w).symm))
  have hFint2 : Integrable F :=
    (hFint.sub hG0int).congr (ae_of_all _ (fun w => (hFeq w).symm))
  have hnormF : ∀ w : ℝ,
      ‖F w‖ = Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
          * |taper (Real.log x) w - 1| * Real.exp ((ρ.re - 1/2) * w) := by
    intro w
    simp only [hFdef, cosGaussWin]
    rw [norm_mul, Complex.norm_exp, hσre w, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  have hh_int : Integrable (fun w : ℝ => Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w)) :=
    integrable_gaussTail a ha (ρ.re - 1/2)
  have hptbound : ∀ w : ℝ, ‖F w‖
      ≤ {w : ℝ | Real.log x / 2 - taperδ < |w|}.indicator
          (fun w => Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w)) w := by
    intro w
    by_cases hw : w ∈ {w : ℝ | Real.log x / 2 - taperδ < |w|}
    · rw [Set.indicator_of_mem hw, hnormF w]
      have hb1 : |taper (Real.log x) w - 1| ≤ 1 := by
        rw [abs_le]
        have hle := taper_le_one (Real.log x) w
        have hnn := taper_nonneg (Real.log x) w
        constructor <;> linarith
      have hbcos : |Real.cos (μ * w)| ≤ 1 := Real.abs_cos_le_one _
      have hgpos : (0 : ℝ) ≤ Real.exp (-a * w ^ 2) := (Real.exp_pos _).le
      have hepos : (0 : ℝ) ≤ Real.exp ((ρ.re - 1/2) * w) := (Real.exp_pos _).le
      have hstep1 : Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
          ≤ Real.exp (-a * w ^ 2) * 1 := mul_le_mul_of_nonneg_left hbcos hgpos
      have hstep2 : Real.exp (-a * w ^ 2) * |Real.cos (μ * w)| * |taper (Real.log x) w - 1|
          ≤ Real.exp (-a * w ^ 2) * 1 * 1 := by
        calc Real.exp (-a * w ^ 2) * |Real.cos (μ * w)| * |taper (Real.log x) w - 1|
            ≤ Real.exp (-a * w ^ 2) * 1 * |taper (Real.log x) w - 1| :=
              mul_le_mul_of_nonneg_right hstep1 (abs_nonneg _)
          _ ≤ Real.exp (-a * w ^ 2) * 1 * 1 := mul_le_mul_of_nonneg_left hb1 (by positivity)
      calc Real.exp (-a * w ^ 2) * |Real.cos (μ * w)|
              * |taper (Real.log x) w - 1| * Real.exp ((ρ.re - 1/2) * w)
          ≤ Real.exp (-a * w ^ 2) * 1 * 1 * Real.exp ((ρ.re - 1/2) * w) :=
            mul_le_mul_of_nonneg_right hstep2 hepos
        _ = Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w) := by ring
    · rw [Set.indicator_of_notMem hw]
      have hβ1 : taper (Real.log x) w = 1 := by
        refine taper_eq_one (Real.log x) w ?_
        simp only [Set.mem_setOf_eq, not_lt] at hw
        exact hw
      have hF0 : F w = 0 := by simp [hFdef, hβ1]
      rw [hF0, norm_zero]
  calc ‖mellinWindow (taperWindow a μ x hx) ρ - mellinWindow (cosGaussWin a μ) ρ‖
      = ‖∫ w : ℝ, F w‖ := by rw [hDG]
    _ ≤ ∫ w : ℝ, ‖F w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ, {w : ℝ | Real.log x / 2 - taperδ < |w|}.indicator
          (fun w => Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w)) w :=
        integral_mono hFint2.norm (hh_int.indicator hSmeas) hptbound
    _ = ∫ w in {w : ℝ | Real.log x / 2 - taperδ < |w|},
          Real.exp (-a * w ^ 2) * Real.exp ((ρ.re - 1/2) * w) := integral_indicator hSmeas

/-! ## Part 2 — the radius comparison, `taper` version

The taper analogue of `KnifeT7MarginRadius.windowLevelAt_le_rIn`. SIMPLER than the original:
`taperδ` is a fixed constant (no `min(L/4, 3/20)`), so no case split is needed, and no
`1 < windowLevelAt n` hypothesis is needed either (`taper` carries no such precondition). -/

/-- **The radius `n` always clears `taper`'s own flat-core radius `L/2 - taperδ`** —
UNCONDITIONALLY in `n`, exactly as `windowLevelAt_le_rIn` does for `Payment.mirrorBump`'s
`rIn`, but with no `min` case split and no positivity side-condition. -/
theorem windowLevelAt_le_taperFlatRadius (n : ℝ) :
    n ≤ Real.log (windowLevelAt n) / 2 - taperδ := by
  have hlog : Real.log (windowLevelAt n) = 2 * n + 1 := by
    unfold windowLevelAt; exact Real.log_exp _
  rw [hlog]
  unfold taperδ
  linarith

/-! ## Part 3 — the cutoff-transfer bound at an arbitrary dial radius `n`, `taper` version

The taper analogue of `KnifeT7MarginRadius.mellinWindow_detunedWindow_error_bound_at_radius`
— THE load-bearing port item (iv) asks for. `marginErrorBoundAt` (`KnifeT7MarginRadius.lean:71`)
is reused UNCHANGED: it is pure `(ρ₀, a, n)` algebra with no window dependence. -/

/-- **The cutoff-transfer bound at an arbitrary dial radius `n`, for `taperWindow`.** Same
proof as `mellinWindow_detunedWindow_error_bound_at_radius` (widen the domain from `taper`'s
own flat-core radius down to `n`, `windowLevelAt_le_taperFlatRadius`; apply `gaussTail_drift_
bound` at `n`), re-run against `mellinWindow_taperWindow_cutoff_bound` in place of
`mellinWindow_detunedWindow_cutoff_bound`. -/
theorem mellinWindow_taperWindow_error_bound_at_radius
    (ρ₀ : ℂ) (a n : ℝ) (ha : 0 < a) (μ : ℝ)
    (hn : |ρ₀.re - 1 / 2| / (2 * a) < n) (hx : 1 < windowLevelAt n) :
    ‖mellinWindow (taperWindow a μ (windowLevelAt n) hx) ρ₀
        - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ marginErrorBoundAt ρ₀ a n := by
  set x : ℝ := windowLevelAt n with hxdef
  have hcut := mellinWindow_taperWindow_cutoff_bound a μ x hx ha ρ₀
  have hrIn : n ≤ Real.log x / 2 - taperδ := windowLevelAt_le_taperFlatRadius n
  set S : Set ℝ := {w : ℝ | Real.log x / 2 - taperδ < |w|} with hSdef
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
  calc ‖mellinWindow (taperWindow a μ x hx) ρ₀ - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ ∫ w in S, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hcut
    _ ≤ ∫ w in T, Real.exp (-a * w ^ 2) * Real.exp ((ρ₀.re - 1/2) * w) := hmono
    _ ≤ marginErrorBoundAt ρ₀ a n := hdrift

end RiemannHypothesis
