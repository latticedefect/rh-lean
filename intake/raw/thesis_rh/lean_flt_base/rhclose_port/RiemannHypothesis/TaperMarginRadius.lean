import RiemannHypothesis.KnifeT7MarginTaper

/-!
# TaperMarginRadius — `KnifeT7MarginRadius`'s six lemmas, catalogued for the `taperWindow` carrier

**H3e item (iv) dispatch.** `AnnihilatorAssembly.lean`'s H3e docstring (piece (5)(iv)) asks for
"porting `KnifeT7Margin`'s five `KnifeT7MarginRadius.lean` lemmas from `detunedWindow` to
`taperWindow` — should transport with no new phase-dominance content, since they consume only
the bump-interface facts `taper_eq_one`/`_support`/`_le_one`/`_contDiff`/`_even` plus Gaussian
algebra."

**Rebuild-rule search (SHOWN):** before writing anything, the tree was searched for the
mathematical object this task asks for — a `taperWindow` port of `KnifeT7MarginRadius.lean`'s
cutoff-transfer machinery. It was FOUND, already built, additive, sorry-free:
`RiemannHypothesis/KnifeT7MarginTaper.lean` (untracked in git — `git status` shows `??` — but
present on disk, compiles clean under `lean_diagnostic_messages`, contains no `sorry`/`admit`/
`axiom`, and is not imported anywhere, including the umbrella). **This file is the corpus file
the present work stands on.** Its own docstring records the SAME rebuild-rule search this
dispatch would otherwise have had to redo: `KnifeT7MarginRadius` (`windowLevelAt`,
`one_lt_windowLevelAt`, `marginErrorBoundAt`, `lt_inv_of_abs_shift_lt_two`,
`one_lt_windowLevelAt_inv`, `marginErrorBoundAt_inv_eq` — all reused verbatim there, carrier-
agnostic), `RiemannHypothesis.TaperWindow` (`taper_eq_one`/`_support`/`_le_one`/`_contDiff`/
`_even`, `taperWindow`, `isWindow_taperWindow` — exactly the H3e-promised interface),
`RiemannHypothesis.KnifeConstruction` (`cosGaussWin`, `integrable_gaussChar`,
`integrable_gaussTail`, `gaussTail_drift_bound`, `mellinWindow_detunedWindow_cutoff_bound` read
as the template), plus one Mathlib fact (`HasCompactSupport.intro`,
`Mathlib.Topology.Algebra.Support`) standing in for `Payment.mirrorBump`'s free
`.hasCompactSupport` structure field, since `taper` is a bare function, not a
`ContDiffBumpBase` term. No further corpus/Mathlib search is needed here: this file adds ZERO
new proof content, only a clean re-statement of already-verified declarations under a uniform
`_taper` naming convention, so future dispatches can find all six twins in one place without
reaching into two other files.

## The "five" vs "six" correction (already flagged once, independently, by
`KnifeT7MarginTaper.lean`'s own docstring — confirmed again here)

`KnifeT7MarginRadius.lean` has SIX top-level theorems, not five:
`one_lt_windowLevelAt`, `windowLevelAt_le_rIn`, `mellinWindow_detunedWindow_error_bound_at_
radius`, `lt_inv_of_abs_shift_lt_two`, `one_lt_windowLevelAt_inv`, `marginErrorBoundAt_inv_eq`
(the two `noncomputable def`s, `windowLevelAt` and `marginErrorBoundAt`, are not lemmas and are
reused directly, unrenamed, in every twin below). Of these six, only TWO genuinely mention the
window carrier and need an actual substitution of bump-interface facts:

* `windowLevelAt_le_rIn` — consumes `Payment.mirrorBump`'s `.rIn` field (built from `min(L/4,
  3/20)`); its taper twin needs `taper`'s own flat-core radius `L/2 − taperδ` instead (a FIXED
  constant, no `min`, so the twin's proof is a strict simplification — no case split, no
  `hx : 1 < windowLevelAt n` hypothesis, since `taper` carries no such precondition).
* `mellinWindow_detunedWindow_error_bound_at_radius` — consumes `Payment.mirrorBump`'s interface
  THROUGH `KnifeConstruction.mellinWindow_detunedWindow_cutoff_bound` (a ~115-line theorem not
  itself named among the "five/six," but the actual load-bearing prerequisite). Its taper twin
  needs the analogous `mellinWindow_taperWindow_cutoff_bound`, built in `KnifeT7MarginTaper.lean`
  by transliterating that ~115-line proof factor for factor (`.rIn` → `Real.log x/2 − taperδ`,
  `IsWindow.smooth`/`.even` via `isWindow_taperWindow`, `.hasCompactSupport` via the new
  `taper_hasCompactSupport`, `.le_one`/`.nonneg` via `taper_le_one`/`taper_nonneg`,
  `.one_of_mem_closedBall` via `taper_eq_one`).

The other FOUR (`one_lt_windowLevelAt`, `lt_inv_of_abs_shift_lt_two`, `one_lt_windowLevelAt_inv`,
`marginErrorBoundAt_inv_eq`) are pure `(a, n, ρ₀)` real algebra whose STATEMENTS never mention
`detunedWindow`, `Payment.mirrorBump`, or `taperWindow` at all — they hold, unchanged, for
either carrier. Their "twins" below are therefore literal one-line restatements (`:=` citing
the original), confirming the H3e docstring's "no new phase-dominance content" prediction in
the strongest possible sense: for 4 of the 6, there is nothing to transport.
-/

namespace RiemannHypothesis

open Complex Real MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows RiemannHypothesis.Xi

/-! ## Part 1 — the two genuinely carrier-dependent twins

Both are one-line citations of `KnifeT7MarginTaper.lean`'s already-verified port (built there
via the mirrorBump-interface substitution described in the module docstring above); no new
proof content is added here. -/

/-- **Taper twin of `KnifeT7MarginRadius.windowLevelAt_le_rIn`.** The radius `n` always clears
`taper`'s own flat-core radius `L/2 − taperδ` — the taper carrier's analogue of
`Payment.mirrorBump`'s `.rIn` field. Simpler than the original: `taperδ` is the FIXED constant
`3/20` (no `min(L/4, 3/20)` case split as `Payment.mirrorBump` needs for small `L`), and no
`hx : 1 < windowLevelAt n` hypothesis is needed (`taper` carries no such precondition, unlike
`Payment.mirrorBump (windowLevelAt n) hx` which needs `hx` merely to be constructed). Cites
`KnifeT7MarginTaper.windowLevelAt_le_taperFlatRadius` verbatim. -/
theorem windowLevelAt_le_rIn_taper (n : ℝ) :
    n ≤ Real.log (windowLevelAt n) / 2 - taperδ :=
  windowLevelAt_le_taperFlatRadius n

/-- **Taper twin of `KnifeT7MarginRadius.mellinWindow_detunedWindow_error_bound_at_radius`** —
the load-bearing port item H3e (iv) actually asks for. `detunedWindow a μ (windowLevelAt n) hx`
is replaced by `taperWindow a μ (windowLevelAt n) hx` throughout; the bound `marginErrorBoundAt`
is REUSED unchanged (it is pure `(ρ₀, a, n)` algebra, no window dependence). Cites
`KnifeT7MarginTaper.mellinWindow_taperWindow_error_bound_at_radius` verbatim, which itself
stands on the taper-transliterated cutoff bound `mellinWindow_taperWindow_cutoff_bound`
(`KnifeT7MarginTaper.lean`'s Part 1, the ~115-line prerequisite the H3e docstring's "(iv)"
bullet did not separately enumerate) plus `windowLevelAt_le_taperFlatRadius` (Part 2) plus
`KnifeConstruction.gaussTail_drift_bound` (T1, unchanged — pure Gaussian-tail algebra, carries
over verbatim exactly as the H3e docstring predicted). -/
theorem mellinWindow_detunedWindow_error_bound_at_radius_taper
    (ρ₀ : ℂ) (a n : ℝ) (ha : 0 < a) (μ : ℝ)
    (hn : |ρ₀.re - 1 / 2| / (2 * a) < n) (hx : 1 < windowLevelAt n) :
    ‖mellinWindow (taperWindow a μ (windowLevelAt n) hx) ρ₀
        - mellinWindow (cosGaussWin a μ) ρ₀‖
      ≤ marginErrorBoundAt ρ₀ a n :=
  mellinWindow_taperWindow_error_bound_at_radius ρ₀ a n ha μ hn hx

/-! ## Part 2 — the four carrier-independent twins

None of these four statements mentions `detunedWindow`/`Payment.mirrorBump`/`taperWindow` at
all — they are pure `(a, n, ρ₀)` real algebra about `windowLevelAt`/`marginErrorBoundAt`
(themselves window-family-agnostic `def`s), so their taper "twin" is the identical statement,
proved by direct citation of the `KnifeT7MarginRadius` original. Stated here anyway (rather than
left un-restated) so this file is a complete, self-contained six-entry taper-twin catalog for
H3e (iv), with no reaching back into `KnifeT7MarginRadius.lean` required downstream. -/

/-- Taper twin of `KnifeT7MarginRadius.one_lt_windowLevelAt` — carrier-independent, reused
verbatim (the window level `exp(2n+1)` itself has no carrier dependence; only its DOWNSTREAM
consumers, `detunedWindow`/`taperWindow`, differ). -/
theorem one_lt_windowLevelAt_taper (n : ℝ) (hn : -(1 / 2) < n) : 1 < windowLevelAt n :=
  one_lt_windowLevelAt n hn

/-- Taper twin of `KnifeT7MarginRadius.lt_inv_of_abs_shift_lt_two` — carrier-independent, pure
real algebra (`|c| < 2 → |c|/(2a) < 1/a`), reused verbatim. -/
theorem lt_inv_of_abs_shift_lt_two_taper (a : ℝ) (ha : 0 < a) {c : ℝ} (hc : |c| < 2) :
    |c| / (2 * a) < 1 / a :=
  lt_inv_of_abs_shift_lt_two a ha hc

/-- Taper twin of `KnifeT7MarginRadius.one_lt_windowLevelAt_inv` — carrier-independent, reused
verbatim. -/
theorem one_lt_windowLevelAt_inv_taper (a : ℝ) (ha : 0 < a) : 1 < windowLevelAt (1 / a) :=
  one_lt_windowLevelAt_inv a ha

/-- Taper twin of `KnifeT7MarginRadius.marginErrorBoundAt_inv_eq` — carrier-independent (the
`n := 1/a` dial's closed form is stated purely in terms of `marginErrorBoundAt`, never
`detunedWindow`/`taperWindow`), reused verbatim. Since
`mellinWindow_detunedWindow_error_bound_at_radius_taper` above bounds the taper transform by
this SAME `marginErrorBoundAt ρ₀ a n`, this closed form applies to the taper carrier at
`n := 1/a` exactly as it does to the `detunedWindow` carrier: the DECAYING-as-`a → 0⁺` bound
`(2/(2−|σ₀|))·exp((|σ₀|−1)/a)` (H3c's hole-(i) diagnosis) transfers unchanged. -/
theorem marginErrorBoundAt_inv_eq_taper (ρ₀ : ℂ) (a : ℝ) (ha : 0 < a)
    (hσ : |ρ₀.re - 1 / 2| < 2) :
    marginErrorBoundAt ρ₀ a (1 / a)
      = (2 / (2 - |ρ₀.re - 1 / 2|)) * Real.exp ((|ρ₀.re - 1 / 2| - 1) / a) :=
  marginErrorBoundAt_inv_eq ρ₀ a ha hσ

end RiemannHypothesis
