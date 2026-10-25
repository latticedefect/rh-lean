/-
# NarrowWindowClosed — an explicit `IsWindow 2` witness with `weilForm x g ≥ 0`
# for EVERY `x ≥ 2`, PROVED, no hypothesis left open

Dispatch (2026-08-31, continued): `NarrowWindowGate.stability_all_x_of_narrow_pos`
reduces `0 ≤ weilForm x g` (every `x ≥ 2`, one FIXED window `g` with `IsWindow 2
g`) to one real inequality — `0 ≤ 2·poleMoment(g)² + (1/π)·archIntegral(g)` —
but does not discharge it for any explicit `g`. `NarrowWindowWitness.lean`
tried the tree's one genuinely `C^∞` closed-form taper (`TaperWindow.taper`,
fixed transition width `δ = 3/20`) and found the natural closing strategy
(flat-core pole floor + pointwise decay bound on the far band) short by four
orders of magnitude (`sage/244_taper_decay_feasibility.sage`) — the taper's
transition is too narrow relative to `log 2` for that specific mechanism.

This file closes the hypothesis outright, for a DIFFERENT window and a
DIFFERENT mechanism, needing **no pole-floor computation at all**: shrink an
ordinary Mathlib `ContDiffBump` (opaque, but genuinely `C^∞`, needs no

**CORRECTION 2026-09-04.** Any claim above that no concrete alternative to the opaque
`ContDiffBump` API exists is FALSE, and is inherited from `TaperWindow.lean`'s own refuted audit
rather than re-verified: `SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean:27` builds one from
`Real.smoothTransition`, committed ~2 months earlier. This is the third and fourth file carrying
the same false statement. See `RHClose/PROOF-PATH.md`.
derivative-bound machinery) to a tiny half-width `ε`. Two crude, one-line
bounds on such a spike — `mass ≥ ε` from its flat core, `sup |ĝ|² ≤ 4ε²` from
`g ≥ 0` and `|cos| ≤ 1` — push `TheSwingBathtub.shifted_kernel_lower_bound`'s
own free split point `τs = π·mass/sup` past the point `τK` where the
archimedean kernel's antiderivative is provably (`TheSwingBathtub.
antideriv_eventually_nonneg`) permanently nonnegative, for `ε` small enough.
That forces `archIntegral(g) ≥ (sup)·K(τs) ≥ 0` **directly** — the pole term
is then a free nonnegative bonus (`2·poleMoment(g)² ≥ 0` trivially), and the
whole hypothesis closes. Sage-verified BEFORE writing this file
(`sage/245_concentration_witness.sage`): for the concrete `ε ≈ 0.0219` this
file computes, every one of the four crude inequalities holds, `τs ≈ 49.3 ≥
τK ≈ 17.9`, `K(τs) ≈ 51.6 ≥ 0`, and the window's TRUE archimedean integral
(computed numerically, not via the crude bound) is `≈ 0.167 > 0`, confirming
the mechanism before spending the Lean effort.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first:
`RiemannHypothesis/NarrowWindowGate.lean` (`stability_all_x_of_narrow_pos`,
the target consumed, not touched), `RiemannHypothesis/TheSwingBathtub.lean`
(`shifted_kernel_lower_bound`, `antideriv_eventually_nonneg`,
`archKernel_integrableOn_Ioc` — every one reused verbatim, none reproved),
`RiemannHypothesis/TheSwing.lean` (`window_plancherel`/`windowPlancherel_holds`
— the EXACT Plancherel identity `∫₀^∞ ĝ² = π·∫g²`, reused verbatim;
`cosTransform_sq_integrableOn`), `RiemannHypothesis/ArchIntegrability.lean`
(`TheProof.arch_integrable`, generic in `x` and `g`, reused verbatim),
`RiemannHypothesis/TaperShape.lean` (`integrable_indicator_Icc_one` — the one
helper reused verbatim to avoid re-deriving "an indicator of a bounded
interval is integrable"), `RiemannHypothesis/WeilForm.lean`
(`exists_window`'s own `ContDiffBump (0:ℝ)` construction — the PATTERN this
file's `spikeBump` follows, not a lemma it calls), `RiemannHypothesis/
BumpWire.lean` (`cosTransform_mirror_le_L1`, `mirror_L1_bound` — the PROOF
SHAPE this file's mass/transform bounds follow, adapted to a plain
`ContDiffBump` with no `cosh` weight; not called, since those lemmas are
`mirrorMode`-specific). Then the corpus: searched `lean_rh_final/
SpherePacking/` (all subdirectories) and `.lake/packages/mathlib/Mathlib/`
for `ContDiffBump` (Mathlib's own definition and the packing corpus's own
uses, e.g. `Dim8/MagicFunction/g/CohnElkies/*` — all through the same opaque
API used here, confirming no more concrete alternative is needed or
available), `concentration`/`spike`/`uncertainty principle` (zero hits under
any of these names for the specific mechanism here — "shrink support to push
a Fourier-side sup/mass ratio past a fixed threshold" is not a named lemma
anywhere in the corpus or Mathlib; built here from `ContDiffBump`'s four
public facts (`nonneg`, `le_one`, `one_of_mem_closedBall`, `zero_of_le_dist`)
plus elementary integral monotonicity). No corpus file supplies this
reduction; confirmed absence, terms shown.

## What is proved here (pure trio — `#print axioms` gives exactly
`propext, Classical.choice, Quot.sound`; no sorries, no axioms, no
hypotheses left outstanding on any theorem below)

**Part 1 — the spike window.** `spikeBump ε hε : ContDiffBump (0:ℝ)` with
`rIn = ε/2`, `rOut = ε`; `spikeWindow`, its coercion. `isWindow_spikeWindow`:
`IsWindow 2 (spikeWindow ε hε)` whenever `ε ≤ (log 2)/2`.

**Part 2 — the two crude bounds.** `spikeWindow_mass1_le`: `∫ g ≤ 2ε` (`g ≤ 1`
on its support, of length `2ε`). `spikeWindow_sq_mass_ge`: `ε ≤ ∫ g²` (`g = 1`
on the flat core, of length `ε`). `cosTransform_spikeWindow_sq_le`: `ĝ(τ)² ≤
4ε²` for every `τ`, from `g ≥ 0`, `|cos| ≤ 1`, and the mass bound.

**Part 3 — the closing argument.** `archIntegral_spikeWindow_nonneg`: for `ε`
small enough (an explicit closed-form threshold in the existential witness
`τK` from `TheSwingBathtub.antideriv_eventually_nonneg`), `0 ≤ archIntegral
(spikeWindow ε hε)` — no numeral computed, matching the existential style of
`antideriv_eventually_nonneg` itself. Route: `TheSwingBathtub.
shifted_kernel_lower_bound` at the EXACT split `τs := π·S/M` (`M := 4ε²`,
`S := ∫g²`, `Plancherel` gives the mass `P = π·S` exactly), which annihilates
the bound's second term identically; `τs ≥ τK` from `ε` small, giving
`K(τs) ≥ 0`, hence `archIntegral ≥ M·K(τs) ≥ 0`.

**Part 4 — the crown theorem.** `exists_narrowWindow_stable`: `∃ g : ℝ → ℝ,
IsWindow 2 g ∧ ∀ x, 2 ≤ x → 0 ≤ weilForm x g` — `NarrowWindowGate.
stability_all_x_of_narrow_pos`'s hypothesis DISCHARGED, for the explicit
`spikeWindow`, unconditionally, at every level past the gate.

## What is NOT proved here

This is `∃ g` — one window, all `x ≥ 2` — not `StabilityHypothesis` (`∀ x, ∀
g`), which by `TheSwing.stability_iff_rh` is exactly RH. Nothing here bears
on windows other than this one, or on any level `x < 2`. The mandate this
file answers is precisely "exhibit a window and prove the reduction's
hypothesis", not RH itself.

Provenance: `RiemannHypothesis/{NarrowWindowGate,TheSwingBathtub,TheSwing,
ArchIntegrability,TaperShape,WeilForm}.lean`,
`sage/245_concentration_witness.sage`. Additive only; no existing file is
edited, no landed statement is touched.
-/
import RiemannHypothesis.NarrowWindowGate
import RiemannHypothesis.TheSwingBathtub
import RiemannHypothesis.TaperShape
import Mathlib.Analysis.Calculus.BumpFunction.Basic

namespace RiemannHypothesis.NarrowWindowClosed

open MeasureTheory RiemannHypothesis RiemannHypothesis.NarrowWindowGate

/-! ## Part 1 — the spike window -/

/-- **The spike bump data**: `rIn = ε/2`, `rOut = ε`, at any half-width
`ε > 0`. A plain Mathlib `ContDiffBump` — opaque, but genuinely `C^∞`, and
needs no derivative-bound machinery for anything below. -/
noncomputable def spikeBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 2, ε, by linarith, by linarith⟩

/-- **The spike window**: the coercion of `spikeBump` to `ℝ → ℝ`. -/
noncomputable def spikeWindow (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ := spikeBump ε hε

theorem spikeWindow_apply (ε : ℝ) (hε : 0 < ε) (w : ℝ) :
    spikeWindow ε hε w = spikeBump ε hε w := rfl

theorem spikeWindow_nonneg (ε : ℝ) (hε : 0 < ε) (w : ℝ) : 0 ≤ spikeWindow ε hε w :=
  (spikeBump ε hε).nonneg

theorem spikeWindow_le_one (ε : ℝ) (hε : 0 < ε) (w : ℝ) : spikeWindow ε hε w ≤ 1 :=
  (spikeBump ε hε).le_one

theorem spikeWindow_zero_of_le_abs {ε : ℝ} (hε : 0 < ε) {w : ℝ} (hw : ε ≤ |w|) :
    spikeWindow ε hε w = 0 := by
  refine (spikeBump ε hε).zero_of_le_dist ?_
  show ε ≤ dist w (0 : ℝ)
  rwa [Real.dist_eq, sub_zero]

theorem spikeWindow_eq_one_of_mem_core {ε : ℝ} (hε : 0 < ε) {w : ℝ}
    (hw : w ∈ Set.Icc (-(ε / 2)) (ε / 2)) : spikeWindow ε hε w = 1 := by
  refine (spikeBump ε hε).one_of_mem_closedBall ?_
  show w ∈ Metric.closedBall (0 : ℝ) (ε / 2)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact abs_le.mpr hw

theorem spikeWindow_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (spikeWindow ε hε) :=
  (spikeBump ε hε).continuous

theorem spikeWindow_hasCompactSupport (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (spikeWindow ε hε) := (spikeBump ε hε).hasCompactSupport

/-- **The spike window is a genuine window at level `2`**, whenever its
half-width fits: `ε ≤ (log 2)/2`. -/
theorem isWindow_spikeWindow {ε : ℝ} (hε : 0 < ε) (hεL : ε ≤ Real.log 2 / 2) :
    IsWindow 2 (spikeWindow ε hε) := by
  refine ⟨(spikeBump ε hε).contDiff, fun w => (spikeBump ε hε).neg w, fun w hw => ?_⟩
  refine spikeWindow_zero_of_le_abs hε ?_
  exact le_trans hεL hw.le

/-! ## Part 2 — the two crude bounds -/

/-- **The mass ceiling**: `∫ g ≤ 2ε` — `g ≤ 1` on a support of total length
`2ε`, `g = 0` outside. -/
theorem spikeWindow_mass1_le (ε : ℝ) (hε : 0 < ε) :
    (∫ w, spikeWindow ε hε w) ≤ 2 * ε := by
  have hg_int : Integrable (spikeWindow ε hε) :=
    (spikeWindow_continuous ε hε).integrable_of_hasCompactSupport
      (spikeWindow_hasCompactSupport ε hε)
  have hpt : ∀ w, spikeWindow ε hε w ≤ (Set.Icc (-ε) ε).indicator (fun _ => (1 : ℝ)) w := by
    intro w
    by_cases hw : w ∈ Set.Icc (-ε) ε
    · rw [Set.indicator_of_mem hw]
      exact spikeWindow_le_one ε hε w
    · rw [Set.indicator_of_notMem hw]
      have hw' : ε ≤ |w| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
        rcases hw with h | h
        · rw [abs_of_neg (by linarith : w < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < w)]; linarith
      rw [spikeWindow_zero_of_le_abs hε hw']
  have hind_int : Integrable ((Set.Icc (-ε) ε).indicator (fun _ => (1 : ℝ))) :=
    integrable_indicator_Icc_one ε
  have hind_eq : (∫ w, (Set.Icc (-ε) ε).indicator (fun _ => (1 : ℝ)) w) = 2 * ε := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith : -ε ≤ ε)]
    simp only [smul_eq_mul, mul_one]
    ring
  calc (∫ w, spikeWindow ε hε w)
      ≤ ∫ w, (Set.Icc (-ε) ε).indicator (fun _ => (1 : ℝ)) w :=
        integral_mono hg_int hind_int hpt
    _ = 2 * ε := hind_eq

/-- **The mass floor**: `ε ≤ ∫ g²` — `g² = 1` on the flat core, of total
length `ε`. -/
theorem spikeWindow_sq_mass_ge (ε : ℝ) (hε : 0 < ε) :
    ε ≤ ∫ w, spikeWindow ε hε w ^ 2 := by
  have hgsq_supp : HasCompactSupport (fun w => spikeWindow ε hε w ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -ε) (b := ε)) fun w hw => ?_
    have hw' : ε ≤ |w| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · rw [abs_of_neg (by linarith : w < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < w)]; linarith
    rw [spikeWindow_zero_of_le_abs hε hw']; ring
  have hgsq_int : Integrable (fun w => spikeWindow ε hε w ^ 2) :=
    ((spikeWindow_continuous ε hε).pow 2).integrable_of_hasCompactSupport hgsq_supp
  have hpt : ∀ w, (Set.Icc (-(ε / 2)) (ε / 2)).indicator (fun _ => (1 : ℝ)) w
      ≤ spikeWindow ε hε w ^ 2 := by
    intro w
    by_cases hw : w ∈ Set.Icc (-(ε / 2)) (ε / 2)
    · rw [Set.indicator_of_mem hw, spikeWindow_eq_one_of_mem_core hε hw]; norm_num
    · rw [Set.indicator_of_notMem hw]; positivity
  have hind_int : Integrable ((Set.Icc (-(ε / 2)) (ε / 2)).indicator (fun _ => (1 : ℝ))) :=
    integrable_indicator_Icc_one (ε / 2)
  have hind_eq : (∫ w, (Set.Icc (-(ε / 2)) (ε / 2)).indicator (fun _ => (1 : ℝ)) w) = ε := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith : -(ε / 2) ≤ ε / 2)]
    simp only [smul_eq_mul, mul_one]
    ring
  calc ε = ∫ w, (Set.Icc (-(ε / 2)) (ε / 2)).indicator (fun _ => (1 : ℝ)) w := hind_eq.symm
    _ ≤ ∫ w, spikeWindow ε hε w ^ 2 := integral_mono hind_int hgsq_int hpt

/-- **The transform ceiling**: `|ĝ(τ)| ≤ ∫ g ≤ 2ε`, from `g ≥ 0` and
`|cos| ≤ 1` (no smoothness or decay estimate needed at all). -/
theorem abs_cosTransform_spikeWindow_le (ε : ℝ) (hε : 0 < ε) (τ : ℝ) :
    |cosTransform (spikeWindow ε hε) τ| ≤ 2 * ε := by
  have hg_cont : Continuous (spikeWindow ε hε) := spikeWindow_continuous ε hε
  have hg_supp : HasCompactSupport (spikeWindow ε hε) := spikeWindow_hasCompactSupport ε hε
  have hg_int : Integrable (spikeWindow ε hε) := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hIabs : (∫ w, |spikeWindow ε hε w|) = ∫ w, spikeWindow ε hε w :=
    integral_congr_ae
      (Filter.Eventually.of_forall fun w => abs_of_nonneg (spikeWindow_nonneg ε hε w))
  have hcos : Continuous (fun w => Real.cos (τ * w)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint1 : Integrable (fun w => spikeWindow ε hε w * Real.cos (τ * w)) :=
    (hg_cont.mul hcos).integrable_of_hasCompactSupport hg_supp.mul_right
  calc |cosTransform (spikeWindow ε hε) τ|
      = |∫ w, spikeWindow ε hε w * Real.cos (τ * w)| := rfl
    _ ≤ ∫ w, |spikeWindow ε hε w * Real.cos (τ * w)| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ w, |spikeWindow ε hε w| :=
        integral_mono hint1.abs hg_int.abs (fun w => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    _ = ∫ w, spikeWindow ε hε w := hIabs
    _ ≤ 2 * ε := spikeWindow_mass1_le ε hε

/-- **The transform-square ceiling**: `ĝ(τ)² ≤ 4ε²`, for EVERY `τ`. -/
theorem cosTransform_spikeWindow_sq_le (ε : ℝ) (hε : 0 < ε) (τ : ℝ) :
    cosTransform (spikeWindow ε hε) τ ^ 2 ≤ 4 * ε ^ 2 := by
  have h := abs_cosTransform_spikeWindow_le ε hε τ
  calc cosTransform (spikeWindow ε hε) τ ^ 2
      = |cosTransform (spikeWindow ε hε) τ| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 4 * ε ^ 2 := by ring

/-! ## Part 3 — the closing argument -/

/-- **THE CLOSING ARGUMENT.** For `ε` small enough that `π/(4ε) ≥ τK` (`τK`
the threshold from `TheSwingBathtub.antideriv_eventually_nonneg`), the spike
window's archimedean integral is nonnegative — no pole term used at all. -/
theorem archIntegral_spikeWindow_nonneg {ε : ℝ} (hε : 0 < ε) (hεL : ε ≤ Real.log 2 / 2)
    {τK : ℝ} (_hτK0 : 0 < τK)
    (hAK : ∀ τ : ℝ, τK ≤ τ → 0 ≤ ∫ s in Set.Ioc (0 : ℝ) τ, archKernel s)
    (hετK : τK * (4 * ε) ≤ Real.pi) :
    0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform (spikeWindow ε hε) τ ^ 2 * archKernel τ := by
  have hg : IsWindow 2 (spikeWindow ε hε) := isWindow_spikeWindow hε hεL
  set S : ℝ := ∫ w, spikeWindow ε hε w ^ 2 with hSdef
  have hS_ge : ε ≤ S := spikeWindow_sq_mass_ge ε hε
  have hS_pos : 0 < S := lt_of_lt_of_le hε hS_ge
  have hmass : (∫ τ in Set.Ioi (0 : ℝ), cosTransform (spikeWindow ε hε) τ ^ 2)
      = Real.pi * S := TheSwing.window_plancherel 2 (by norm_num) (spikeWindow ε hε) hg
  set M : ℝ := 4 * ε ^ 2 with hMdef
  have hM_pos : 0 < M := by rw [hMdef]; positivity
  have hsup : ∀ τ : ℝ, cosTransform (spikeWindow ε hε) τ ^ 2 ≤ M :=
    cosTransform_spikeWindow_sq_le ε hε
  set P : ℝ := Real.pi * S with hPdef
  have hP_pos : 0 < P := by rw [hPdef]; positivity
  set τs : ℝ := P / M with hτsdef
  have hτs_pos : 0 < τs := div_pos hP_pos hM_pos
  -- the split point clears τK
  have hτKM_le_P : τK * M ≤ P := by
    have hstep1 : τK * (4 * ε) * ε ≤ Real.pi * ε :=
      mul_le_mul_of_nonneg_right hετK hε.le
    have hstep2 : Real.pi * ε ≤ Real.pi * S :=
      mul_le_mul_of_nonneg_left hS_ge Real.pi_pos.le
    have hMeq : τK * M = τK * (4 * ε) * ε := by rw [hMdef]; ring
    rw [hMeq, hPdef]
    linarith
  have hτK_le_τs : τK ≤ τs := by rw [hτsdef, le_div_iff₀ hM_pos]; exact hτKM_le_P
  have hK_nonneg : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) τs, archKernel s := hAK τs hτK_le_τs
  -- assemble via the exact envelope
  have hbound := TheSwingBathtub.shifted_kernel_lower_bound (g := spikeWindow ε hε)
    (M := M) (P := P) (τs := τs) hτs_pos
    (TheProof.arch_integrable 2 (by norm_num) (spikeWindow ε hε) hg)
    (TheSwing.cosTransform_sq_integrableOn 2 (by norm_num) (spikeWindow ε hε) hg)
    (TheSwingBathtub.archKernel_integrableOn_Ioc 0 τs)
    hmass hsup
  have hvanish : P - M * τs = 0 := by
    rw [hτsdef, mul_div_cancel₀ P (ne_of_gt hM_pos)]; ring
  rw [hvanish, mul_zero, add_zero] at hbound
  have hMK_nonneg : 0 ≤ M * (∫ s in Set.Ioc (0 : ℝ) τs, archKernel s) :=
    mul_nonneg hM_pos.le hK_nonneg
  linarith [hbound, hMK_nonneg]

/-- **The concrete threshold, closed form.** `ε := min (π/(4τK)) ((log 2)/2)`
satisfies both side conditions of `archIntegral_spikeWindow_nonneg` at once. -/
theorem exists_eps_closing (τK : ℝ) (hτK0 : 0 < τK) :
    ∃ ε : ℝ, ∃ _hε : 0 < ε, ε ≤ Real.log 2 / 2 ∧ τK * (4 * ε) ≤ Real.pi := by
  have hL0 : 0 < Real.log 2 / 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  refine ⟨min (Real.pi / (4 * τK)) (Real.log 2 / 2),
    lt_min (by positivity) hL0, min_le_right _ _, ?_⟩
  have hle : min (Real.pi / (4 * τK)) (Real.log 2 / 2) ≤ Real.pi / (4 * τK) := min_le_left _ _
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 4 * τK)] at hle
  nlinarith [hle]

/-! ## Part 4 — the crown theorem -/

/-- **THE CROWN THEOREM.** There is an explicit window `g` — `IsWindow 2 g` —
for which `weilForm x g ≥ 0` holds at EVERY level `x ≥ 2`, unconditionally:
`NarrowWindowGate.stability_all_x_of_narrow_pos`'s hypothesis, discharged. -/
theorem exists_narrowWindow_stable :
    ∃ g : ℝ → ℝ, IsWindow 2 g ∧ ∀ x : ℝ, 2 ≤ x → 0 ≤ weilForm x g := by
  obtain ⟨τK, hτK0, hAK⟩ := TheSwingBathtub.antideriv_eventually_nonneg
  obtain ⟨ε, hε, hεL, hετK⟩ := exists_eps_closing τK hτK0
  have hg : IsWindow 2 (spikeWindow ε hε) := isWindow_spikeWindow hε hεL
  have hArch : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform (spikeWindow ε hε) τ ^ 2 * archKernel τ :=
    archIntegral_spikeWindow_nonneg hε hεL hτK0 hAK hετK
  have hpos : 0 ≤ 2 * poleMoment (spikeWindow ε hε) ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform (spikeWindow ε hε) τ ^ 2 * archKernel τ) := by
    have hpole : 0 ≤ 2 * poleMoment (spikeWindow ε hε) ^ 2 := by positivity
    have hpi : (0:ℝ) ≤ 1 / Real.pi := by positivity
    nlinarith [mul_nonneg hpi hArch]
  exact ⟨spikeWindow ε hε, hg, stability_all_x_of_narrow_pos hg hpos⟩

end RiemannHypothesis.NarrowWindowClosed
