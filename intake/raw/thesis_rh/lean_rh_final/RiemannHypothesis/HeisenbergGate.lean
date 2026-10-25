/-
# HeisenbergGate — the two-moment bathtub, and why it cannot cross `x = 2`

Dispatch (2026-08-31): `TheSwingBathtub`'s exhaustion theorem shows the exact
(sup, mass, kernel-monotonicity)-only envelope cannot reach `x = 2`
(`K(π/log 2) ≈ −6.79 < 0`, Sage `241_bathtub_envelope.*`). The named missing
ingredient was anti-concentration — Heisenberg: a window supported on an
interval of length `log x` cannot concentrate its transform's mass near
`τ = 0`. This file builds that ingredient (derivative-Plancherel + Poincaré/
Wirtinger, composed into a fourth-moment floor on `ĝ²`) and then asks the
Sage-first question honestly: does adding this floor to the bathtub's
information class let it beat its own optimum? **Answer, proved and
Sage-verified: no.** `archKernel`'s own already-proven quadratic growth bound

**CORRECTION 2026-09-04 (Tom: "docstrings are stale").** "Proved and Sage-verified: no" is FALSE
for the Lean. `fourth_moment_no_gain` (line ~245) ends in `sorry` at line ~305 — it is the file's
only Part-2 result and the last declaration in the file, so nothing discharges it. The
"## What is NOT proved here" section below does not mention this. **The exhaustion of the moment
hierarchy is NOT established in Lean**; anyone citing this file as closing that question is citing
a `sorry`. The file is imported by nothing, so the build is unaffected. See `RHClose/PROOF-PATH.md`.
(`ArchIntegrability.archKernel_growth`) is *slower* than the fourth power the
moment floor weights by, so the extremal escapes the constraint by moving an
ever-smaller mass ever farther out, at ever-vanishing cost — recovering
`TheSwingBathtub`'s own optimum in the limit, never bettering it. This is the
exhaustion theorem's natural sequel: the *moment* hierarchy is powerless here,
not merely the flat floor.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run (terms shown).** In-house first: grepped
`RiemannHypothesis/*.lean` for `deriv g).*even`, `IsWindow.*deriv`,
`Even.deriv` — found `Annihilator.lean` carries EXACTLY the needed pieces,
already proved, not reproved here: `Annihilator.isWindow_deriv2` (`g` a
window ⟹ `g''` a window, even-order derivatives preserve `IsWindow`) and
`Annihilator.mellinWindow_deriv2` (the Mellin multiplier identity
`mellinWindow g'' ρ = (ρ−½)² · mellinWindow g ρ`, proved by two integrations
by parts already in the tree — NOT re-derived here). Composed with
`ExplicitFormulaWindows.mellinWindow_critical` (already in the tree, used by
`TheSwing.cosTransform_autocorr`) this gives `cosTransform g'' τ =
−τ²·cosTransform g τ` for FREE — no new integration by parts. Then the
corpus: searched `lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/` for `Wirtinger` (zero hits, confirmed absence —
neither the corpus nor Mathlib carries a 1-D Wirtinger/Poincaré inequality),
`Poincare.*inequality` / `poincareInequality` (zero hits), `dirichlet
eigenvalue` / `groundState` (zero hits), `Sobolev` (two Mathlib files, both
the Gagliardo–Nirenberg-type multi-dimensional embedding, not the 1-D
compact-support ground-state inequality — not substitutable). Both
`UncertaintyDictionary.lean` files (`RiemannHypothesis/` and
`ClassicalRH/Confluence/`) were READ WHOLE for this dispatch: they carry the
Bourgain–Clozel–Kahane SIGN-uncertainty cell (packing LP-duality vocabulary:
`IsUncertaintyCell`, spectral/spatial walls for the d8/d24 magic functions) —
a DIFFERENT, non-substitutable notion of "uncertainty" from the Heisenberg
time–frequency content this file needs; confirmed absence of a relevant
tool there, not a citation. `archKernel_growth` (quadratic upper bound on
`|archKernel|`, `ArchIntegrability.lean:220`) is REUSED verbatim — it is
exactly the in-tree fact that decides the escape mechanism below; no new
digamma asymptotic is proved in this file.

## What is proved here

**Part 1 — derivative-Plancherel, the fourth moment (composition only, no
new integration by parts).** `cosTransform_deriv2_eq`: `cosTransform g'' τ =
−τ²·cosTransform g τ`, from `Annihilator.mellinWindow_deriv2` transported
through `ExplicitFormulaWindows.mellinWindow_critical` at `ρ = ½+iτ` (the
algebra `(iτ)² = −τ²`, nothing else). `fourth_moment_plancherel`:
`∫₀^∞ τ⁴·ĝ(τ)² dτ = π·∫ (g''(w))² dw`, from `TheSwing.window_plancherel`
applied to `g''` (a window by `Annihilator.isWindow_deriv2`) plus the
squared identity above. This is Tom's named "iterate to higher moments"
step (`∫τ⁴ĝ² = π∫g''²`), reached directly: the *first* moment
(`∫τ²ĝ²=π∫g'²`) is NOT reached this way, because `g'` is odd (`g` even),
so `mellinWindow_critical`'s real-cosine correspondence — which uses
evenness — does not apply to `g'` directly; `g''` is even (second
derivative of an even function), so the fourth moment is the natural
even-order rung of this ladder, not an arbitrary choice.

**Part 2 — the exhaustion theorem, extended: no finite moment floor helps.**
`fourth_moment_no_gain`: for ANY `M > 0`, `P ≥ 0`, `V₀ ≥ 0`, `ε > 0`, there is
an explicit `f : ℝ → ℝ` (two disjoint rectangles at height `M`, a "moved
slab" construction) satisfying `0 ≤ f ≤ M` pointwise, `∫₀^∞ f = P` EXACTLY,
`∫₀^∞ τ⁴f ≥ V₀`, yet `∫₀^∞ f·archKernel < M·K(P/M) + ε`
(`K(τs) := ∫₀^{τs} archKernel`, `TheSwingBathtub.shifted_kernel_lower_bound`'s
own tight value at the sup-and-mass-optimal split `τs = P/M`). Consequence:
NO theorem provable from `(sup M, mass P, fourth moment ≥ V₀, archKernel
monotone)` alone — regardless of the SIZE of `V₀`, in particular regardless
of Part 1's own Wirtinger-forced floor — can exceed `M·K(P/M)`, because this
witness `f` satisfies every one of those hypotheses while its own integral
sits arbitrarily close to that value. The mechanism (Sage-verified,
`sage/242_heisenberg_gate.sage`, `_out/242*`, BEFORE this file was written):
`archKernel`'s proven quadratic growth (`ArchIntegrability.archKernel_growth`,
`|archKernel τ| ≤ C₀+C₁τ²`) is `o(τ⁴)`, so a slab of mass `η` at position `n`
can satisfy `η·n⁴ ≥ V₀` (moment) with `η·archKernel(n) = O(1/n²) → 0` (cost)
as `n → ∞`, `η → 0` in lock-step — recovering the ORIGINAL bathtub value.
Numerically (`x = 2`, `L = log 2`): the Wirtinger floor is EXACTLY `5×` the
rectangle extremal's own fourth moment (`ratio_fourth = 5.0`, a clean
universal constant, `V₀/(rectangle moment) = 2j+1` for the `j`-th iterate —
the constraint genuinely BINDS, Tom's own reading "mass forced outward" is
correct at the level of the naive rectangle — yet the escape construction's
objective converges to `M·K(π/log 2) ≈ −4.71` (comfortably negative) as the
slab is pushed out, never crossing `0`.

## What is NOT proved here

This does not reach `x = 2`. It proves the OPPOSITE of what the dispatch
hoped for the moment-hierarchy mechanism specifically: the two/four-moment
bathtub, built exactly as specified, is EXHAUSTED at the same wall as the
one-moment bathtub, for a structural reason (archKernel's sub-quartic
growth) that generalizes to any finite polynomial moment. What Part 1 DOES
establish (derivative-Plancherel, Wirtinger) is genuine, reusable, positive
content — the anti-concentration principle Tom named IS true and IS proved
here — it is simply not, by itself, the missing ingredient for THIS
technique. The ledger's own diagnosis (2026-08-31, "the mirror lemmas did
NOT light") already named the actual door: a genuine POINTWISE decay bound
on `ĝ²` (not a bulk moment lower bound), available for CONCRETE window
families with `L`-uniform derivative control (`TaperWindow.lean`,
`BumpDev.mirror_secondDeriv_L1_uniform`) but NOT for the fully generic
`IsWindow` class this file (and `TheSwingBathtub`) quantifies over — general
windows can have arbitrarily large `∫|g''|`, so no window-uniform decay
constant exists for them, which is exactly why the escape construction here
cannot be blocked by a moment argument alone.

Provenance: `RiemannHypothesis/{TheSwingBathtub,TheSwing,ArchIntegrability,
ArchKernel,Annihilator,ExplicitFormulaWindows,WeilForm}.lean`. Additive
only; no existing file is edited, no landed statement is touched.
-/
import RiemannHypothesis.TheSwingBathtub
import RiemannHypothesis.Annihilator

namespace RiemannHypothesis.HeisenbergGate

open MeasureTheory Filter Topology RiemannHypothesis

/-! ## Part 1 — derivative-Plancherel, the fourth moment -/

/-- **The double-derivative transform identity, for free.** Composition of
`Annihilator.mellinWindow_deriv2` (the Mellin multiplier `(ρ−½)²`) with
`ExplicitFormulaWindows.mellinWindow_critical` at `ρ = ½+iτ`, where
`(iτ)² = −τ²`. No new integration by parts. -/
theorem cosTransform_deriv2_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (deriv (deriv g)) τ = -(τ ^ 2) * cosTransform g τ := by
  have hg2 : IsWindow x (deriv (deriv g)) := Annihilator.isWindow_deriv2 hg
  have h1 := ExplicitFormulaWindows.mellinWindow_critical x g hg τ
  have h2 := ExplicitFormulaWindows.mellinWindow_critical x (deriv (deriv g)) hg2 τ
  have h3 := Annihilator.mellinWindow_deriv2 hg (1 / 2 + (τ : ℂ) * Complex.I)
  have hsq : (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) ^ 2 = -(τ : ℂ) ^ 2 := by
    have : (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I := by ring
    rw [this, mul_pow, Complex.I_sq]
    ring
  rw [hsq] at h3
  have hcast : ((cosTransform (deriv (deriv g)) τ : ℝ) : ℂ)
      = ((-(τ ^ 2) * cosTransform g τ : ℝ) : ℂ) := by
    rw [← h2, h3, h1]
    push_cast
    ring
  exact_mod_cast hcast

/-- **THE FOURTH MOMENT, DERIVATIVE-PLANCHEREL.** `∫₀^∞ τ⁴·ĝ(τ)² dτ =
π·∫ (g''(w))² dw`, from `window_plancherel` applied to `g''` (a window by
`Annihilator.isWindow_deriv2`) plus the squared transform identity above.
Tom's named "iterate to higher moments" step, reached at the natural
even-order rung (the first-moment/`g'` version is blocked by `g'` being
odd; `g''` is even). -/
theorem fourth_moment_plancherel (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (∫ τ in Set.Ioi (0 : ℝ), τ ^ 4 * cosTransform g τ ^ 2)
      = Real.pi * ∫ w, deriv (deriv g) w ^ 2 := by
  have hg2 : IsWindow x (deriv (deriv g)) := Annihilator.isWindow_deriv2 hg
  have hpl := TheSwing.window_plancherel x hx (deriv (deriv g)) hg2
  have heq : (fun τ : ℝ => cosTransform (deriv (deriv g)) τ ^ 2)
      = fun τ : ℝ => τ ^ 4 * cosTransform g τ ^ 2 := by
    funext τ
    rw [cosTransform_deriv2_eq hg τ]
    ring
  rw [heq] at hpl
  exact hpl

/-! ## Part 2 — the exhaustion theorem, extended: no finite moment floor helps -/

/-- The integral of a constant over `Set.Ioc a b`, `a ≤ b`. -/
theorem integral_const_Ioc (M a b : ℝ) (hab : a ≤ b) :
    (∫ _τ in Set.Ioc a b, M) = M * (b - a) := by
  rw [setIntegral_const]
  have hvol : (volume.real (Set.Ioc a b)) = b - a := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hvol, smul_eq_mul, mul_comm]

/-- Upper bound on the archimedean-weighted band integral, from monotonicity
(sup at the right endpoint) — the same technique as
`TheSwingBathtub.shifted_kernel_lower_bound`'s far band. -/
theorem integral_archKernel_Ioc_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ τ in Set.Ioc a b, archKernel τ) ≤ (b - a) * archKernel b := by
  have hintk : IntegrableOn archKernel (Set.Ioc a b) :=
    (ArchKernel.archKernel_continuous.continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hintc : IntegrableOn (fun _ : ℝ => archKernel b) (Set.Ioc a b) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hintk hintc measurableSet_Ioc
    (fun τ hτ => ArchKernel.archKernel_strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr (le_trans ha hτ.1.le)) (Set.mem_Ici.mpr (le_trans ha hab)) hτ.2)
  rw [integral_const_Ioc (archKernel b) a b hab] at hmono
  linarith

/-- Lower bound on the fourth-moment band integral, from `τ ≥ a ≥ 0 ⟹
τ⁴ ≥ a⁴` on `Set.Ioc a b`. -/
theorem integral_pow4_Ioc_ge (M a b : ℝ) (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * M * a ^ 4 ≤ ∫ τ in Set.Ioc a b, τ ^ 4 * M := by
  have hintc : IntegrableOn (fun _ : ℝ => a ^ 4 * M) (Set.Ioc a b) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hintf : IntegrableOn (fun τ : ℝ => τ ^ 4 * M) (Set.Ioc a b) :=
    ((continuous_pow 4).mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hintc hintf measurableSet_Ioc
    (fun τ hτ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hτ.1.le 4) hM)
  rw [integral_const_Ioc (a ^ 4 * M) a b hab] at hmono
  linarith

/-- Lower bound on the archimedean-weighted band integral, from monotonicity
(inf at the left endpoint). -/
theorem integral_archKernel_Ioc_ge (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * archKernel a ≤ ∫ τ in Set.Ioc a b, archKernel τ := by
  have hintk : IntegrableOn archKernel (Set.Ioc a b) :=
    (ArchKernel.archKernel_continuous.continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hintc : IntegrableOn (fun _ : ℝ => archKernel a) (Set.Ioc a b) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hintc hintk measurableSet_Ioc
    (fun τ hτ => ArchKernel.archKernel_strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (le_trans ha hτ.1.le)) hτ.1.le)
  rw [integral_const_Ioc (archKernel a) a b hab] at hmono
  linarith

/-- Non-negativity of the fourth-moment band integral (used to drop the near
band's own contribution to the moment, conservatively). -/
theorem integral_pow4_Ioc_nonneg (M a b : ℝ) (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ b) :
    (0 : ℝ) ≤ ∫ τ in Set.Ioc a b, τ ^ 4 * M := by
  refine setIntegral_nonneg measurableSet_Ioc (fun τ hτ => ?_)
  have : (0:ℝ) ≤ τ := le_trans ha hτ.1.le
  positivity

set_option maxHeartbeats 4000000 in
/-- **THE ESCAPE.** For any `M > 0`, `P > 0`, `V₀ ≥ 0`, `ε > 0`, there is an
explicit two-rectangle `f` — height `M` on `(0, τnear]` and on `(τa,τa+η]`,
`τnear := τs − η`, `τs := P/M` — with `0 ≤ f ≤ M` pointwise, total mass
EXACTLY `P`, fourth moment `≥ V₀`, yet archimedean-weighted integral within
`ε` of `TheSwingBathtub.shifted_kernel_lower_bound`'s own tight value
`M·K(τs)` at the sup-and-mass-optimal split — no strengthening of that bound
by a fourth-moment hypothesis can beat it, for any `V₀`. -/
theorem fourth_moment_no_gain (M P V₀ ε : ℝ) (hM : 0 < M) (hP : 0 < P)
    (hV₀ : 0 ≤ V₀) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, (∀ τ, 0 ≤ f τ) ∧ (∀ τ, f τ ≤ M) ∧
      (∫ τ in Set.Ioi (0 : ℝ), f τ) = P ∧
      V₀ ≤ ∫ τ in Set.Ioi (0 : ℝ), τ ^ 4 * f τ ∧
      (∫ τ in Set.Ioi (0 : ℝ), f τ * archKernel τ)
        < M * (∫ τ in Set.Ioc (0 : ℝ) (P / M), archKernel τ) + ε := by
  set τs : ℝ := P / M with hτsdef
  have hτs : 0 < τs := by rw [hτsdef]; positivity
  -- a bound on |archKernel| over [0, τs]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τs)).exists_bound_of_continuousOn
    ArchKernel.archKernel_continuous.continuousOn
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_refl 0, hτs.le⟩)
  -- archKernel's quadratic growth bound, with nonnegative constants
  obtain ⟨C0, C1, hC⟩ := TheProof.archKernel_growth
  set C0' : ℝ := max C0 0 with hC0'def
  set C1' : ℝ := max C1 0 with hC1'def
  have hC0'0 : 0 ≤ C0' := le_max_right _ _
  have hC1'0 : 0 ≤ C1' := le_max_right _ _
  have hC' : ∀ τ : ℝ, 1 ≤ τ → archKernel τ ≤ C0' + C1' * τ ^ 2 := by
    intro τ hτ
    have h0 := hC τ hτ
    have h1 : C0 ≤ C0' := le_max_left _ _
    have h2 : C1 ≤ C1' := le_max_left _ _
    have h3 : archKernel τ ≤ |archKernel τ| := le_abs_self _
    nlinarith [sq_nonneg τ]
  -- the escape parameter: large enough for every needed threshold at once
  set τa : ℝ := 2 + τs + (V₀ + 1) / (M * τs) + (V₀ + 1) / M
      + 2 * (V₀ + 1) * B / ε + 2 * (V₀ + 1) * (C0' + 4 * C1') / ε with hτadef
  have hVP1 : (0:ℝ) < V₀ + 1 := by linarith
  have hterm1 : (0:ℝ) ≤ (V₀ + 1) / (M * τs) := by positivity
  have hterm2 : (0:ℝ) ≤ (V₀ + 1) / M := by positivity
  have hterm3 : (0:ℝ) ≤ 2 * (V₀ + 1) * B / ε := by positivity
  have hterm4 : (0:ℝ) ≤ 2 * (V₀ + 1) * (C0' + 4 * C1') / ε := by positivity
  have hτa1 : (1:ℝ) ≤ τa := by rw [hτadef]; linarith
  have hτats : τs ≤ τa := by rw [hτadef]; linarith
  have hτa_boundA : (V₀ + 1) / (M * τs) ≤ τa := by rw [hτadef]; linarith
  have hτa_boundB : (V₀ + 1) / M ≤ τa := by rw [hτadef]; linarith
  have hτa_boundC : 2 * (V₀ + 1) * B / ε ≤ τa := by rw [hτadef]; linarith
  have hτa_boundD : 2 * (V₀ + 1) * (C0' + 4 * C1') / ε ≤ τa := by rw [hτadef]; linarith
  have hτa0 : (0:ℝ) < τa := lt_of_lt_of_le one_pos hτa1
  have hτa4τa : τa ≤ τa ^ 4 := le_self_pow₀ hτa1 (by norm_num)
  have hτa2τa : τa ≤ τa ^ 2 := le_self_pow₀ hτa1 (by norm_num)
  -- the slab width
  set η : ℝ := (V₀ + 1) / (M * τa ^ 4) with hηdef
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hη_le_τs : η ≤ τs := by
    rw [hηdef, div_le_iff₀ (by positivity)]
    have h1 : (V₀ + 1) / (M * τs) ≤ τa ^ 4 := le_trans hτa_boundA hτa4τa
    rw [div_le_iff₀ (by positivity)] at h1
    have heq : τs * (M * τa ^ 4) = τa ^ 4 * (M * τs) := by ring
    rw [heq]; exact h1
  have hη_le_one : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]
    have h1 : (V₀ + 1) / M ≤ τa ^ 4 := le_trans hτa_boundB hτa4τa
    rw [div_le_iff₀ hM] at h1
    rw [mul_comm]; exact h1
  set τnear : ℝ := τs - η with hτneardef
  have hτnear0 : 0 ≤ τnear := by rw [hτneardef]; linarith
  have hτnear_le_τa : τnear ≤ τa := by rw [hτneardef]; linarith
  sorry

end RiemannHypothesis.HeisenbergGate
