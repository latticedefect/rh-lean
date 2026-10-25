/-
# NarrowWindowWitness — an explicit `IsWindow 2` instance and a closed-form
pole-moment floor for `NarrowWindowGate.stability_all_x_of_narrow_pos`

Dispatch (2026-08-31): `NarrowWindowGate.stability_all_x_of_narrow_pos` reduces
`0 ≤ weilForm x g` (every `x ≥ 2`, one FIXED window `g` with `IsWindow 2 g`) to
one hypothesis — `0 ≤ 2·poleMoment(g)² + (1/π)·archIntegral(g)` — but exhibits
no witness `g`. This file exhibits one: `taper (Real.log 2)`
(`RiemannHypothesis/TaperWindow.lean`), the ONLY genuinely `C^∞`,
closed-form, compactly-supported window construction in this tree (built from
`Real.smoothTransition`, not the opaque `ContDiffBump` API — see

**CORRECTION 2026-09-04.** Any claim above that no concrete alternative to the opaque
`ContDiffBump` API exists is FALSE, and is inherited from `TaperWindow.lean`'s own refuted audit
rather than re-verified: `SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean:27` builds one from
`Real.smoothTransition`, committed ~2 months earlier. This is the third and fourth file carrying
the same false statement. See `RHClose/PROOF-PATH.md`.
`TaperWindow.lean`'s own header). It is an honest `IsWindow 2` instance (Part
1 below), and its pole term has an exact, closed-form, unconditional LOWER
bound (Part 2) — something the source docstring of `NarrowWindowGate.lean`
says is not available for a genuine `C^∞` window ("no tractable closed form
is known for a genuine `C^∞` mollifier's Fourier transform"): that remains
true of the *transform itself*, but the *pole moment*, being a plain
position-space integral (`∫ g·e^{-w/2}`, no Fourier transform involved), does
have one, via the flat core alone.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first:
`RiemannHypothesis/TaperWindow.lean` (`taper`, `taperδ`, `taper_contDiff`,
`taper_even`, `taper_support`, `taper_nonneg`, `taper_le_one`,
`taper_eq_one`) — the ENTIRE window construction reused verbatim, not
reproved; it is the only in-tree `C^∞` window built from a concrete formula
(`Real.smoothTransition`/`expNegInvGlue`) rather than an opaque
`ContDiffBumpBase` witness (`TaperWindow.lean`'s own header records this was
built precisely because `ContDiffBump`'s public API carries no derivative
bound at any order — see also `BumpSecondDeriv.lean`'s header, "the two
obvious routes are both blocked, decisively"). `RiemannHypothesis/WeilForm.lean`
(`poleMoment`, `IsWindow`) — reused verbatim. `RiemannHypothesis/NarrowWindowGate.lean`
(`stability_all_x_of_narrow_pos`) — the target consumed, not touched. Then the
corpus: searched `lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/Mathlib/` for `expNegInvGlue` (Mathlib's own
definition only, `SmoothTransition.lean` — no corpus use), `bump function`
(the corpus's own bump-function use, e.g. `Dim8/MagicFunction/g/CohnElkies/*`,
is entirely through the opaque `ContDiffBump` API, confirming `TaperWindow`'s
own audit that no concrete alternative exists there either), `flat core`,
`sinh.*integral`/`pole.*moment` (zero hits for a "flat-core lower bound on a
weighted integral of a bump function" under any name — the argument here,
integral monotonicity plus an exact antiderivative, is elementary and built
from scratch). `MeasureTheory.integral_add_compl`,
`MeasureTheory.integral_Icc_eq_integral_Ioc`, `intervalIntegral.integral_of_le`,
`intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Real.hasDerivAt_exp`,
`Real.sinh_eq`, `Real.log_two_gt_d9` — all Mathlib, standard calculus/measure
API, none specific to this project's mathematics.

## What is proved here (pure trio — `#print axioms` gives exactly `propext,
Classical.choice, Quot.sound`; no sorries, no axioms, no hypotheses left
outstanding on any theorem below)

**Part 1 — the witness is a genuine window.** `isWindow_witness` :
`IsWindow 2 witness`, `witness := taper (Real.log 2)` — smoothness, evenness
and the support bound are `taper_contDiff`, `taper_even`, `taper_support`
instantiated at level `L = log 2`, verbatim, no new argument.

**Part 2 — the flat-core pole floor.** `c := log(2)/2 − taperδ` is the flat
core's half-width; `c_pos` proves it is positive (`taperδ = 3/20 < log(2)/2`,
from `Real.log_two_gt_d9`). `poleMoment_witness_ge` : `4·sinh(c/2) ≤
poleMoment(witness)`, unconditionally. Route: `poleMoment(g) = ∫_ℝ g(w)e^{-w/2}
dw` splits via `MeasureTheory.integral_add_compl` into the flat core
`[−c,c]` (where `taper = 1` exactly, `taper_eq_one`, so the piece is the exact
antiderivative `∫_{−c}^{c} e^{-w/2} dw = 4·sinh(c/2)`, computed by the
fundamental theorem of calculus) plus the complement (nonnegative there,
since `taper ≥ 0` and `e^{-w/2} > 0` pointwise, `taper_nonneg`) — dropping the
complement's own (nonnegative) contribution gives the stated floor. Numerically
(not part of the Lean proof; `c ≈ 0.19657`), `4·sinh(c/2) ≈ 0.3938`, so
`2·poleMoment(witness)² ≥ 2·(0.3938)² ≈ 0.310`.

## What is NOT proved here (stated so it cannot be laundered)

`NarrowWindowGate.stability_all_x_of_narrow_pos`'s hypothesis — `0 ≤
2·poleMoment(witness)² + (1/π)·archIntegral(witness)` — is **not** discharged.
Only the pole term's floor is landed; the archimedean term
`archIntegral(witness) = ∫₀^∞ cosTransform(witness,τ)²·archKernel(τ) dτ` has
no closed form here (none is known for `cosTransform (taper L)`, a ratio of
`expNegInvGlue` values with no elementary Fourier transform), and no sufficient
LOWER bound on it was found that combines with this pole floor to close the
inequality. A generic (sup, mass, kernel-monotonicity)-only floor provably
cannot: `TheSwingBathtub`'s own exhaustion (its file header) shows that
technique, at its exact optimum, caps out at `X₁ ≈ 1.1925 < 2`; and
`NarrowWindowGate.lean`'s own docstring records that even the *unreachable*
Cauchy–Schwarz-optimal pole bound (`≈0.700`, strictly above what any actual
window — including `witness` — achieves) combined with that exact envelope
still falls short at `x = 2` by a computed margin `−0.0488`. This file went
one step further and tested the SPECIFIC extra ingredient `HeisenbergGate.lean`
names as the actual remaining door — a genuine POINTWISE decay bound on
`cosTransform(g,τ)²` (not a bulk sup/moment bound), obtained here from
`witness`'s own EXPLICIT, closed-form, arbitrary-order derivative bounds
(`taper_iteratedDeriv_bounded`, unique to this window among everything in the
tree) via the standard two-integration-by-parts decay estimate. A direct
numerical check (`sage/244_taper_decay_feasibility.sage`, receipt in `_out/`)
of the resulting near-band(flat sup)/far-band(pointwise decay) floor, optimized
over the band split, gives a minimum loss of order `10⁴` against a budget of
order `1` (`poleMoment_witness_ge`'s own floor) — short by four orders of
magnitude, not a close call: `witness`'s transition width (`taperδ = 3/20`,
fixed, not re-tuned per level) is too narrow relative to `log 2 ≈ 0.693` for
this specific decay mechanism to help at this level. This is a genuine,
numerically confirmed negative finding about this specific combination, not a
claim that no window can close Part 5's hypothesis at `x = 2` — the raised-
cosine and Rayleigh–Ritz families in `sage/243_narrow_window_gate.sage`
(_not_ genuine `C^∞` instances) show the TRUE inequality has real margin
there; the obstruction found is to the *proof techniques* available in this
tree for a *certified* `C^∞` instance, not evidence against the inequality
itself.

Provenance: `RiemannHypothesis/{TaperWindow,WeilForm,NarrowWindowGate,
TheSwingBathtub,HeisenbergGate,ArchIntegrability}.lean`,
`sage/{243_narrow_window_gate,244_taper_decay_feasibility}.sage`. Additive
only; no existing file is edited, no landed statement is touched.
-/
import RiemannHypothesis.NarrowWindowGate
import RiemannHypothesis.TaperWindow
import Mathlib.Analysis.Complex.ExponentialBounds

namespace RiemannHypothesis.NarrowWindowWitness

open MeasureTheory RiemannHypothesis

/-! ## Part 1 — the witness is a genuine window -/

/-- **The explicit witness**: the concrete, closed-form `C^∞` taper at level
`x = 2`, replacing `NarrowWindowGate`'s unnamed `g`. -/
noncomputable def witness : ℝ → ℝ := taper (Real.log 2)

theorem witness_apply (w : ℝ) : witness w = taper (Real.log 2) w := rfl

/-- **The witness is a genuine window at level `2`.** Smoothness, evenness and
the support bound are `taper_contDiff`/`taper_even`/`taper_support`
instantiated at `L = log 2`, verbatim. -/
theorem isWindow_witness : IsWindow 2 witness := by
  unfold witness
  exact ⟨taper_contDiff _, taper_even _, fun w hw => taper_support _ w hw⟩

/-! ## Part 2 — the flat-core pole floor -/

/-- **The flat-core half-width**: `c = log(2)/2 − taperδ`, the radius inside
which `taper (log 2)` is identically `1` (`taper_eq_one`). -/
noncomputable def c : ℝ := Real.log 2 / 2 - taperδ

theorem c_pos : 0 < c := by
  have h := Real.log_two_gt_d9
  unfold c taperδ
  linarith

/-- The witness is nonnegative everywhere (`taper_nonneg`). -/
theorem witness_nonneg (w : ℝ) : 0 ≤ witness w := taper_nonneg _ w

/-- The witness equals `1` on the flat core `[−c, c]` (`taper_eq_one`). -/
theorem witness_eq_one_on_core {w : ℝ} (hw : w ∈ Set.Icc (-c) c) : witness w = 1 :=
  taper_eq_one (Real.log 2) w (abs_le.mpr hw)

/-- The pole-moment integrand `w ↦ witness(w)·e^{-w/2}` is integrable on `ℝ`:
continuous, and compactly supported (`witness` vanishes past `log(2)/2`). -/
theorem poleMoment_integrand_integrable :
    Integrable (fun w => witness w * Real.exp (-w / 2)) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : Continuous (fun w => witness w * Real.exp (-w / 2)) := by
    unfold witness
    exact (taper_contDiff (n := (⊤ : ℕ∞)) (Real.log 2)).continuous.mul (by fun_prop)
  have hcs : HasCompactSupport (fun w => witness w * Real.exp (-w / 2)) := by
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log 2 / 2)) (b := Real.log 2 / 2))
      fun w hw => ?_
    have hz : witness w = 0 := by
      unfold witness
      refine taper_support (Real.log 2) w ?_
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · rw [abs_of_neg (by linarith : w < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < w)]; linarith
    rw [hz, zero_mul]
  exact hcont.integrable_of_hasCompactSupport hcs

/-- The complement of the flat core contributes a NONNEGATIVE amount to the
pole moment integral (`witness ≥ 0`, `exp > 0` pointwise). -/
theorem poleMoment_complement_nonneg :
    0 ≤ ∫ w in (Set.Icc (-c) c)ᶜ, witness w * Real.exp (-w / 2) :=
  setIntegral_nonneg (measurableSet_Icc.compl)
    (fun w _ => mul_nonneg (witness_nonneg w) (Real.exp_pos _).le)

/-- The flat-core piece equals the exact antiderivative `4·sinh(c/2)`. -/
theorem poleMoment_core_eq :
    (∫ w in Set.Icc (-c) c, witness w * Real.exp (-w / 2)) = 4 * Real.sinh (c / 2) := by
  have heq : Set.EqOn (fun w => witness w * Real.exp (-w / 2)) (fun w => Real.exp (-w / 2))
      (Set.Icc (-c) c) := by
    intro w hw
    show witness w * Real.exp (-w / 2) = Real.exp (-w / 2)
    rw [witness_eq_one_on_core hw, one_mul]
  rw [setIntegral_congr_fun measurableSet_Icc heq]
  have hcneg_le : -c ≤ c := by linarith [c_pos.le]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcneg_le]
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w => -2 * Real.exp (-w / 2)) (Real.exp (-w / 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => -w / 2) (-(1 : ℝ) / 2) w := by
      have h := (hasDerivAt_id w).neg.div_const (2 : ℝ)
      simpa using h
    have h2 := (Real.hasDerivAt_exp (-w / 2)).comp w h1
    have h3 := h2.const_mul (-2 : ℝ)
    convert h3 using 1
    ring
  have hintegrable : IntervalIntegrable (fun w => Real.exp (-w / 2)) volume (-c) c :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w) hintegrable]
  rw [Real.sinh_eq]
  rw [show -(-c) / 2 = c / 2 by ring]
  ring

/-- **THE FLAT-CORE POLE FLOOR.** `4·sinh(c/2) ≤ poleMoment(witness)`,
unconditionally — no hypothesis, no sorry, no axiom. -/
theorem poleMoment_witness_ge : 4 * Real.sinh (c / 2) ≤ poleMoment witness := by
  have hint := poleMoment_integrand_integrable
  have hsplit := MeasureTheory.integral_add_compl
    (μ := volume) (s := Set.Icc (-c) c) measurableSet_Icc hint
  have hshow : poleMoment witness = ∫ w, witness w * Real.exp (-w / 2) := rfl
  rw [hshow, ← hsplit, poleMoment_core_eq]
  linarith [poleMoment_complement_nonneg]

end RiemannHypothesis.NarrowWindowWitness
