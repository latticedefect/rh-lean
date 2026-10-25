import RiemannHypothesis.WidthInduction

/-!
# TheClose — the width-induction close, assembled to the mandate's exact target

**MANDATE.** Prove `RiemannHypothesis.StabilityHypothesis` (`WeilForm.lean:111`), the
statement `∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g`. `TheSwing.
stability_iff_rh` (proved, pure trio, already in the tree) shows this is character-for-
character the Riemann Hypothesis: `StabilityHypothesis ↔ RiemannHypothesis`. That fact
fixes the honest standard for everything below: nothing here CLOSES the mandate — doing
so unconditionally would BE a proof of RH — and no route already in this tree closes it
either (the concrete Brandt-tower/mirror-mode witness is proved in `MirrorLimit.lean` to
diverge rather than converge to the needed constant; the finite-block certificate
`StabilityBand.HeadCertificate` is explicitly "not kernel-checked" by its own file;
`FlankStep.lean`'s own search record finds no domination/Asano-step lemma for its cross
term anywhere in the tree or the corpus). What is delivered instead, per the mandate's
own fallback clause: the strongest unconditional theorem already available, restated in
the mandate's own vocabulary so its reach is visible, and the sharpest reduction the
tree's newest machinery (`WidthInduction.lean`, dated 2026-09-02, the width-percolation
shape) supports — with the residual stated as ONE named Prop built entirely from the
tree's own objects (`WidthInduction.StepCondition`, `WidthInduction.rung`), not a
paraphrase of RH or of Stability itself.

**SEARCH SPHERE PACKING FIRST — the rebuild rule (binds this dispatch, verbatim).** The
vendored Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build, derivation, or
agent dispatch: (1) search the corpus under MATHEMATICAL names (not our project names —
the nomenclature differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search. Absence
claims require an exhaustive SHOWN search (terms listed). THE THIRD CORPUS: our own
sibling namespaces — `ClassicalRH/` (incl. `Confluence/`), `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` under `lean_rh_final` — are corpora under the SAME rule. Every
search sweeps them; every absence claim covers them.

**The search run (terms shown).** This file is pure composition of five already-proved
files, each read in full below; nothing in it is reproved. `grep -rn "StepClosure|
stability_of_step_closure|stability_of_certificate_and_step|stability_unconditional_
band" RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd` — 0 hits before this file
(confirmed new: this exact composition of the unconditional band with the width
induction does not already exist). `grep -rn "Cohn.Elkies|linear programming bound|
LP bound|Asano|domination" SpherePacking` for a windowed positivity closure of this
shape or a cross-term domination lemma — the only structurally parallel object anywhere
is the Cohn–Elkies LP bound, already recorded as non-substitutable by `WeilForm.lean`'s
own audit line (the packing corpus has no notion of a "window level" at all, confirmed
absent by the same grep run also over `SpherePacking`, exactly as `WidthInduction.
lean`'s own search record already states). No corpus content is used by this file; it
stands entirely on the project's own five files below, cited by name, not paraphrase.

## The five bricks this file stands on (read in full, reused verbatim, none reproved)

* `RiemannHypothesis/WeilForm.lean` — `IsWindow`, `weilForm`, `StabilityHypothesis`.
* `RiemannHypothesis/TheSwing.lean` — `stability_iff_rh` (the price, both directions,
  pure trio, `StabilityHypothesis ↔ RiemannHypothesis`) and `exists_stability_region_
  unconditional` (Stability on `(1, X₀)` for an explicit `X₀ > 1` — **no hypotheses at
  all**, the strongest unconditional theorem in the tree along this route, per that
  file's own "Part 4 — THE PARTIAL CLOSE, UNCONDITIONAL").
* `RiemannHypothesis/StabilityBand.lean` — `HeadCertificate`, `stability_band_of_
  certificate'` (Route B below; explicitly flagged there as "not kernel-checked").
* `RiemannHypothesis/FlankStep.lean` — the Asano/Lee–Yang flank-step machinery
  (`stability_step`, `stability_step_of_exists`), reused through `WidthInduction.
  StepCondition`, which is `stability_step_of_exists`'s `hex` block copied verbatim.
* `RiemannHypothesis/WidthInduction.lean` (2026-09-02, the tree's newest assembly) —
  `StabilityAt`, `StepCondition`, `rung`, `stabilityHypothesis_of_base_and_step` — the
  width-percolation shape whose base this file discharges unconditionally.

## What is proved here (pure trio, no `sorry`, additive — no existing file touched)

* `stability_unconditional_band` — `TheSwing.exists_stability_region_unconditional`
  restated in `WidthInduction`'s `StabilityAt` vocabulary, so Route A's base is visibly
  unconditional (no certificate, no Sage numerics) before the induction fires.
* **Route A — `stability_of_step_closure` — the designated answer to the mandate's
  fallback clause.** The base is `stability_unconditional_band`, taken at the midpoint
  `x₀ = (1+X₀)/2` of the band it supplies (so `1 < x₀ < X₀` from `1 < X₀` alone, no
  further numeric input needed). The ONLY hypothesis is `StepClosure c`: the flank step
  condition holds at every rung of every geometric ladder of ratio `c`, from every base
  level `> 1`.
* Route B — `stability_of_certificate_and_step` — the same composition with the base
  supplied instead by a `StabilityBand.HeadCertificate` (Sage ball-arithmetic, not
  kernel-checked). Included for completeness: two independent ways to discharge the
  base, the same residual either way.

## Where it stops (stated so it cannot be laundered)

Both routes reduce `StabilityHypothesis` — literally RH, by `TheSwing.stability_iff_rh`
— to `StepClosure c`: `WidthInduction.StepCondition` holding along an infinite ladder.
Unfolded, `StepCondition x₁ x₂` demands (i) stability on the flank `g·(1−χ)` at the
wider level and (ii) a Cauchy–Schwarz bound between the inner and outer pieces of every
window (`FlankStep.stability_step`'s `hcross`). `FlankStep.lean`'s own search record
(read in full above) is explicit that no domination/Asano-step lemma for that cross
term exists anywhere in this tree or the corpus. (i) is a stability statement in its own
right and (ii) is exactly as hard, level by level, as Stability restricted to that pair
of levels. Nothing below manufactures a proof of either; `StepClosure c` is delivered as
the one precisely-named open hypothesis, not resolved.
-/

namespace RiemannHypothesis.TheClose

open RiemannHypothesis
open RiemannHypothesis.WidthInduction

/-! ## The unconditional base, in `StabilityAt` vocabulary -/

/-- **Unconditional.** There is a level `X₀ > 1` below which every window is stable, with
no hypothesis at all — `TheSwing.exists_stability_region_unconditional`, restated so
`StabilityAt` reads directly off it. -/
theorem stability_unconditional_band :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ x : ℝ, 1 < x → x < X₀ → StabilityAt x :=
  TheSwing.exists_stability_region_unconditional

/-! ## Route A — the residual as ONE hypothesis on the unconditional base -/

/-- **The residual, named.** The flank/Asano step condition (`WidthInduction.
StepCondition`) holds at every rung of every geometric ladder of ratio `c`, starting
from any base level `x₀ > 1`. This is the exact fact `FlankStep.stability_step`'s
`hflank`/`hcross` pair demands at every step of the width induction, stated in the
tree's own objects — not RH, not `StabilityHypothesis`, not a paraphrase of either. -/
def StepClosure (c : ℝ) : Prop :=
  ∀ x₀ : ℝ, 1 < x₀ → ∀ n : ℕ, StepCondition (rung x₀ c n) (rung x₀ c (n + 1))

/-- **Route A — the designated close of the fallback clause.** `StabilityHypothesis`
from `StepClosure c` alone: the base is `stability_unconditional_band` (no certificate,
no Sage numerics), taken at the midpoint `x₀ = (1+X₀)/2` of the band it supplies (which
satisfies `1 < x₀ < X₀` from `1 < X₀` alone); the residual is exactly `StepClosure c`,
ONE named hypothesis, in the tree's own vocabulary. -/
theorem stability_of_step_closure {c : ℝ} (hc : 1 < c) (hstep : StepClosure c) :
    StabilityHypothesis := by
  obtain ⟨X₀, hX₀, hband⟩ := stability_unconditional_band
  have hx₀gt1 : (1 : ℝ) < (1 + X₀) / 2 := by linarith
  have hx₀ltX₀ : (1 + X₀) / 2 < X₀ := by linarith
  have hbase : ∀ x : ℝ, 1 < x → x ≤ (1 + X₀) / 2 → StabilityAt x :=
    fun x hx hxx₀ => hband x hx (lt_of_le_of_lt hxx₀ hx₀ltX₀)
  exact stabilityHypothesis_of_base_and_step hx₀gt1 hc hbase
    (hstep ((1 + X₀) / 2) hx₀gt1)

/-! ## Route B — the same reduction from a certified numeric base -/

/-- **Route B.** The same width-induction close, with the base discharged instead by a
`StabilityBand.HeadCertificate` (Sage-verified ball arithmetic; that file's own "What is
NOT proved here" records it as not kernel-checked). Included for completeness:
whichever base is preferred, the residual is the same step condition, at the one ladder
starting from `x₀`. -/
theorem stability_of_certificate_and_step {x₀ c T : ℝ} (hx₀ : 1 < x₀) (hT : 0 < T)
    (hc : 1 < c) (hcert : StabilityBand.HeadCertificate x₀ T)
    (hstep : ∀ n : ℕ, StepCondition (rung x₀ c n) (rung x₀ c (n + 1))) :
    StabilityHypothesis :=
  stabilityHypothesis_of_base_and_step hx₀ hc
    (StabilityBand.stability_band_of_certificate' hx₀ hT hcert) hstep

end RiemannHypothesis.TheClose
