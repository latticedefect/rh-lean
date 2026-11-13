import RiemannHypothesis.AnnihilatorAssembly

/-!
# CriterionClosed — the downstream twin of `weil_criterion_windows`

The Weil-1952 citation (`weil_criterion_windows`, `WeilForm.lean`) is retired
here as a PROVED theorem of this tree, character-identical in statement, by
composing two pieces that were already closed:

* `weil_criterion_of_domination` (`Retirement.lean`) — Weil's criterion FROM
  the domination socket, by the two-line contrapositive (pure trio);
* `AnnihilatorAssembly.domination_annihilator` — the domination socket itself,
  discharged by the annihilator assembly's Zone 2 taper rebuild (pure trio,
  2026-08-30).

Neither piece cites anything: `#print axioms weil_criterion_windows_proved`
is the standard trio only. The axiom stays in `WeilForm.lean` as a tombstone
(its own docstring records the retirement path this file walks); consumers on
the root path re-point to the theorem below.

## Why a separate file

`weil_criterion_of_domination` lives in `Retirement.lean`, which imports
`Close.lean` and the whole knife campaign; `WeilForm.lean` sits far upstream
of both, so the axiom's own home file cannot see its proof without an import
cycle. The twin therefore lands DOWNSTREAM of the assembly and the consumers
move to it — the statement is unchanged, only the provider is.

Provenance: `RiemannHypothesis/WeilForm.lean` (the axiom being retired, and
`StabilityHypothesis`), `RiemannHypothesis/Retirement.lean`
(`DominationHypothesis`, `weil_criterion_of_domination`),
`RiemannHypothesis/AnnihilatorAssembly.lean` (`domination_annihilator`).
Corpus check (rebuild rule, 2026-08-31): no Weil-criterion / explicit-formula
positivity reduction exists in the vendored Sphere-Packing-Lean corpus
(searched `weil_criterion`, `WeilCriterion`, `explicit formula` — the hits are
the Dim8/Dim24 magic-function special-value files, the Cohn–Elkies LP bound
being the structurally parallel but non-substitutable analogue, as
`WeilForm.lean`'s own audit line records) nor in Mathlib, whose
`Mathlib/NumberTheory/LSeries/RiemannZeta.lean` carries only the
`RiemannHypothesis` statement itself. The reduction this file stands on is
the project's own `Retirement.lean`.
-/

namespace RiemannHypothesis

/-- **Weil's criterion on windows — PROVED** (2026-08-31). The statement of
the `weil_criterion_windows` axiom (`WeilForm.lean`), character for character,
now as a theorem of this tree: nonnegativity of the truncated Weil form on
every even compactly supported window at every level `x > 1` implies every
nontrivial zero of ζ lies on `Re s = ½`.

Proof: the contrapositive engine `weil_criterion_of_domination` applied to the
discharged knife `AnnihilatorAssembly.domination_annihilator` — an off-line
zero buys a window with `weilForm x g < 0`, which Stability forbids. Both
inputs are pure trio, so `#print axioms` on this theorem is exactly
`propext, Classical.choice, Quot.sound` — no citation. -/
theorem weil_criterion_windows_proved :
    StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  weil_criterion_of_domination AnnihilatorAssembly.domination_annihilator

end RiemannHypothesis
