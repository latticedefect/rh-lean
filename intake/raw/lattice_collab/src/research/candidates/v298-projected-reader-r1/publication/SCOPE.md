# V298 projected reader: accepted scope

The fresh 38-module author build and independent 40-module reproduction passed,
with complete transitive axiom audits and independent intended-object review.
Root accepts the two results below. Git publication is recorded separately.
RH remains open.

The unconditional theorem `DesertTargetAudit.V298.combined_abs_le` bounds

```text
|Dtilde x w V282.f
 + sum q in Icc 2 (V295.Q x w), vonMangoldt q * lowerColumn x w q|
  <= 13 * C0 * (1 + log (4*x))
```

for every real `x >= 256` and `w = 2` or `w = 4`. The expression keeps the
complete signed lower-column sum, every Mangoldt-weighted prime power and the
exact cutoff. `V282.f` is the actual von Mangoldt function minus one. The bound
controls the combination; neither summand receives a separate bound.

The conditional endpoint is exactly

```lean
DesertTargetAudit.V298.riemannHypothesis_of_projectedTwoWidthBound
  (h : DesertTargetAudit.V298.ProjectedTwoWidthBound) : RiemannHypothesis
```

Here H is the assertion that for every real `epsilon > 0` there exist real
`C, X0` such that every real `x >= X0` satisfies
`|Dtilde x 2 V282.f| + |Dtilde x 4 V282.f| <= C*x^epsilon`.
**H remains open.** The endpoint targets Mathlib's actual `RiemannHypothesis`;
the analytic suppliers in this conditional chain are proved, while the stated
arithmetic hypothesis is retained explicitly.

The projected H, original `TwoWidthBound`, original signed height-dependent
gate obligation S and moving-height implication I remain distinct. V200's
uniform transfer and the actual-height connection are preserved. No separate
summand estimate, original S/I closure, equivalence of H with RH or unconditional
RH follows from V298. The optional absolute lower-column comparison remains a
paper triangle comparison; a Lean lower-column-to-RH theorem is outside this
unit.

The owned audit covers all 14 mathematical defining modules and all 823 owned,
private and generated constants, with exactly 823 transitive axiom records.
It records 1,635 directly used external constants across 307 modules. Only
`propext`, `Classical.choice` and `Quot.sound` are permitted. The unchanged
`OriginalMellinRH` module supplies used declarations through that transitive
audit; unused legacy endpoints are not thereby independently enumerated.
The independent audit also covers all 51 surface-harness constants. All 38
author sources, objects and logs match the fresh run, with zero retries.
H implies RH is proved; RH implies H is not established by this unit.

See [REPRODUCE.md](REPRODUCE.md) for the unexecuted portable recipe. Raw compiler
audits, source/object identities, commands and exit codes carry the build
provenance. The compatibility log is explicitly derived metadata.
