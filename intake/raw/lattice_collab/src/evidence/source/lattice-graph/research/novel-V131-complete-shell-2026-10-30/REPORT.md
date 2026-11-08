# V131: complete quadratic-state shell return

**Lean proved; independent semantic review and fresh build PASS.** This connects
the V130 per-branch representation to the existing complete shell return and
original weighted gate. It is an exact interface, not a new signed bound.

For every n and every ordered pair i,j in the original `ShellIndex n`, set

    Q(n,i,j,y) = B(P(physicalVec j), B(P(physicalVec i), P(unweigh y))).

The underlying endpoint is literally j⋆(i⋆y), with the original physical
lattice scale and sphere measure. The intended identity is

    (card(shell n))⁻¹ Σ_i Σ_j ∫ phase_t(Q(n,i,j,y)) / phase_t(P(unweigh y))
      = fullNormRatioReturn n t,

for every n≥1 and every real t. The normalization is one inverse shell
cardinality. `quadraticShellReturn_eq_fullNormRatioReturn` proves this identity.
Every ordered pair remains present, including distinct pairs
with coincident outputs. No matrix average replaces the branch family.

The proof first identifies Q with the quadratic state of `physicalEndpoint`,
then identifies the phase ratios pointwise. The sum therefore equals the
existing `fullShellReturn`. Its passage to `fullNormRatioReturn` uses the
existing almost-everywhere norm-ratio theorem with n≥1; it does not assert
an everywhere logarithm-of-ratio identity at zero.

`quadraticReturnGate_eq_actualReturnGate` retains the original `DesertTransfer.gateWeight`,
`collisionNormalization`, and `Finset.Icc 2 ⌊X⌋₊`. The target equality to
`actualReturnGate` is for every real X,t. All integers, including all prime
powers, remain in the finite sum. The existing amplitude/cosine expansion
retains its full unestimated amplitude.

This establishes the complete ordinary n-shell interface of the quadratic
state. It does not identify a newly chosen signed history source, prove J=n,
bound a signed coefficient, or establish RH. The original actual-height
connection remains the same proved connection, now expressed through P/B.

The exact selected target and prior suppliers are in
[V130 NEXT_PROOF](../novel-V130-branch-state-2026-10-30/NEXT_PROOF.md),
V115 `NaturalReturn.lean`/`ActualGate.lean`, and V130
`formalization/QuadraticBranch.lean`. The coordinator's bounded duplicate
check found the saved target specification and the prior coordinate-return
theorems, not a completed quadratic-shell interface. This is integration of
proved ingredients, not a claim of a new general mathematical construction.

The remaining discovery must name a complete richer signed source, its
positive/negative classes and its per-integer coefficient, then supply an
additional universal constraint on the original weighted return. The V121
frequency expansion and V124/V128 compensation must be reused at their exact
scopes. Independent signed control, uniform H−G transfer and the exact
moving-height gate-to-RH implication remain separate open obligations.

The [independent review](review/REVIEW.md) validates 10 public declarations and
28 substantive upstream suppliers: 38 named transitive axiom audits, using
only `propext`, `Classical.choice`, and `Quot.sound`. Both pinned Lean 4.28
builds are clean at default limits; their two compiled objects are identical.
All 18 local dependency source/object pairs and 40 hashes match preserved
release evidence. The [release validation](VALIDATION.json) records all 7,243
prior research Lean sources unchanged and two new proof/audit files.

The separate [joint-source screen](screen/SCREEN.md) is **paper/source
reconciliation, not part of the Lean proof review**. Root checked its literal
rotation substitutions and scope against the existing sphere-invariance and
zero-height suppliers. It defines an optional complete joint reader and an
independent full-profile count coefficient, rather than assuming an integer
frequency for each path. Its all-height proportional-calibration obstruction
does not rule out large-height calibration with a defect. No nonzero response,
uniform gain or universal coefficient law is established. No numerical scan
was run. The [next target](NEXT_TARGET.md) prioritizes a decisive structural
or complete exact coefficient check before further formalization of that
candidate.
