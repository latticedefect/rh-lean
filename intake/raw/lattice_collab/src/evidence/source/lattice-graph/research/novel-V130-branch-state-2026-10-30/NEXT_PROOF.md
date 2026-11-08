# Exact successor: complete shell interface, then signed-coefficient discovery

The V130 law is per branch. Its caller-supplied family is not an identification
of the complete arithmetic source. The following small interface theorem is
available from existing proved suppliers; it is a mechanical calibration step,
not a new signed estimate.

For n≥1, i,j : `ShellIndex n` and y : `ClockSphere`, define

    Q(n,i,j,y) = liftedStar (P(physicalVec j))
                  (liftedStar (P(physicalVec i)) (P(unweigh y))).

The order j⋆(i⋆y) is exactly `NaturalReturn.physicalEndpoint`. Prove

    ((shell n).card : ℂ)⁻¹ *
      Σ i : ShellIndex n, Σ j : ShellIndex n,
        ∫ y, statePhase t Q(n,i,j,y) / statePhase t P(unweigh y)
          ∂sphereMeasure
      = fullNormRatioReturn n t

for every real t. The normalization is inverse shell cardinality, not its
square. Use `quadraticState_star` and `statePhase_eq`, then
`fullNormRatioReturn_eq_fullShellReturn`. Keep that theorem's n≥1 hypothesis
and existing almost-everywhere norm-ratio bridge; do not introduce an
everywhere log-ratio identity at zero.

Substitute this equality into the existing `actualReturnGate`, using the
unchanged `DesertTransfer.gateWeight`, `collisionNormalization`, and
`Finset.Icc 2 ⌊X⌋₊`. This keeps all integers, prime powers, exact cuts and real
height. It does not assert J=n or alter the original amplitude.

Sources (relative to `lattice-graph/research/`):

- `novel-V115-lean-foundations-2026-10-29/NaturalReturn.lean`:
  `physicalEndpoint`, `fullShellReturn`, `fullNormRatioReturn`,
  `fullNormRatioReturn_eq_fullShellReturn`.
- `novel-V115-lean-foundations-2026-10-29/ActualGate.lean`:
  `actualReturnGate`, `actualReturnGate_eq`.
- V130 `formalization/QuadraticBranch.lean`:
  `quadraticState_star`, `statePhase_eq`.

Do not confuse this complete n-shell interface with the missing identification
of a new signed history source. Before further discovery, name that complete
source, its positive and negative index classes and its per-n pushforward
coefficient, keeping all multiplicities and joint information. Inspect the
existing V121 shifted-root frequency coefficients and V124/V128 compensation
before claiming a new coefficient law. A new constraint must control the
original signed reader; a rewritten sum or positive quadratic energy does
not provide that bound. Do not default to the separate fixed-source P/T route.

No successor proof or experiment has been started. Freeze/review V130 first;
then use a fresh bounded task packet. The independent signed inequality,
uniform actual transfer and exact growing-height RH implication remain open.
