# Existing 24-root loop and prime-output context

2026-10-30. Source recovery, not a new mathematical release. V129 remains
the latest reviewed release. One bounded exact replay duplicated the existing
`Generations/Roots24.lean` result; no new proof or rebuild is needed.

## Which object and which fractions?

The 24 field roots `mu24={zeta^k : k mod24}` form a cyclic group under the
ordinary field product. On exactly those same vectors the project's octavian
product is instead `zeta^a star zeta^b = zeta^(rootMul a b)`.
Existing Lean proves closure (`roots_star`), the field comparison
(`roots_field`), identity (`roots_unit`), the Moufang law (`roots_moufang`)
and nonassociativity (`roots_nonassoc`). These are operation-specific claims;
ordinary additive Z/24Z remains a cyclic group.

The table supplies the explicit distinction

    zeta star zeta = -1,
    (zeta star zeta^2) star zeta^3 = zeta^8,
    zeta star (zeta^2 star zeta^3) = zeta^16.

The superscripts label FIELD powers. In the star loop, the 18 indices not
divisible by4 square to -1, while the six remaining roots keep the sixth-root
field multiplication. The nontrivial element orders are therefore2,3,4,6.
The even-index12-root subloop is associative and noncommutative
(`mu12_assoc`, `mu12_noncomm`); the full24-root loop is not associative.

| Question | Relevant labels |
| --- | --- |
| Field rotation orders within mu24 | Divisors2,3,4,6,8,12,24; corresponding steps1/d |
| Single-element star cycles | Orders2,3,4,6; their reciprocal cycle lengths are not automatically root-tower dimensions |
| Primitive field roots / conjugate labels | k=1,5,7,11,13,17,19,23; angles k/24 turns, not1/k |
| Project root-family degree | Every positive integer d is already covered by RootTower; no restriction to divisors24 follows from that theorem |

The formal source for the loop is
`../lean-generations-2026-10-26/Generations/Roots24.lean`.
`SOURCE_CHECK.json` records its unchanged baseline hash, complete body match
in the saved merged source, eight named standard-axiom audits, and the exact
match of the replay's24 roots and576 products to the old Lean tables.
The prior independent scope review is
`../all-lean-rh-map-audit-2026-10-29/SIGNED_BOUND_REVIEW.md:41`.
The replay in `discovery/` remains exact external; it adds no proof claim.

## What prime-valued outputs already retain

The V129 actual quarter fiber at N=3 has common quarter data
(17/2,26/3,15/2), center349 and cubic orientations-3,+3. Its exact outputs
are241,457. Existing V110 Lean also certifies that both are prime. Thus
primality does not select one of these orientations. Within a fixed nonzero
quarter fiber, the output J determines C through J=A+12NC; it does not
recover every original coordinate or history.

V110's independently reviewed PAPER theorem gives J=r^2*d with d squarefree
and every prime divisor of d congruent to1mod24. Consequently prime J must
be1mod24 at that paper scope. The bounded source audit found no later
actual-coordinate Lean proof of the universal prime-support restriction.
It is necessary, not a criterion ensuring primality, and J is still not
identified with the original RH gate index. See the saved
`../rh-coordination/plugin-runtime/worker-notes/prime-output-source-audit.md`.

## Next use

Reuse the exact root loop when selecting the phase-sensitive state update:
study its left/right actions on actual lattice lifts, retaining operation,
order and parentheses, and determine which additional state information
controls J. An explicit table or history log alone is not a new RH estimate.
The complete original weighted-return calibration, independent signed bound,
uniform transfer and exact RH implication remain open. No successor is running.
