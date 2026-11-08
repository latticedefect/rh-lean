# V199 original off-profile gate decay

Candidate unit: original finite-X bound and actual uniform polylog cutoff consequence.
Author: `/root/v199_author`; scalar envelope helper: `/root/v199_envelope`.
Independent review is required before promotion. RH remains open.

## Exact endpoints

`DesertOctavian.V199.actual_offProfileGate_uniform_bound` proves one real C>0,
chosen before every real X≥2 and every real t with |t|≥1, such that

    |V176.offProfileGate X t| ≤ C * X^5 * (X^16 / |t|)^(1/7681).

`DesertOctavian.V199.actual_offProfileGate_uniform_polylog_decay` instantiates
that bound at the unchanged actual gate: for every real a>0 and η>0 there is
T>1 such that every t≥T and every 2≤X≤(log t)^a satisfy |offProfileGate X t|≤η.

## Intended objects and argument

GateBounds imports the genuine V198 correlation bound and V178 outer-average
identity, alongside unchanged MixedGate and actual ShellGrowth. It proves a
norm bound under the whole-profile complement indicator separately for every
outer/return/return triple. The two complete ordered return sums contribute
shellCard(n)^2; only the outer sum is averaged. The exact V178 shell-three minus
shell-two expression retains the original signs. The normalization lemma
`offProfile_norm_le_ratio` explicitly leaves

    shellCard(n) / collisionNormalization(n) * (2*B).

No second inverse return cardinality is introduced. The proved lower bound
collisionNormalization(n)≥2 supplies its weaker ≥1 consequence. Actual shell
cardinality satisfies shellCard(n)≤25^8*n^4. V198's m^16 factor is bounded at
m≤3 and separated using positive real powers, while n≤X supplies the common
cutoff factor. All original physical composite correlation data remain inherited
from V198: physical k/12, both outer occurrences, both inverse norms, literal
order, entire sphere and whole-profile nonmatch. No old pairOverlap estimate is
used as a composite estimate.

The actual carrier is proved to have unit norm. The real-part norm bound and
finite-sum triangle inequality are applied directly to the original V176 gate.
Every n in the original Finset.Icc 2 floor(X) obeys n≥1 and n≤X. Those support
facts justify original gateWeight nonnegativity. The quartic return count is
combined with the one n restoring gateWeight/n; n^5≤X^5 and the exact V175
`gateWeight_div_le` reduce the complete finite weighted sum to its already
proved summable Mangoldt majorant. Every prime power, square-root weight,
original taper and exact floor cutoff remain unchanged.

One valid universal constant is

    C = 2 * 25^8 * C_V198 * (3^16)^(1/7681) * (M+1),
    M = tsum V175.mangoldtMajorant.

M≥0 and C_V198>0 give C>0 without requiring a new prime estimate.

PolylogWindow proves the explicit positive-real envelope conversion to
C*(log t)^(a*(5+16/7681))/t^(1/7681). It then applies the already proved
`DesertTransfer.polylog_envelope_tends_zero` and chooses max(2,T) to satisfy
all positivity premises. OffProfileGateDecay discharges the generic helper's
only substantive bound premise with the actual finite gate endpoint. The helper
has no separate promotion and no mathematical hypothesis remains conditional.

## Validation and boundaries

The portable checker verifies 60 immutable input/context pins and all 251
baseline source/object/log identities, then freshly builds 23 actual supplier
modules, GateBounds, PolylogWindow, OffProfileGateDecay and Audit (27 targets).
Audit selects constants by defining module across every namespace, including
private and generated names, and checks all transitive axioms.
The pinned offline image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`;
Lean is 4.28.0 at the repository's pinned dependencies and default proof limits.
The checker has no owner-driver dependency; host ownership checks guard writes
and builds externally. `NEXT_TASK.md` is historical navigation, excluded from
immutable compiler enforcement.

The independent complement is not identified with original H-G pair error.
No independent mixedGate bound, baseline sign, signed one-height inequality,
or RH implication is proved. The previously proved actual-height connection
is preserved. Uniform original H-G transfer, independent signed control and
exact RH implication remain separate obligations.

Fresh combined validation passed all27 targets with every proof log empty.
All39 owned defining-module constants (10 public,0 private,29 generated) have
only permitted foundational axioms. Generated declarations include the V178
outerOffProfileAverage equation produced in GateBounds and all tactic auxiliary
proofs/simp declarations; none are omitted by namespace filtering. All22 shared
V198 supplier triples and the helper source/object/log triple are byte-identical
to their checked prior counterparts. All60 immutable pins, historical navigation
pin,251 baseline triples and27 fresh target triples match at author freeze.
No tracked prior source/release/map was changed. No author/helper/build jobs
remain. Independent review and root integration are pending.

Final build, full axiom inventory, source freeze, helper handoff, all diagnostic
logs, exact commands and preservation identities are retained under evidence/
and FREEZE.json. The first sandbox Docker access failed before Lean startup;
authorized escalation succeeded. Earlier routine Lean iteration diagnostics and
the helper image-digest typo are retained; the unchanged final build passes.
