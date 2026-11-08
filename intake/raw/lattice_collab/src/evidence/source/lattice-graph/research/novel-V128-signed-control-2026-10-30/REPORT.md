# V128: retained signs, shell readouts and the arithmetic boundary

2026-10-30. **Universal shell readout law: Lean proof and independent review
passed.** The separate finite discovery screens retain their external/paper
scope. No original-weight signed bound, new source calibration or RH proof
is supplied.

## Both signs, through three levels

The user's question is how coexisting positive and negative components, with
their interactions, affect higher-level integer values. Preserve the full
signed, ordered history record before applying a scalar readout. A difference
of two totals is not automatically sufficient for future operations. No choice,
average or cancellation is required merely to store this state.

Track three interfaces explicitly: desert histories and root residues;
complete physical shells and their operations; then the outer integer fibers
and original weighted observable at actual height. At each interface prove
the map, its normalization and which information it preserves. An algebraic
identity about one readout does not identify the whole retained state.

Existing Lean starting points already include
`Generations.halfEuler_mul_opposite`: every sign family times its opposite
reconstructs the finite full product; and `DesertRoot.residueKernel_complement`,
`residueKernel_mul`, `residueKernel_refinement`: complementary integer kernels,
carries and retained higher digits. These are not new discoveries. Their
identification with a retained octavian ordered-history mechanism and the full
original-weight reader is a separate obligation.

## The objects and the decision

Let x and z range over the complete physical octavian shells of positive norms
m and n. The first factor x acts first. Write R_x for its normalized sphere
rotation, I for the physical unit-i rotation, and g_t for the existing actual
sphere clock at real height t. For every actual sphere input y, retain both
responses:

    O(x,z) = g_t(R_z R_x y),
    J(x,z) = g_t(R_z I R_x y),
    delta(x,z) = J(x,z) - O(x,z),
    tau(x,z) = (x star z)_0.

Tau is the octavian scalar coordinate; it is not a field embedding, energy
or a new root degree. The pair (O,J) retains both responses attached to the
same history. These two responses are distinct from the positive/negative
source-order sign. The latter sign and all factor/order labels must also be
retained. Neither distinction is an assumed quantum model.

Define a decision rule A_theta on each history: use J when tau<0, use O when
tau>0, and use (1-theta)O+theta J when tau=0. Theta may be any complex scalar
for the algebraic identity. Real theta in [0,1] describes a convex readout.
No choice is required to define or retain the joint state h -> (O_h,J_h).
Theta is an optional scalar projection, not a necessary collapse. A higher-level
operation could inspect joint information such as O_h times conjugate(J_h).
That operation and its relation to G would require their own proof. Keeping two
aggregate totals is weaker: complete-shell compensation already makes those
totals equal, while history-indexed joint information can still differ.

## Why the complete output changes

The actual shell involution x -> -x flips tau. Both O and J remain unchanged:
each transformed endpoint changes sign and the actual field norm is even.
Therefore the summed delta over tau<0 equals that over tau>0. V124's already
verified complete-shell unit-i compensation gives sum(delta)=0. Consequently,
writing Z=sum_(tau=0) delta, the exact boundary law is

    sum A_theta - sum O = (theta - 1/2) Z.

At theta=0 the change is -Z/2; at theta=1 it is +Z/2; at theta=1/2 it is zero.
This identifies the entire effect of the specified decision. It does not
estimate Z or say that every other continuation obeys this same law.

The formalization proves the law for every positive m,n, every real t and every y in
the actual ClockSphere, with no enumeration premise. Probability normalization,
the literal forward-minus-reverse source and finite external shell-pair weights
are retained. Arbitrary path-dependent reweighting would need its own invariance
proof. The general Z includes inserted minus original; removing the original
zero-trace source requires a separate supplier.

The [independent review](review/REVIEW.md) passed a fresh pinned Lean 4.28
build of all 33 public declarations and 14 named upstream audits, with only
`propext`, `Classical.choice`, `Quot.sound`. Fresh objects match the author
freeze. The reviewed mathematical sources are unchanged. The preserved
`review/integration-report-reviewed.md` is the earlier report snapshot;
this integration adds the completed status, user clarification and separately
scoped joint discovery below without changing the proved theorem.

## What the discovery calculations establish

The [history screen](history/REPORT.md) computed a nonzero complete zero-trace
response to Q squared at one actual input. It then reused all 576 saved
necessary-compatible coprime-six paths. After exact projective matrix grouping,
every insertion selector depending only on tau cancels on that saved support.
The independent rational [integration replay](integration_support_check.json)
confirms the trace-by-trace cancellation using the reviewed Prime multiplication
table. These are exact external results; cached shell completeness and universal
calibration have not been turned into Lean premises.

The [nearby-height screen](reader/REPORT.md) rejected a centered reader: its
preserving-return coefficient is zero, so a small remainder cannot recover G.
Its analytic asymptotic argument remains paper-level. Its finite rational phase
certificates do not prove an asymptotic or an RH bound.

The [same-history joint screen](joint/REPORT.md) keeps all 576 original records
and both matrices per history. Its original marginal is balanced; its inserted
marginal is not. There are 132 joint projective classes, 120 with nonzero signed
counts. Twenty-four negative histories leave the saved support under the
complete-shell compensating reindexing. Thus this is neither a complete joint
source nor a two-zero-marginal example. Its exact nonzero cross moment detects
retained joint information at the specified input; it is not an integer-return
calibration or an every-height inequality. See the separate joint review for
finite arithmetic and semantic scope.

The [joint review](joint-review/REVIEW.md) passed one byte-identical bounded
replay and independent recount at exact external finite scope. No part of
that calculation is promoted to Lean. Its original frozen report's pending
review label records the author checkpoint; this review records the later verdict.

## Remaining task

First establish the actual continuation and integer-return map of a retained
signed state, preserving both signs, factor labels, root residues and order.
Compare its complete-shell readout with the original arithmetic observable,
retaining a nonzero, exactly identified coefficient. Do not make cancellation
a condition for studying the state. If a quotient or a net difference is used,
prove it sufficient for the relevant future operations. The O/J experiment is
one diagnostic, not a compulsory definition of the user's higher-level state.
An independent quantitative law is then still needed, preserving every prime
power, original weight, taper, cutoff and actual height. Test the exact interface
before an expensive scan or unrelated finite-count formalization.

The uniform H-G transfer, independent signed inequality and exact moving-height
G-bound-to-RH implication remain separate open obligations. V127 P/T remains an
available fixed-source proof task; the user's priority is universal signed control.
