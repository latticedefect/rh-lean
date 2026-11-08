# Accepted V213 polylog-window equivalence wall

**Lean verified with independent intended-object review.** V213 is a scoped WALL, not progress on the signed bound. It proves that there is one M>=0, the V176/V175 arithmetic remainder constant, such that for every real a>0 and every eta>0 there is T>1 with abs(V176.mixedGate X t - V159.c_id * originalMangoldtGate X t) <= M + eta for every real t>=T and every real X with 2<=X<=(Real.log t)^a. With V201 c_id<0 and the same M and T, for every height function L a window lower bound -L t <= V176.mixedGate X t gives originalMangoldtGate X t <= (L t + M + eta)/(-V159.c_id), and for every U a window upper bound originalMangoldtGate X t <= U t gives V159.c_id * U t - (M + eta) <= V176.mixedGate X t. The proof composes V176 mixedGate_arithmetic_remainder_bound, V199 actual_offProfileGate_uniform_polylog_decay and V201 actual_c_id_neg by the triangle inequality and division by -c_id>0. On these polylog windows the actual mixed reader carries no information beyond c_id times the original gate up to M + eta, so a mixedGate lower bound and a signed originalMangoldtGate upper bound are interchangeable there; V213 supplies neither bound. Heights are positive, t>=T>1; no all-real abs(t) endpoint is claimed. The original gateWeight, exact floor, taper, every prime power, carrier, mixedGate, offProfileGate and c_id are unchanged. No signed G/H bound, growing-height statement or RH implication follows. Actual height and V200-V212 retain their proved scopes; the independent signed bound and exact growing-height RH implication remain open.

One owned mathematical module, WindowWall, composes the accepted V176
arithmetic remainder bound, the V199 uniform polylog off-profile decay and the
V201 negative baseline, with three proved real-number helpers. Thirty-five
V177-V199 and V201 candidate dependency modules are freshly rebuilt from their
immutable pinned sources with WindowWall and Audit. Only the WindowWall
defining module determines the owned inventory, including private and
generated constants. No exact external calculation is a Lean premise.

[WindowWall.lean](WindowWall.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log).
All 37 fresh source/object/log triples match; 251 baseline module
identities match. All 5 defining-module constants
(5 public, 0 private,
0 generated) pass complete standard-axiom audits at default
limits. No empirical premise occurs.

The wall: on every polylog window the open independent mixed-reader lower
bound and the signed upper bound for the original gate G are equivalent up to
M + eta, and V213 supplies neither. V202-V212 refine only the coefficient side
of mixedGate = c_id * G + residualGate + offProfileGate, which cannot close the
parent obligation. The complete original carrier-weighted mixedGate lower
bound, signed H/G moving-height upper control and exact RH implication remain
open. Actual height and V200-V212 stay proved.

Frozen author/discovery artifacts retain author-stage history; RELEASE/current STATE record
acceptance. No successor is launched by integration.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v213-window-wall/check.py --output .build/v213-native
```

In shared motu, check the driver before recovery and every write. Immutable
pins remain enforced; NEXT_TASK is historical navigation. Focused commit and
verified normal push precede any further proof unit.
