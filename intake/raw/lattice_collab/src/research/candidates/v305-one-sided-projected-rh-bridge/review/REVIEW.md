# V305 independent acceptance review

**PASS at the stated conditional scope.** Reviewer `/root/v305_independent_acceptance`
is a fresh nonauthor. No mathematical defect or missing analytic supplier was found.
Root retains acceptance, registration and publication authority.

The reviewed endpoint is
`DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound`:
for explicit real sigma with sigma=1 or sigma=-1,
`OneSidedProjectedTwoWidthBound sigma` implies actual Mathlib `RiemannHypothesis`.
Its sole substantive unproved premise is literally:

```text
for every real epsilon>0, there exist real C>=0 and X0>=256 such that
for every real x>=X0 and each real w=2 or w=4,
sigma * V298.Dtilde x w V282.f <= C * x^epsilon.
```

The fixed sign precedes every quantifier. The sharp half-open real block,
ordinary log-mean projection, f=vonMangoldt−1, every prime power, n=1 compensation
and compact initial interval are retained. General nonnegative Mellin continuation,
signed holomorphy, positive-real zetaReg nonvanishing, H-free initial convergence,
Fubini and entire P/Q composition are all supplied. Accepted V298 multiplier
coverage and actual-zeta implication complete the endpoint without the old
absolute bound. Detailed source reasoning is in [SOURCE_REVIEW.md](SOURCE_REVIEW.md).
The arithmetic premise, original H/S and moving-height I remain OPEN; this is
not an unconditional RH proof or a new arithmetic estimate.

Independent evidence passes: **44 fresh targets**, Lean4.28.0 `-j1`, default
limits, no compiler failures/retries, and empty logs for all42 non-audit targets.
All42 author source/object/log triples are byte-identical. The51 reviewer surface
theorems verify literal objects, fully expanded premise, exact supplier types and
root RH; the main theorem has exactly its three intended explicit binders.
Every108 candidate constant (35/11/25/37 by the four defining modules), including
private/generated constants, has exactly one transitive axiom record. The disjoint
51 surface constants are also audited once. Only `propext`, `Classical.choice`,
`Quot.sound` occur; no admissions, custom axioms, native shortcuts or raised limits.
The1133 candidate direct constants cover234 defining modules; the union with190
surface direct constants covers245 modules, with identities pinned. Accepted37
upstream source provenance is reused; mathlib's frozen compiled cache is the
explicit trust boundary and was not rebuilt/downloaded/changed.

The initial preflight failed before any Lean invocation because of one relative
versus absolute freeze-key lookup. Its9 files and raw log remain in
`preflight-initial/`; the reviewed one-line metadata correction is recorded in
[PREFLIGHT_CORRECTION.json](PREFLIGHT_CORRECTION.json). The corrected run completed
in347.5165s (compiler327.6728s), peak1,023,009,856bytes. Supervisor exit0 and full
lock/slot cleanup are recorded in `evidence/SUPERVISOR.json`.

Reviewed identities:

- Author143-file freeze: `dd5742e16a5b276082e201c43e37d85208271680f6495db967ec684256c40ab9`.
- Four owned sources: A `d3a827ff9350c903dee830d65bb2f0d6e93a67afc19b9a43cfcd978ec24c5669`; B `31d100167891e791b53e7b27d35e14fafe4fc25022180f35363df07d5e5c7460`; preparation `b7c20db340b1c28cd18f5401dac211ed666d0ae61cd18ff2a7c2888e03f2f91f`; composition `706a6f1e8b0f2f1348bfb8e096125c3d1542b417fedb496f6cca1c7e933d59de`.
- Review plan: `cb09f6c781bd23691da49aa5339f0e83c332f709f5034d4d9245753b25c99b90`.
- Independent build: `bebbdbd7f5f49c81bb982a970a055dcd055bdbbbc0e2edfd58499ebdee86d0a1`.
- Sanitized supervisor: `bafc6d759431f491efd5627304122841852512b6dce641253ee52c7777fa72f5`.

No live reviewer jobs, further compiler work or mathematical corrections remain.
