---
name: lean-proof-review
description: Independently review a proposed desert-RH Lean result against its intended objects, hypotheses, builds, and transitive axioms. Use for proof or release review, not as a substitute for authoring the missing mathematics.
---

# Independent Lean proof review

Review a concrete candidate proof and the claim it is meant to establish.
The reviewer must not be its author. If assigned your own proof, request a
different active mathematical worker or root to review it; do not mark it
independently reviewed yourself. Keep the coordinator non-authoring.

Read applicable project instructions and the canonical WORKFLOW, CURRENT and
proof map under `lattice-graph/research/rh-coordination/`. Reuse a successful unchanged recovery check from this turn, or run
`resume.py --check-only`, and reconcile the supplied source hashes with the
current task packet. For interrupted reviews use
[recovery](../../references/recovery.md). This review does not choose a new
research route or authorize edits to frozen sources.

Start from the exact candidate and substantive dependencies; use targeted reads,
not the whole research history. Preserve actual objects, every quantifier,
original weights/height/cuts, and distinguish finite or abstract certificates
from their intended realization. Identify any premise retaining the desired
estimate or another open supplier. Check what dependency the result advances;
positivity or a bounded correction alone is not signed control or RH. Apply
historical failures only at their stated scope. The author's summary is a
navigation aid, not independent evidence.

## Check evidence without needless reruns

Use [proof and release requirements](../../references/proof-release.md).
Inspect the successful reproducible build, Lean/mathlib versions, source hashes,
and named transitive axiom output. A filename, existing `.olean`, empty log,
token scan, exact external computation, or author assurance is not sufficient
machine-check evidence. Reuse intact saved validation; request a fresh check
when changed sources, missing coverage or a concrete concern warrants it.

Require standard permitted axioms only, no admissions, custom unproved axioms,
native shortcuts, or raised limits. Match the audited declarations to the
claimed endpoints and dependencies. A complete finite theorem remains finite;
an abstract theorem with an unproved actual-object identification stays conditional.

## Deliver a bounded verdict

Aim for a 300-word handoff with details in the review artifact; mathematical
scope takes priority over this soft limit. Avoid duplicate reviewers unless a
concrete unresolved issue requires another perspective.

Record reviewed hashes, exact declarations, imported assumptions and evidence
paths. Give PASS at the **stated scope**, or concrete corrections with file/line
references and a description of the impact. Distinguish semantic review from
build/axiom validation; report missing evidence as missing, not as failure of
the mathematics. Do not relabel `paper_argument`, `exact_external` or
`numerical_discovery` as Lean proof.

Write the review only in the assigned new review path, update the small task
packet, and return the verdict to root and coordinator. Root owns integration
and the minimal map; the reviewer does not silently repair historical sources
or approve their own later edits. A proof changed after review needs assessment
of the changed claim/dependencies before the reviewed status is reused.
