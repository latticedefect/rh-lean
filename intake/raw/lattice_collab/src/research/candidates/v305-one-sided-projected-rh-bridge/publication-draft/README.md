# V305 publication preparation — source-only draft

No V305 acceptance, release or registration is asserted here. The independent
reviewer's final intended-object verdict and fresh rebuild evidence are pending.
This directory contains documentation and a declarative metadata template;
there is no new executable publication adapter. The reproduction example has
not been executed or syntax-tested. Root must review its exact source before use.

The complete candidate endpoint is
`DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound`:

```lean
(sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
(h : OneSidedProjectedTwoWidthBound sigma) : RiemannHypothesis
```

The literal premise in `OneSidedProjectedMellin.lean` is

```lean
∀ epsilon : ℝ, 0 < epsilon → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
  ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
    sigma * V298.Dtilde x w V282.f ≤ C * x ^ epsilon
```

One fixed sign is outside every epsilon, cutoff, starting point and width.
The reader uses the actual `f n = Λ(n) − 1`, exact real-start sharp cuts and
all prime powers. The n=1 compensation and compact initial-interval corrections
remain in the analytic composition. No absolute `ProjectedTwoWidthBound` premise
may be silently introduced. This draft supplies no arithmetic bound, original
H/S/I closure, unconditional RH proof or novelty claim. Accepted V298/V265
conditional bridges, V200 transfer and the actual-height connection retain
their existing scopes.

The frozen author record is evidence of a candidate build, not independent
acceptance: 37 upstream modules, four owned modules and `V305Audit` (42 total);
108 owned constants, 108 exactly-once axiom records, and 1,133 direct constants
from 234 modules. The reported axioms are only `propext`, `Classical.choice`
and `Quot.sound`. See the full pins in [PROJECTION_TEMPLATE.json](PROJECTION_TEMPLATE.json).
The author freeze `dd5742e1` pins 143 files, including rebuildable objects.

The four owned modules are `NonnegativeMellinBoundary`,
`RealZetaNonvanishing`, `OneSidedProjectedMellin` and `OneSidedProjectedRH`.
Preserve the complete unit and audit; a helper-only publication does not
establish the endpoint. Recorded source ownership is Claude analytic author
for the first module, Antigravity real-axis author for the second, and Codex
integration for the final two, with root staging/cleanup recorded in the plan.
Final reviewer identity must be checked against every author contribution.

[INTEGRATION.md](INTEGRATION.md) gives the post-acceptance sequence and exact
registry/map destinations. [REPRODUCE.md](REPRODUCE.md) gives a portable checkout
translation of the frozen command graph. It does not invoke machine-specific
driver scripts, native cache paths or the pending reviewer harness.

The template follows V298 release-r2 and the V303 publication adapter. V305's
changes are limited to the unit/module/audit names, counts, source pins, the
conditional endpoint, absolute repository-contained author-freeze keys, and
the plan's embedded source provenance. Final review schemas and all of their
hashes remain explicit nulls until the reviewer supplies them. No V304
continuation/retry machinery is needed.

After final independent acceptance, use the existing verifier convention:
`RELEASE.status = lean_verified` describes the verified theorem unit,
`proof_status = lean_conditional` describes its mathematical classification,
and `open_assumptions = ["OneSidedProjectedTwoWidthBound sigma"]` remains
explicit. Canonical claim status is `lean_conditional`. The template itself
stays `DRAFT_NOT_ACCEPTED`; it must not enter `verified_proof_units`.

Keep full raw `run/V305Audit.log` and the unchanged derived compatibility
`evidence/lean-full-check.log`, with `NORMALIZATION.json` linking them to the
author audit and parser. The compatibility log is not kernel stdout. Preserve
source/object/log hashes, exact commands and independent review links in
essential provenance records. Do not ship actual objects, dependency caches,
private wrapper output, credentials, provider/session exports or transcripts.
Original frozen local evidence is never rewritten to make it portable.

No tests, builds, publication scans, network actions or Git actions were run
for this draft. Only the new files in `publication-draft/` were authored;
frozen sources, review evidence, accepted releases and registries are untouched.
