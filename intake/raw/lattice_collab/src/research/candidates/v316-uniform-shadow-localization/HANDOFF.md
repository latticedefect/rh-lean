# V316 handoff

**Status.** Frozen (FREEZE.json, SHA256 21713eb5703d00395d004eff4945a54294d37208a79f280f96966d356a4ef3fe). Author: Claude formalizer subagent.

**Independent review.** Codex fresh non-author review: PASS at the T1–T4 scope, with no corrections.
- Fresh rebuild: five modules return code 0. Objects and the audit log are byte-identical to the freeze.
- Rebuild hashes: BUILD_RESULT 291cbba1…, AXIOM_AUDIT b31bf51a….
- Review copy: review/REVIEW_PUBLIC.md (the local original is 6620e1f4…).

**Scope sources.**
- Codex V316_UNIFORM_SHADOW_LOCALIZATION_LEAN_SCOPE_V1.md (0391ae1a…).
- Accepted PAPER review REVIEW_AGG1_UNIFORM_HARMONICG_BOUND_V1.md (1c2a7dfc…).

**Rebuild.** Inside the official rh_collab runner (12 GB, 4 threads, no GPU), with a fresh granted directory under .build/v316-uniform-shadow-localization/:

```
python3 -B research/candidates/v316-uniform-shadow-localization/check.py --output <fresh-dir> --write-host <host> --write-session <session>
```

**Open.**
- V305 OneSidedProjectedTwoWidthBound for σ = ±1.
- Any signed estimate on largeShadow.
- The prime-only R* theorem (Codex PAPER 1efc6044; AG RS1 d6ac9cc7 at Y0 = ⌊2√x⌋, unreviewed).
