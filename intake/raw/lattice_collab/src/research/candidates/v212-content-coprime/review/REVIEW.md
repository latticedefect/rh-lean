# V212 independent review: actual content-coprime profile obstruction

Verdict: **PASS at the stated scope.** No corrections.

Reviewer: fresh `rh:reviewer` subagent, packet `v212-review`. I am not the author;
FREEZE.json names `claude:v212-author (rh:formalizer)`. This review is semantic
review plus a fresh build and axiom validation. It does not promote any claim; only
canonical STATE can record `lean_verified`.

## Scope

This PASS covers `DesertOctavian.V212.actual_content_coprime_profile_obstruction`
and `DesertOctavian.V212.actual_content_coprime_odd_profile_obstruction`, exactly as
frozen. Both are a necessary support condition only (the literal V206 two-coordinate
support). They give no classification of profile-equal pairs and no realization
claim. They give no weighted signed bound, mixedGate/H-G control, growing-height
statement or RH implication. The parent obligation
`actual_mixedGate_independent_polylog_lower_bound` stays open.

## Reviewed hashes

- FREEZE.json `12c8fe09a42232941c5e47fd4e6eaad460f8553b27ee1f75ecbab95263379258` (matches packet)
- ContentCoprime.lean `dc6cc7b40d8cff5a974d36d29cad5d604285fe2d75aef8e14b8989797f0f0eab`
- Audit.lean `9c40b5d571634e6649dafc58f9070f2733a4665aad2fdeef688081f852bc7152`
- check.py `c7e85e1437ed49ef577dc935206a5fcebb2a0b44929df6605cdd0c64054bbf9d`
- INPUTS.json `3edd8d2367043cf3b609a0c9d311c6743c553c49437e819ae390237b4b3b63b6`

Every FREEZE record matches the current files: 37 files with their byte sizes, 26
objects with their source hashes, the author BUILD_RESULTs (-02 final and -01
superseded) and the host log. All 40 INPUTS.json pins match the current files. The
check script verifies 39 of them as build pins; NEXT_TASK.md is navigation only.

## Build and axiom audit (rerun, not reused)

- The driver gate passed (exit 0; claude drives, revision 3).
- Command: `check.py --docker --output .build/v212-review-01 --upstream .build/source-rebuild-final-2026-10-31`.
  - This uses the offline pinned image `sha256:615d1fbc…`, network none and default limits.
  - The packet's command left out `--upstream`, and the default `.build/proofs` does not exist in this worktree.
  - So I used the same checked upstream as the author and as the V210/V211 fresh reviews. This is a note for the packet, not a defect in the candidate.
- Result: PASS, exit 0, Lean 4.28.0 (commit 7e01a1bf).
  - 26/26 targets passed, and 251 upstream modules were hash-verified.
  - Every source hash equals FREEZE, and all 26 objects are byte-identical to the author build.
  - All 25 non-Audit compiler logs are empty.
  - BUILD_RESULT `d4ab791c92bc762b3c1260db8cd5756657faa85110de8be8d720a0c8a023860c`.
- Audit by defining module: ContentCoprime has 18 owned constants (10 literal public, 0 private, 8 generated `_proof_*`).
  - Each depends only on a subset of {propext, Classical.choice, Quot.sound}.
  - The axiom sets are identical to the author's audit.
- check.py differs from `v210-coprime-scalars/check.py` only in unit renames, the 38->39 pin count, the scope string, the owned module, and the 21->26 target list (V210 and V211 modules now built fresh). No check is removed or weakened.
  - The tool, manifest, Lean, image and dependency-HEAD hashes are identical to the V210/V211 review builds.

## Reviewer inspection (`review/Inspect.lean`, log `review/Inspect.log`)

I compiled this file against `.build/v212-review-01` in the same offline image. It
exited 0 with no errors or warnings. It found the following:

- The fully qualified statements use the real `DesertOctavian.ShellIndex`, `V158.shellMap`, `sphereFieldNorm`, `ClockSphere`, `physicalVec` (`(1/12) • castZ`), `V206.knownPlane`/`inA`/`inB`, and the V210/V211 suppliers. The V212 namespace introduces no shadowing names, and ContentCoprime has no `open`.
- Quantifier order matches TASK.json.
  - `e` is unrestricted, so e = 0 lands in the second disjunct with the norm-one layer.
  - No premise is placed on `i` or `j` beyond their types. In particular, `i` has no primitivity premise, and `j` has neither a primitivity nor a prime-power premise.
- The `1 ≤ p ^ e` argument of `shellMap` is a Prop. An `example` confirms the endpoint applies with an arbitrary proof `hn`.
- `unitResidual` is `V171.coefficientShellEquiv 1 ⟨z.2.val.val, _⟩`. That is a genuine `ShellIndex 1` element whose membership comes from `latticeN = p^0 = 1`, not from a cast. The smul in the conclusion is the literal coordinatewise ℤ-action on `VecZ`: `(a • v) k = a * v k` holds by `rfl`.
- The hypotheses are not vacuous. They are satisfiable at p = 5, e = 0, m = 1, i = j. At p = 5, e = 2, m = 1, the vector `i = 5 • u` matches `j = u` in whole-sphere profile and satisfies the norm-one alternative. So that alternative is genuinely attained by the hypotheses. (I did not check whether knownPlane fails there.)
- Proof route, checked line by line in ContentCoprime.lean.
  - Lines 107–124: surjectivity of `contentShellEquiv` is followed by a case split on k = e − 2r.
  - Case k ≥ 1: V210 is applied to the residual with `c = z.2.val.val`, `hc_eq = rfl` and `hc = z.2.property`. Then `assemble_physical` and `knownPlane_smul` transfer the result back to the original index.
  - Case k = 0: the proof concludes `Even e`, `e/2 = r`, and `assemble_unitResidual`.
  - Odd e rules out k = 0 by `omega` (lines 136–141).

## Suppliers

- V210 `actual_profile_primitive_coprime_obstruction` is listed in claim 179 (`actual_coprime_proportional_exclusion`, lean_verified).
- Claim 180 (`actual_prime_power_content_shell_equiv`, lean_verified) lists every V211 theorem that V212 uses. The definitions `ContentIndex`, `assemble` and `residualShell` live in the same accepted sources.
- All 7 V210/V211 sources are byte-identical to `lattice-graph/research/novel-V210-coprime-scalars-2026-11-01/` and `novel-V211-prime-power-content-shells-2026-11-01/`.
- No open supplier is retained as a premise.
- A supplementary token scan found no sorry, admit, native_decide, custom axiom, unsafe, set_option or raised limit.

## Evidence packaging

- `review/` holds byte-for-byte copies of `.build/v212-review-01/BUILD_RESULT.json` and all 26 target logs, including Audit.log. Their SHA-256 values are recorded in VALIDATION.json under `evidence_copies` and `source_build`.
- The build directory has no COMMANDS.json, so `review/COMMANDS.json` is my own record of the commands I ran.
- VALIDATION.json follows the V211 review schema.
  - Its `declarations` and `complete_constant_axioms` come from my fresh build.
  - They equal the author's `evidence/BUILD_RESULT.json` as exact lists, including order. I checked this rather than copying them.
  - The reviewer Audit.log is byte-identical to the author's.

Details: `review/VALIDATION.json`.
