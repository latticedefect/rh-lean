# V319 U1 same-host review (public copy)
Public copy of the same-host non-author review report `REVIEW.md` (kept local). The only change to the report is that run identifiers are redacted: one rh_collab reservation token (4 occurrences), and one abbreviated prefix of another run's reservation token (1 occurrence). Nothing else is altered. The reviewer is a fresh Claude reviewer under the same root session as the author; this is not the cross-host Codex review, which is recorded separately.

The report cites its evidence by path. The table gives the SHA256 of each cited file at the time of this copy, relative to this directory. The four files that carry a run identifier are kept local. Any other cited file that is absent from the repository is kept local too.

| file | SHA256 | carries a run identifier |
|---|---|---|
| `review_rebuild.py` | `cbe4f8ed3e168093a51883d588ef1b2c4d400bb2481465ed26b12e868cd531bd` | no |
| `evidence/REVIEW_BUILD_RESULT.json` | `79a858eb81bca177b956611352d243015409dc6807dd1dca23705528122f39e1` | no |
| `evidence/audit/ReviewStatements.lean` | `742b49e9daf64e4d980244341c824d2f314503f3d5a801716f350a21171ecc83` | no |
| `evidence/audit/ReviewEnum.lean` | `929f06d2b43b332047cf33f4d4b93ec1d7cdfb43d8a86a05352203374305e1ea` | no |
| `evidence/audit/ReviewAxioms.lean` | `d3bfc476650b9cf4db3f7058904912ce4ca7283c1ad3cb961bff1a8fe644b3d1` | no |
| `evidence/audit/ReviewMeta.lean` | `152e6bfec5c28bacc562dfcf8c02b28db9d9e9f8976bb517d7d64e242e2dc702` | no |
| `evidence/logs/V319Frame.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | no |
| `evidence/logs/ReviewStatements.log` | `6a2672c4c530a5eb23b203d7c7f35675aa934224752227eb80f9c3e2e3e6519b` | no |
| `evidence/logs/ReviewEnum.log` | `fc90531bbe41167e9b59ae2560721f75eda965a71c8dabbb052a23c45d13b439` | no |
| `evidence/logs/ReviewAxioms.log` | `aa2ed4f1f09b62df72ddd2f35ef055591cef8ee18b02d18ec8c8429cd7871844` | no |
| `evidence/logs/ReviewMeta.log` | `4f3dd8775e237a4568a53b6adaf9476998d72b7cb0c3bebb50b69d72eba487bf` | no |
| `evidence/DOCKER_RECORD.json` | `3adedb8e293aa522e329cfec08b5c46a28d32951c2edd229073fb0429ade4b9d` | yes |
| `evidence/wrapper.log` | `989a2ba0b2de5e527ec6c2c4ce6fc5ee0f0df500765fbaf17c4b4cc587b9904a` | yes |
| `evidence/CLEANUP_EVIDENCE.txt` | `0757ee0acc82a9a6fbcaab17a0e32ead257675ada7ef6695e96ddff94a5c33c4` | yes |
| `evidence/RECOVER_OUTPUT.json` | `9603924784a76e3a7062c8f702d2b8b3a42100c098fba8980df3ca5aa7412c37` | yes |

---

## Same-host non-author review: `REVIEW.md` (SHA256 `ad0a6df388244cd57e0e4d8cc03be75e5910fbac07e011a3c765b67231934f51`, kept local)

# V319 U1 independent review: frame bridge for the octavian shells

Reviewer: fresh `rh:reviewer` subagent (Claude), packet `v319-u1-review`, review date 2026-11-14.
I did not author U1. I started with no chat history and wrote nothing under `U1/`.

## Verdict

**PASS at the stated scope.** No correction is required.

The scope is the four declarations below, in namespace `DesertOctavian.V319` of `U1/V319Frame.lean`,
which imports only `ShellFrame`. They are stated over the actual `DesertOctavian.shell`,
`V171.FrameAdmissible`, `integerFrame` (through the reviewed `V171.shellFrameEquiv`) and `Generations.normZ`.
There is no replacement lattice and no premise.

```lean
def E8Frame (D : VecZ) : Prop := (∀ i, D i % 2 = D 0 % 2) ∧ (∑ i, D i) % 4 = 0
theorem frameAdmissible_iff_E8Frame (D : VecZ) : V171.FrameAdmissible D ↔ E8Frame D
theorem shell_card_eq_frame_ncard (n : ℕ) :
    (shell n).card = Set.ncard {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)}
theorem shell_card_zero : (shell 0).card = 1
```

What this PASS does **not** cover:
- `shell_card_eq_240_sigma3`, the SCOPE.md §1 target. Units U2 to U7 remain open.
- Any theta-series or modular-form statement.
- Any V305 supplier.
- RH.

U1 reduces the actual shell count to the explicit doubled-E₈ coordinate count. It does not evaluate that count.

## Reviewed hashes (all equal to the current bytes; no edit after the freeze)

| file | sha256 |
|---|---|
| `U1/V319Frame.lean` | `f752f25f1f8842bde9ced92e44ab52f919bbfbd4d79a54a221b9b1ac8383ed6c` |
| `U1/FREEZE.json` | `45dcfe31c23af44917e0e1f822005627655e5b50b4e429a9be51f6a29b5d1b95` |
| `U1/freeze_notes.json` | `42551d772b60b7c4c7d53b6cc1f4c2098cfddafafbcd1c90680d5a269fc3c912` |
| `U1/check.py` | `7a887a6181805397dc10b30cec2798412f081dcd85493a753372536b78a916fb` |
| `U1/V319Audit.lean` | `2b7f565008c1fd0914e0785dd6b73d402c12905e87a01f9d968b21c5f8f6604b` |
| `U1/CHECK_PINS.json` | `0a157f5fc1a73ca3112ac256de3c041c85ee297d16e45073eee1a7ca672eb225` |
| `U1/freeze.py` | `a6c84f26687f9ff5c236a64a8688cab896e8444c405765c1c20cf8733441ecab` |
| `SCOPE.md` | `71cb9452eaac17b55322a643fa3bf144524a7018ef7331f902b4ae946e39e4d9` |

Every `FREEZE.json` `sources` and `evidence_files` hash matches its file.
- All 32 `supplier_preservation` checks match the current bytes: 27 formal/modern suppliers, SCOPE.md,
  build-inventory, lake-manifest, build_proofs.py and axiom_records.py.
- The 8 SCOPE.md §1 supplier pins match too: OriginalOctavians24, OctavianTypes, OctavianLattice,
  LatticeIntegral, IntegerFrame, FrameImage, NaturalReturn and ShellFrame.
- `git status` shows no modification under `formal/`, `lake-manifest.json` or `tools/`.
- Every U1 file's mtime is at or before the freeze time (13:56:11Z).

## 1. Statement fidelity and intended objects

**Text match.** The four Lean signatures at V319Frame.lean:18, :20, :52-53 and :62 match SCOPE.md:146, :148,
:150-151 and :153 character for character. The namespace and the single import match SCOPE.md:140-143.

**Exact compiled types.** These are my own audit, `evidence/audit/ReviewMeta.lean`, which uses fully-qualified
supplier names and opens no namespace.
- I elaborated each SCOPE statement and compared it with the stored constant type.
  `frameAdmissible_iff_E8Frame`, `shell_card_eq_frame_ncard` and `shell_card_zero` are **alpha-equal**
  (and definitionally equal) to the SCOPE text.
- The value of `E8Frame` is definitionally equal to the SCOPE body, and its type is alpha-equal. The value is not
  alpha-equal. My interpretation is that Lean abstracted the nested proof argument (the `NeZero` instance proof
  used by the literal `0 : Fin 8`) into the auxiliary theorem `E8Frame._proof_1`, which is a theorem whose only
  axiom is `propext`. The `Iff.rfl` check in `ReviewStatements.lean` independently confirms that
  `E8Frame D ↔ (SCOPE predicate)` holds definitionally.

**Definitions resolved myself** (worktree `formal/modern/`, all at pinned hashes). The compiled forms were
confirmed with `#print` in `evidence/logs/ReviewStatements.log`.

| object | definition | location |
|---|---|---|
| `VecZ` | `abbrev Fin 8 → ℤ` | OctavianTypes.lean:5 |
| `Generations.normZ` | `u0²+2u1²+3u2²+6u3²+u4²+2u5²+3u6²+6u7²` | OriginalOctavians24.lean:75-76 |
| `latticeVec` | `latticeVec c i = Σ_j c j · octB j i` | OctavianLattice.lean:11 |
| `IsOctavian` | `IsOctavian k := ∃ c, latticeVec c = k` | OctavianLattice.lean:21 |
| `shell n` | `coordinateBox n` filtered by `IsOctavian k ∧ normZ k = 144·n` | OctavianLattice.lean:61-63 |
| `mem_shell` | the box drops out of the membership statement | OctavianLattice.lean:71-75 |
| `shell_nonempty` | every shell is nonempty | OctavianLattice.lean:124 |
| `latticeN` | the lattice norm polynomial | LatticeIntegral.lean:7 |
| `latticeVec_mem_shell_iff` | `latticeVec c ∈ shell n ↔ latticeN c = n`, i.e. normZ = 144·latticeN | ProfileCongruence.lean:12 |
| `integerFrame` | the frame map | IntegerFrame.lean:10 |
| `integerFrame_sum_sq` | `ΣD² = 8·latticeN` | IntegerFrame.lean:20 |
| `frameAxisCoeff` | the axis coefficients | IntegerFrame.lean:132 |
| `V171.frameNumerator` | the reconstruction numerator | FrameImage.lean:9 |
| `V171.FrameAdmissible` | `∀ t, 4 ∣ frameNumerator D t` | FrameImage.lean:13 |
| `ShellIndex n` | `{k // k ∈ shell n}` | NaturalReturn.lean:124 |
| `V171.FrameShell n` | `{D // FrameAdmissible D ∧ ΣD² = 8n}` | ShellFrame.lean:43 |
| `V171.coefficientShellEquiv` | coefficient vectors ≃ shell | ShellFrame.lean:30 |
| `V171.coefficientFrameEquiv` | coefficient vectors ≃ frame shell | ShellFrame.lean:46 |
| `V171.shellFrameEquiv` | `ShellIndex n ≃ FrameShell n` | ShellFrame.lean:57 |

So `shell n` is the whole actual set of octavians of norm n: there is no primitive or quotient restriction, and
n = 0 is included. `FrameAdmissible` is the actual reconstruction divisibility. U1 introduces no new lattice object.

**Mathematics checked by hand.** `E8Frame` is exactly 2·E₈ in standard coordinates: D = 2x with
x ∈ ℤ⁸ ∪ (ℤ+½)⁸ and Σx even. That gives all D_i of one parity, and ΣD = 2Σx ≡ 0 (mod 4). The converse is
immediate. Since ΣD² = 4Σx², the level ΣD² = 8n is the E₈ norm x·x/2 = n. This matches SCOPE.md §1/§U1.

**Proof route.** The route is the one recorded in freeze_notes. `frameAdmissible_iff_E8Frame` unfolds the eight
divisibilities and closes both directions with `omega`. `shell_card_eq_frame_ncard` is a `Nat.card` chain:
`Nat.card_eq_finsetCard`, then `Nat.card_congr (shellFrameEquiv n)`, then
`Equiv.subtypeEquivRight` with the iff, then `Nat.card_coe_set_eq`. `shell_card_zero` uses `mem_shell`,
`coordinate_sq_le_normZ` and `latticeVec 0 = 0`.

## 2. Hidden premises and forbidden constructs

None found.
- None of the three theorems has a hypothesis, `variable`, instance argument or structure field.
- The comment-stripped token scan of V319Frame.lean finds no `sorry`, `admit`, `native_decide`, `axiom`,
  `set_option`, `maxHeartbeats`/`maxRecDepth`, `unsafe`, `opaque`, `partial`, `implemented_by`, `extern`,
  `elab`/`macro`/`syntax`/`run_cmd`/`#eval`, `ofReduceBool` or `trustCompiler`. The raw-text scan,
  comments included, also has no hit.
- My `ReviewMeta` constant audit finds all 21 constants of module V319Frame safe: one `def` and 20 `theorem`s,
  with `unsafe=false`, `implemented_by=false` and `extern=false`. No logs contain `sorryAx`, `ofReduceBool`
  or `trustCompiler`.
- Supplementary: the same scan over all 27 supplier sources finds no `set_option`, `maxHeartbeats`,
  `native_decide`, `sorry`, `admit`, top-level `axiom`, `implemented_by` or `unsafe`.
- The build used the `lean` CLI with no `-D` options, so default limits applied.

## 3. Independent rebuild

I read the author's `check.py`. Its host guard admits only `.build/v319-u1/*`, so I wrote my own driver,
`U1-review/review_rebuild.py` (sha256 `cbe4f8ed3e168093a51883d588ef1b2c4d400bb2481465ed26b12e868cd531bd`).
It reuses the container pattern but none of the author's code or pins.
- It derives the ShellFrame import closure itself from the actual `import` lines. The closure has 27 modules,
  equal to the FREEZE pins, and every source hash was checked.
- It compiles every supplier fresh, then V319Frame from a hash-checked snapshot of the frozen bytes.
- It then compiles my own audit modules.

**Run.** `rh_collab.py run --host claude --session a3ae392c-… --task v319-u1-review --external-cleanup-required
--memory-gb 34 --threads 8`.
- Compute token: `[REDACTED-RUN-ID]`.
- Container: `v319-u1-review-[REDACTED-RUN-ID]`.
- Docker image: `motu-lean-audit:lean4.28.0-arm64` = `sha256:615d1fbc…bcea`, run with `--network none`
  and `--memory 32g --cpus 8`.
- The repo was mounted read-only. Only `.build/v319-u1-review/run-01` was writable.

**Toolchain.** Lean 4.28.0, commit 7e01a1bf5c70. All 9 lake-manifest packages are at their locked revisions
with clean trees, including Mathlib 8f9d9cff.

**Result.** Started 14:04:30Z, finished 14:06:29Z: PASS, container exit 0, wrapper rc 0.
- All 27 suppliers built with exit 0.
- `V319Frame` built with exit 0, 0 warnings, 0 errors and an empty log.
- My four audit modules each exited 0 with 0 errors.

**Reproducibility.** All 27 fresh supplier `.olean` hashes are **bit-identical** to the author's
`supplier_objects_fresh`. The fresh `V319Frame.olean` (`1e0609bf9d52…83c3f3`) is bit-identical to
`FREEZE.objects.V319Frame`.

## 4. Axiom audit (my own)

- `ReviewEnum.lean` enumerates every constant whose defining module is `V319Frame`: 21 constants, matching the
  author's inventory. It reports `Lean.collectAxioms` for each.
- `ReviewAxioms.lean`, generated from that list, runs a separate `#print axioms` for **each of the 21 constants**.
  None was skipped. Both reports agree constant by constant.
- The four endpoints `E8Frame`, `frameAdmissible_iff_E8Frame`, `shell_card_eq_frame_ncard` and
  `shell_card_zero` each give `[propext, Classical.choice, Quot.sound]`.
- `E8Frame._proof_1` gives `[propext]`. The sixteen `frameAdmissible_iff_E8Frame._proof_1_k` give `[propext, Quot.sound]`.
- **Transitive union = {propext, Classical.choice, Quot.sound}**, which is exactly the permitted set.
  The audit is transitive through `shellFrameEquiv` and every supplier.

## 5. Author's recorded deviation (no `--external-cleanup-required`)

It has no effect on reproducibility. Reservation mode changes slot bookkeeping, not the build inputs, toolchain
or outputs. The author's container was named by token, and its absence was recorded
(`evidence/DOCKER_COMMAND.json`: `containers_remaining_after_exit: []`). My separately admitted rebuild, which
did use the flag, reproduced the author's objects bit for bit. Process compliance is the lead's matter.

## 6. Non-blocking observations for integration

1. **Finiteness for U7.** `Set.ncard` is 0 on infinite sets. U1 states the count equality, not finiteness of the
   frame set, though finiteness follows at once: `shell_nonempty` makes the left side ≥ 1, or one can transport
   through `shellFrameEquiv`. U7's `HasSum.tsum_fiberwise` regrouping should derive it explicitly.
2. **Name.** U1 proves the SCOPE.md §1 `n = 0` statement as `DesertOctavian.V319.shell_card_zero`. SCOPE.md §1
   names the final target in namespace `DesertOctavian`. U7 should reuse the V319 name or avoid an ambiguous duplicate.
3. **Location.** The module is at `U1/V319Frame.lean`, not at SCOPE.md:134's path. The module name is unchanged,
   and the author recorded this deviation.
4. **Independence.** The author is an `rh:formalizer` subagent of the same root session (a3ae392c, host claude).
   This reviewer is a separate fresh subagent with no shared context. Whether same-host review satisfies the
   release policy is the lead's call.
5. **Probe outside the wrapper.** Before the run I started one container outside the wrapper:
   `docker run --rm --network none --entrypoint python3 <image> --version`. It ran for about 1 s with no build,
   to read the in-image Python version. It does not appear in later `docker ps -a` output.

## 7. Cleanup and reservation recovery

After exit:
- `docker ps -a --filter name=v319-u1-review-[REDACTED-RUN-ID]` was empty (header only), and so
  was the anchored filter.
- The recorded PIDs 85281, 85287 and 85290 had exited.
- Docker showed only the unrelated `nice_diffie` container (11.7 MiB).
- Host memory showed 81% free.

I then ran `rh_collab.py recover --token [REDACTED-RUN-ID] --confirmed-no-orphans`, which reported
`recovered`. The slot showed available with no claim or legacy lock. A later container, `rhc-[REDACTED-RUN-ID]`, belongs to
`v319-u3-review` (claimed 14:07:17Z, after my recovery). Full record: `evidence/CLEANUP_EVIDENCE.txt` and
`evidence/RECOVER_OUTPUT.json`.

## Open suppliers

None for the U1 statements. The open work is the rest of route R1: U2 to U7 towards `shell_card_eq_240_sigma3`.
Promotion to `lean_verified` is recorded only by canonical STATE, by root.

## Evidence (paths relative to `.rh-worktrees/lattice-collab/`)

- `research/candidates/v319-e8-shell-count/U1-review/review_rebuild.py`: the reviewer driver.
- `research/candidates/v319-e8-shell-count/U1-review/evidence/REVIEW_BUILD_RESULT.json`: commands, per-module
  exit codes, hashes, objects, axiom records and exact-type results.
- `research/candidates/v319-e8-shell-count/U1-review/evidence/DOCKER_RECORD.json`: the argv, container name,
  token and post-exit `docker ps` output.
- `research/candidates/v319-e8-shell-count/U1-review/evidence/logs/{V319Frame,ReviewStatements,ReviewEnum,ReviewAxioms,ReviewMeta}.log`.
- `research/candidates/v319-e8-shell-count/U1-review/evidence/audit/*.lean`: the audit sources as compiled.
- `research/candidates/v319-e8-shell-count/U1-review/evidence/wrapper.log`: the full live-progress log.
- `research/candidates/v319-e8-shell-count/U1-review/evidence/CLEANUP_EVIDENCE.txt` and `RECOVER_OUTPUT.json`.
- Build directory: `.build/v319-u1-review/run-01/`, holding the objects, logs, sources snapshot and audit.
