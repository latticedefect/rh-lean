# Public derivative of the historical U3 source review

Original local record: `lattice-graph/research/collab-lanes/round13-L1-codex-genome/REVIEW_V319_U3_CODEX_V1.md`.
Original SHA-256: `264714e2d8bc55ddf90835639f286c7ec141ade45409017097f0bccd3144191f`.
Only the identifier replacements listed in `../PUBLIC_PROVENANCE.json` and this
preamble were added. The mathematical source assessment is unchanged.

The historical pending-build language and unexecuted 18 GB / codex-review01
proposal below are superseded by `REVIEW_FRESH_CODEX_V1.md` and the accepted
single 22 GB V3 run recorded in `BUILD_RESULT.json` / `LIFECYCLE_PUBLIC_V1.json`.
No command below authorizes or requests a rerun. The original driver/grant
context is historical; Codex revision 9 now controls integration.

---

# V319 U3 Codex source-stage review

**Verdict: SOURCE PASS at U3's stated scope, with retained evidence validated. Fresh independent Codex rebuild PENDING. This is not final Lean release approval or promotion.**

Reviewer: `/root/v319_u3_source_review`, a non-author Codex worker. This worker authored no U3 proof or audit source and executed no Lean build, import probe, Docker command, or heavy computation. Same-host `U3-review/REVIEW.md` was navigation only; this review independently inspected the proof source, pinned Mathlib supplier source, audit generator/parser, raw saved logs and their declaration correspondence. The coordinator's current recovery PASS (115 manifests / 9,379 unchanged files, receipt `3f001b39`) is reused, not rerun.

Write authority for this SOURCE report only: existing L1 grant `[REDACTED-GRANT-ID]`, driver revision 7, Codex session `01a18975-991e-7943-af13-3845a7477801`. A successful exact-path `rh_collab.py check-write` immediately precedes creation. Claude remains driver; this is neither takeover nor compute admission.

## Reviewed source and intended objects

Paths below beginning `U3/` are relative to `.rh-worktrees/lattice-collab/research/candidates/v319-e8-shell-count/`.

| Input | SHA-256 |
|---|---|
| `U3/V319Theta.lean` | `be2752cae852de532772a05c12d55fe5e70978cec98674215e7c561056270b12` |
| `U3/FREEZE.json` | `8cabb64fc753106ebba350f58d3ca2c73da1dd23139f6ff6628764d16ffcbae7` |
| `U3/V319ThetaAudit.lean` | `72c22b12cb282de2844b772e058cda44c5c9608d98a3169ac894b733e2316a8c` |
| `U3/check.py` | `a96f6c576f740bb9ca8d5ebf7d993d90d3c8bedcda8c722e352bca37b53c851d` |
| `SCOPE.md` (frozen scope pin) | `71cb9452eaac17b55322a643fa3bf144524a7018ef7331f902b4ae946e39e4d9` |
| `U3-review/REVIEW.md` (navigation only) | `06a0f2892845dd90e8d823649f9b13cdc3b8469fdfa9e44b4ecc84f1f27a9d2d` |

The sole import is `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable`. In namespace `DesertOctavian.V319`, the literal total functions are:

- `theta3 τ := jacobiTheta₂ 0 τ` (:50).
- `theta4 τ := jacobiTheta₂ (1 / 2) τ` (:53).
- `theta2 τ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ` (:56).

Pinned Mathlib's `TwoVariable.lean:45,252` defines `jacobiTheta₂_term n z τ = exp(2πinz + πin²τ)` and its sum over every integer n. Its `hasSum_jacobiTheta₂_term` (:262), periodicity in z (:390), evenness in z (:405), and functional equation (:471) supply exactly the arguments used here. `OneVariable.lean:31` supplies `jacobiTheta_eq_jacobiTheta₂`. The inspected local Mathlib checkout is `lattice-graph/research/novel-V288-endpoint-mass-2026-11-07/native-setup/20261107-native-v3/workspace/.lake/packages/mathlib`; its actual HEAD is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, and a targeted `git diff --quiet HEAD` for both theta supplier files returned 0.

The `hasSum_theta3`, `hasSum_theta4`, `hasSum_theta2` declarations (:67,74,87) prove the intended convergent integer-indexed series for `0 < τ.im`. The θ₂ prefactor completes `n²+n+1/4 = (n+1/2)²`; θ₄'s sign is integer `zpow`, including negative indices. The three `theta*_eq_tsum` declarations (:100,105,110) retain the same hypothesis.

`theta3_S_pow_eight`, `theta2_S_pow_eight`, `theta4_S_pow_eight` (:228,233,238) give precisely the requested factor τ⁴ and θ₂/θ₄ swap for `0 < τ.im`. Their exact-S suppliers (:176,184,192) require only `τ ≠ 0` and retain principal complex power `(-I*τ)^(1/2)`. `cpow_half_pow_eight` and `sqrt_factor_pow_eight` remove the branch correctly. `theta3_add_one`, `theta4_add_one`, `theta2_add_one`, and `theta2_add_one_pow_eight` (:137,141,146,159) quantify over every complex τ. The six `ModularGroup.S/T` restatements (:252–275) use actual ℍ action and explicit coordinate identities (:245,249). No extra parameter, instance, desired estimate, or unproved mathematical hypothesis is hidden.

Minor prose inconsistency only: :22–24 says only the T laws use off-ℍ values, whereas the exact S laws also quantify there when τ ≠ 0. The theorem types and :30–34 state the domains correctly. This does not affect the requested upper-half-plane claims; frozen source was not edited.

## Retained build and audit evidence

All 14 members of `FREEZE.json.files` hash-match. The retained release is **release02**, not dev01/release01:

- `U3/evidence/BUILD_RESULT.json`: `cf5b8bbed19e6a1caec6447768f7a165a4bb3c88f06d0252d61128e2f1c25a02`.
- Actual `.build/v319-u3/release02/objects/V319Theta.olean`: `6feb0df1014f1e410bc7b51073effa49aa6d58b57b9aa4c690d991efc6c5739d`, matching both saved result and freeze. Compile exit 0; empty log; zero warnings/errors.
- Raw complete audit `U3/evidence/PublicationAudit.log`: `73fd1c53f0fcecc54a3b66b8aead0e7cede5068ccec762f2811159737b4e733c`.
- Raw named audit `U3/evidence/V319ThetaAudit.log`: `9f6dfb2b93a41bfe966bea94076b770b5b111e13f601265c53c05a403c2409f4`.

Independent parsing of these saved logs reproduces every JSON record and finds **38/38 unique source declarations** (3 definitions, 35 theorems), **43/43 unique total module constants**, no missing/extra named source declaration, and exact complete-audit declaration/name correspondence. The five generated additions are `theta2.eq_1`, `theta3.eq_1`, `theta4.eq_1`, `theta2._proof_1`, and `theta4._proof_1`. Every transitive axiom is in `{propext, Classical.choice, Quot.sound}`. The generated audit actually calls `Lean.collectAxioms` for every constant owned by `V319Theta`. Source inspection finds no admissions, custom axioms, native shortcuts or raised limits. Both underlying release02 audit logs hash-match their copied evidence.

The retained build records Lean 4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, executable hash `e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b`; Mathlib `8f9d9cff...`; image `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`; no network. Current support files match the build's pins: `tools/build_proofs.py` `6e82d708a7b4ee7e7116fc8dc4a694778e8455e95fee3cb0c3ae26f4e1323b84`, `tools/axiom_records.py` `4d1ff02e9a18eb1b21fe8443577a24aaabac57140e5f08dde715ac8b8657a5b4`, and `lake-manifest.json` `e3ce02d32872a6142e5db68c9ef1766b4ffa59758068a95186bdfed926749942` (all within the worktree).

The compliant release02 used `--external-cleanup-required`, token `[REDACTED-AUTHOR-RUN-ID]`, container `[REDACTED-AUTHOR-CONTAINER-NAME]`. Saved cleanup records exit 0 and an empty exact-name container listing; the saved recover log names that exact token. `freeze_notes.json` and FREEZE retain the dev01/release01 missing-flag deviation. The source review neither erases that deviation nor uses those runs as release evidence.

## Fresh reproduction proposal — NOT admitted or executed

The unchanged `check.py` correctly checks Lean/dependency revisions, creates a fresh object directory, compiles the actual proof, then runs generated complete-constant and named audits. Reusing this inspected controller would reproduce its commands; it would not by itself supply an independently authored statement-fidelity harness. This review supplies independent source semantics; any fresh result still needs inspection before final approval.

**Concrete execution hazard:** `check.py`'s `proc.wait(timeout=10)` loops are heartbeat polling, with no overall deadline. The same-host `.build/v319-u3-review/review_build.py` has the same issue. `rh_collab/PROTOCOL.md` explicitly says its 15-second termination grace is not an overall runtime limit. Moreover, a Docker container can survive its host controller. Therefore the command below requires separately admitted, explicit 1800-second supervision and token-specific container shutdown/absence verification before launch. A host timeout alone is not adequate Docker cleanup. No new controller or infrastructure was created here.

Proposed unchanged inner command, enclosed by the mandatory shared wrapper, from `/Volumes/data/Projects/motu`:

```sh
python3 tools/rh_collab/rh_collab.py run \
  --host codex --session 01a18975-991e-7943-af13-3845a7477801 \
  --task v319-u3-codex-review \
  --workspace /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab \
  --memory-gb 18 --threads 4 --external-cleanup-required \
  --input .rh-worktrees/lattice-collab/research/candidates/v319-e8-shell-count/U3/V319Theta.lean \
  -- python3 /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/research/candidates/v319-e8-shell-count/U3/check.py \
  --output .build/v319-u3/codex-review01 --docker \
  --container-memory-gb 16 --cpus 4
```

Before execution root must separately authorize compute and output ownership; verify all pins above and output freshness; establish free shared slot and resource headroom; admit the actual deadline/cleanup supervision; and retain wrapper, build, audit and container evidence. Proposed budget: 18 GB shared reservation, 4 threads, container 16 GiB/4 CPUs, pinned offline image, default Lean limits, 1800 seconds maximum, no automatic retry. Root must independently check external and host-family absence and resource headroom, then perform exact-token `recover --confirmed-no-orphans`. The L1 source-report grant authorizes none of those build writes or launches.

## Scope and handoff

U3 owns these three theta definitions; downstream U2/U4 should import them and retain the series hypotheses. U3 does not prove the E8 theta-series identification, modular-form holomorphy/cusp boundedness, equality with E₄, the octavian shell count `240·σ₃(n)`, any V305 arithmetic supplier, or RH. No proof-map node is moved. The exact next action is root's separate bounded fresh-rebuild admission after an explicit deadline/cleanup plan, followed by evidence inspection and a versioned final review. The present status remains SOURCE PASS / fresh Codex rebuild PENDING.
