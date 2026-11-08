# V251 mixed-cell identities (P-MC1): independent review

Reviewer: fresh rh:reviewer subagent (Claude), not the author of V251. Requested by root (driver session a3ae392c-6f20-483a-90bf-fe50c31b6c1b). Date: 2026-11-04.

## Verdict

**PASS at the stated scope.** The unit proves the structural finite identities T1-T6 and the T1 bridge onto the unchanged interface object `Generations.psum (Generations.twist (Generations.vonM - 1) s) Y`. It contains no estimate, has no RH node and leaves the map unchanged. It also does not touch the transfer, the signed one-height inequality or the RH implication. No corrections are required.

## Reviewed hashes

FREEZE.json is 6e42c3c4f124d7e1cc23aad5cffd22964da608c5a2f9fb145aba39d70036e06c. All 13 files listed in it match by SHA-256 and byte length.

| File | SHA-256 |
| --- | --- |
| MixedCellIdentities.lean | 5b50dd55d848e6907ce016b9fba7e58e2cb87d6a248ff99630e78b75a92808ec |
| MixedCellBridge.lean | 932f135dab7091aba22e0156ac30e87225d0d8fb618dc7686812c3c03c6b15d5 |
| Audit.lean | 7aae32329caf3d61d9718cd149a812cd1caec959cd3605fd54178b0224ea15b0 |
| check.py | dace8407bbe00254f3cea135b2a3214ad8860cee39adeab87897833965287572 |
| INPUTS.json | 17111c41af820a982ed80781181af9805e28a84867aab427fe81605339043b26 |
| TASK.json | 3274632836ba9c87fe68a5a16b8335da9e08d026e3dd02f743acc932c2a7a06d |
| PACKET.json (main repo) | 00423a9c35ff7d9ab173e6b4bd57b3ec3c5073388f0a97d010359ec6e394ac6c |
| formal/modern/OriginalMellinRH.lean | 30f919259959aca57784f1e0dbb4dc6b5af69c8cab4d4f6a2c41c1dee6bf34c4 |
| formal/legacy/Generations/components/Sieve.lean (cited only) | 0b09eafdced186d11831a778dbfec88bd94ba84e9b5f1df94cdeb4ce5c4b471f |
| author .build/v251-author-01/BUILD_RESULT.json | 6002eed7ca03d7b38e4e1908827f631447c5d2e242e466707570e3088e2f918f |

The worktree HEAD is 460579a, which is the packet's `parent_commit`. `git status` shows only the untracked candidate directory.

## Definitions (MixedCellIdentities.lean) against PACKET local_definitions

- `liouv` (line 35) is `(-1)^Ω n` in ℤ, using `cardFactors` (Ω with multiplicity), not ω.
  - `liouv 0 = 1` is never used in a way that matters. Every index set starts at 1. T4 requires `M*n+j ≠ 0`. T5's arguments are at least p ≥ 1.
- `ramSum` (lines 38-39) is the classical Ramanujan sum Σ_{d | gcd(q,n)} μ(q/d)·d.
  - The quotient q/d is natural-number division, but it is exact because d | gcd(q,n) | q. The trailing `d` is cast ℕ→ℤ.
- `w` (line 42), `U` (lines 45-46), `UL` (lines 49-50), `R` (lines 53-54), `PP` (lines 57-58) and `B` (lines 61-62) match the packet text token for token.
  - The index set is `Icc 1 ⌊Y⌋₊`.
  - Λ is cast ℝ→ℂ.
  - The density factor is `(M : ℂ) / (Nat.totient M : ℂ)`, which is complex division and not ℕ division.
  - There is no truncated subtraction: every subtraction is in ℂ.
- `liouvPair` (line 65) is exactly the packet's `a k := liouv k * liouv (k+1)`.
- None of the definitions trivializes a statement. They are the real arithmetic functions, and none is a constant or a `Classical.choose`.

## Endpoints against PACKET statements

- **T1** `mixedCell_split` (lines 71-73) matches the packet: s, M ≥ 1, Y, and LHS = R + PP + B. The proof splits by coprimality and then uses `ring`.
- **Bridge** (MixedCellBridge.lean:17-20, 23-27):
  - `psum` (OriginalMellinRH.lean:142) is Σ over `Icc 1 ⌊x⌋₊`.
  - `twist a s n = a n * n^(-s)` (line 227).
  - `vonM n = (Λ n : ℂ)` (line 70).
  - `vonM - 1` is the pointwise Pi subtraction. OriginalMellinRH defines no local instances.
  - `psum_twist_vonM_sub_one_eq` closes by `rfl`, so the interface object is definitionally the T1 left side. The bridge imports exactly {MixedCellIdentities, OriginalMellinRH}; check.py:158 enforces this. The supplier is pinned and hash-tied to the upstream inventory and objects (check.py:95-97, 159-164).
- **T2** `PP_eq_primePowers` (lines 84-86) matches the packet exactly.
  - `Real.log p` is cast to ℂ.
  - The power `p^a` is formed in ℕ and then cast.
  - The range is `Icc 1 (Nat.log p ⌊Y⌋₊)`.
  - The bijection `sum_bij_ne_zero` drops only the terms with Λ k = 0.
- **T3** `U_eq_moebius` (lines 206-208) matches.
  - The floor is `⌊Y / (d : ℝ)⌋₊`, a real division, as intended.
  - `floor_div_cast` (line 193, `Nat.floor_div_natCast`) proves it equals ⌊Y⌋₊ / d, so the two forms agree.
- **T4** `liouv_affine_gcd` (lines 293-295) matches the packet's hypothesis and its ℕ divisions. Both divisions are exact, since g divides j and M; the proof uses `Nat.mul_div_cancel'` at lines 302-303.
- **T5** `liouvPair_block_prod` (lines 319-320) matches.
  - Both hypotheses are needed. For example, with n = 0 the left side is λ(p) while the right side is 1.
- **T6** `ramanujan_liouv_sum` (lines 348-352) matches, with s, q ≥ 1, `Squarefree q` and X.
  - The RHS is (φ q)⁻¹ Σ_{d|q} d^{1-s} Σ_{m ≤ ⌊X/d⌋₊} λ(m) m^{-s}.
  - The key lemma (line 329) is μ(q)μ(q/d)λ(d) = 1 for squarefree q.
- **Hidden premises: none.** Every helper hypothesis concerns that helper's own arguments, and each is discharged inside the proof that uses it (lines 87, 209, 218, 353, 369-370).
- **Non-vacuity.** Every endpoint hypothesis is satisfiable (M = q = 1, n = p = 1). Every conclusion is a nontrivial equation in the actual objects.

## Author deviations

- **T1's unused `_hM : 1 ≤ M`: accepted.** The packet itself quantifies ∀ M ≥ 1. Keeping the hypothesis states the packet exactly and weakens nothing; the identity is purely algebraic.
- **T6 cast factor by factor: accepted.** Lean's `binop%` elaborator places the coercions of the packet's `(liouv n * μ q * ramSum q n : ℂ)` at the leaves, which gives exactly this term. In any case, ℤ→ℂ is a ring homomorphism, so the two forms are equal.
- **T5 uses the named `liouvPair`: accepted.** It is definitionally the packet's `a`.
- **The core uses `import Mathlib`: accepted.** It is Mathlib-only, as PACKET `core_module` requires, and check.py:154-156 enforces it.
- **T3 reproved instead of importing `twisted_legendre`: accepted.**
  - The packet allows a reproof when the import is not possible under the core-module rule.
  - The inventory records Sieve.lean as `role: component_source` with `build_context: legacy-Generations`. That means it is not one of the 251 modern upstream modules and is not importable on the build's LEAN_PATH.
  - The docstrings cite Sieve.lean:78 (lines 17, 201-205, 271), as the packet requires.
- **The reindexing lemma `sum_divisors_moebius_eq_sum_powerset` (lines 226-228): accepted.**
  - It is a genuine bijection: squarefree divisors of M correspond to subsets of `M.primeFactors`, with μ(∏T) = (-1)^|T|.
  - `U_eq_powerset` (lines 272-275) is the `twisted_legendre` shape. It uses the interval `Icc 1 ⌊Y/∏T⌋₊`, where the legacy lemma uses `Ioc (A/∏T) (B/∏T)`; with A = 0 the two agree.
  - This lemma is an addition that the packet does not require, and it is sound.

## Build and axioms (fresh rerun, not reused)

- Command: `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v251-mixed-cell-identities/check.py --output .build/v251-author-review-indep-01 --upstream .build/source-rebuild-final-2026-10-31 --docker`, run in the background.
- **Path note.** The task asked for `.build/v251-review-01`. However, the frozen check.py:60 requires an output name starting `v251-author-`. As in the v247 review, I used the frozen script unmodified, with the review-marked name `v251-author-review-indep-01`. This is the only file written outside review/.
- Environment:
  - image sha256:615d1fbc…bcea, with `--pull never --network none --memory 10g --platform linux/arm64`;
  - Lean 4.28.0, commit 7e01a1bf;
  - pinned dependency HEADs with clean trees;
  - default limits;
  - all 251 upstream modules hash-verified.
- Result: PASS, exit 0, wall time 20 s. Peak RSS per target: 6,341,776 kB (MixedCellIdentities), 6,275,224 kB (MixedCellBridge) and 6,298,264 kB (Audit). The RSS figures include mmapped .olean pages.
- **Bit-identical to the author's build.** The three .olean hashes match the author build and FREEZE: 443b62a3…, 837021033…, ba4cbe97…. The Audit.log hash matches the author's (f7301945…). The two module logs are empty.
- **Axiom audit.** Audit.lean enumerates every constant whose defining module is MixedCellIdentities or MixedCellBridge, 62 in total including `eq_1`, `_proof_` and `_simp_` names, and calls `collectAxioms` on each.
  - 44 constants use {propext, Classical.choice, Quot.sound}.
  - 18 use {propext, Quot.sound}.
  - There is no `sorryAx`, no `Lean.ofReduceBool` (from native_decide) and no custom axiom.
  - The declarations and the per-constant axiom records equal the author's exactly.
  - Coverage is enforced by check.py:200-206. All 17 FREEZE endpoints are in the inventory.
- **Supplementary token scan** (check.py:150-152): there is no `sorry`, `admit`, `native_decide`, `axiom`, `set_option`, `implemented_by` or `extern` in the owned sources.
- **Evidence.**
  - .build/v251-author-review-indep-01/BUILD_RESULT.json, sha256 c480265068f54225b9b2ec3fb544dd9b10f6e97a48c1c0f9007f4efefe69c4c0.
  - Byte copies in review/: BUILD_RESULT.json, Audit.log, MixedCellIdentities.log, MixedCellBridge.log and HOST.log.
  - review/check_review.py builds nothing. It re-checks FREEZE, the rebuild record, the byte copies and agreement with the author build, then writes review/VALIDATION.json.
- No containers or processes remain.

## Open suppliers

None for these identities. The certified boundary law and envelope (P-MC2) are outside this scope, as are the numerical findings 3-4, which remain numerical_discovery. The uniform transfer, the signed one-height inequality and the exact RH implication remain distinct open obligations; this unit does not touch them.
