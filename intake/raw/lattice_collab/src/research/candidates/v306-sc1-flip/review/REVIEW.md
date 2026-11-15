# V306 Stage B independent review (task v306-sc1-flip-review)

Reviewer: fresh `rh:reviewer` (Claude, session a3ae392c-6f20-483a-90bf-fe50c31b6c1b), non-author
(did not write SC1Flip.lean, V306FlipAudit.lean, check.py or the plan R10-7). Date: 2026-11-09.
Driver at review time: claude a3ae392c (revision 7). Writes: this directory, the task packet
`plugin-runtime/tasks/v306-sc1-flip-review.json` and `.build/v306-sc1-flip-review` only. No frozen
input, supplier, coordinator file, `branch/` or pinned file was edited.

## Verdict

**PASS at the stated scope.**

- Unconditional over the actual definitions (every real `x ≥ 256`, `w ∈ {2, 4}`, V282 block
  `Ico ⌈x⌉₊ ⌈w·x⌉₊`, V298 kernel `ktilde`): `ktilde_eq_F_log`, `F_strictConvexOn`,
  `two_moment_sign_lemma`, `ktilde_endpoint_signs`, `ktilde_diff_single_sign`, `existsUnique_flip`,
  `ktilde_endpoints_pos`.
- `lean_conditional` on `SC1 sigma` ALONE: `oneSidedProjectedTwoWidthBound_of_SC1`,
  `riemannHypothesis_of_SC1 (h : SC1 sigma) : RiemannHypothesis` (mathlib endpoint, via the pinned
  V305 `riemannHypothesis_of_oneSidedProjectedTwoWidthBound` :492, not re-reviewed here).
- No RH node moves. `SC1 sigma` is an open arithmetic estimate; nothing in the unit asserts
  `SC1`, RH, or any estimate on `V282.f`.

## Reviewed hashes (reconciled with the task packet and FREEZE.json 482e6cff)

| file | sha256 |
| --- | --- |
| SC1Flip.lean | a7a66083b197c92a7792a51315e3e1a74d0ae8f2a794463611ad56e5a066339e |
| V306FlipAudit.lean | 9c2e8b1980ade4beacde2e8660bbcf4476c2b0605e3c2bd58d1a40283438306c |
| check.py | b134ef1a3a4e6f4ce245a53b75c9789e520628aa6c329540d2bedf424466edfc |
| INPUTS.json | e4748d9cdcf2ac4479b96f7353012125caba74def79a57b4a8bec813ea98ac74 |
| FREEZE.json | 482e6cffa83a32fc408910fd6918033ecd87a5d361e3742f04464cb968d0afdd |
| evidence/BUILD_RESULT.json | f30ba7ff4ee9c34540cb47346eda8468f4524daaf4bba5275b0885b403debf4c |
| evidence/AXIOM_AUDIT.json | 306873e7dc4522055142a161c18f9f8ef27d2f91115e82e715fb9e644d6cf30d |
| evidence/V306FlipAudit.log | 1ac3bb18d7b903f1f7766fa925e7eb584206d589617091539471c2d237426157 |
| evidence/SC1Flip.log (empty) | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| evidence/HOST.log | a1dd8a926b4019e1f7bf8bb2404e60b463f017e38bdf64882c6d7ea25ac1a621 |
| Stage A SC1Endpoint.lean | 32e35f2568488f5d36b8cc59a48553a67ea01834182f95b786d2ad574205ad53 |
| Stage A FREEZE.json | 0992963c2c2ac6b519c9bfdd7c86263776b0aa47a6bbb737195f911e6d91c68e |
| Stage A object SC1Endpoint.olean | 6e19c878e19ccad921d8700df16c13e32ffae7a12339ee5b9612eff6eb96cf6e |
| ProjectedReader.lean | 47283a7b1f0cd53764a5753dc994a73214593c2f3cdf8624c11cb1a25a36a27d |
| ProjectedKernel.lean | 40c077949a577900a6ab841a294221503ecb3295787aa241c1b532c9e14a07e5 |
| WindowLPFindings.lean | 679ea1b519ea3da437b6f475283d216f16fd04e38b7ea7204fa0b537a2185c22 |
| OneSidedProjectedMellin.lean | b7c20db340b1c28cd18f5401dac211ed666d0ae61cd18ff2a7c2888e03f2f91f |
| OneSidedProjectedRH.lean | 706a6f1e8b0f2f1348bfb8e096125c3d1542b417fedb496f6cca1c7e933d59de |

## Definition-first check (against the pinned suppliers)

- `V282.kW x w a = ((∑_{blk} n^(-1/2)) - √a·(∑_{blk} 1/n)) / a` (WindowLPFindings:44);
  `halfMass` (SC1Flip:46) and `recipMass` (:49) are literally those two sums over the same
  `V282.blk x w` (`#print` output in the audit log confirms the compiled terms).
- `V298.ktilde x w n = kW x w n - b x w * ell x w n`, `ell = log n - logMean` (ProjectedReader:18-25);
  `F x w z = h e^{-z} - H e^{-z/2} - b (z - logMean)` (:52). `ktilde_eq_F_log` (:61) holds for every
  `n > 0` with no block or `x` hypothesis: `e^{-log n} = 1/n`, `e^{-log n/2} = 1/√n = √n/n`, so
  `(h - √n H)/n = h e^{-z} - H e^{-z/2}`; the affine term matches `b·ell` termwise. The projection
  coefficient `b` (division by `variance`) appears identically on both sides, so no positivity of
  `variance` is needed for the identity. Exact for every `n ≥ 1`, in particular every block node.
- `m = ⌈x⌉₊`, `N = ⌈w x⌉₊ - 1`, `dK n = K n - K (n+1)`, `Flip`, `SC1` (SC1Endpoint:39-78) are
  imported unchanged; `blk = Icc m N` for `0 < w x` (`blk_eq_Icc` :87). `ktilde_sum_zero` needs
  `0 < x` (ProjectedReader:97), `ktilde_log_moment` needs `256 ≤ x`, `w ∈ {2,4}` (:107); both are
  applied with exactly those hypotheses (SC1Flip:438, :441).

## Theorem-by-theorem semantics

1. `m_add_two_le_N` (:75): `m < x + 1`, `m + 2 < x + 3 ≤ 2x ≤ w x` gives `m + 2 < ⌈w x⌉₊ = N + 1`.
   Correct for `x ≥ 3`; stated for `x ≥ 256`. Guardrail "N - m ≥ 2" met.
2. `mem_Icc_props`/`node_pos`/`node_lt`/`node_mem` (:86-107): block nodes satisfy `x ≤ n < w x ≤ 4x`,
   so `log n` is strictly increasing in `n` and lies in `Iio (log (4x))`. Strictness comes from the
   strict `mem_blk` upper bound, as the R10-8 guardrail requires.
3. `recipMass_pos` (:115): `m ∈ blk`, all summands `1/n > 0`. `sqrt_mul_recipMass_le` (:122):
   termwise `√x/n ≤ √n/n = n^(-1/2)` from `x ≤ n`; only `256 ≤ x` is used (`w` free), harmless.
4. `F_hasDerivAt`/`deriv_F`/`deriv2_F` (:134-172): `F' = -h e^{-z} + (H/2) e^{-z/2} - b`,
   `F'' = e^{-z/2}(h e^{-z/2} - H/4)`. Checked by hand; the `b` term drops out of `F''`.
5. `deriv2_F_pos` (:174): for `z < log(4x)`, `v = e^{z/2}` has `v² = e^z < 4x`, hence `v < 2√x`,
   hence `√x·u > 1/2` with `u = e^{-z/2}`; then `H/4 < H/2 ≤ H√x·u ≤ h·u` using `H > 0` and
   `√x H ≤ h`. Correct. `F_strictConvexOn` (:215) applies mathlib
   `strictConvexOn_of_deriv2_pos` (Convex/Deriv.lean:266) on `Iio` (convex, `interior_Iio`),
   continuity from `HasDerivAt`. Hypotheses match exactly.
6. `two_moment_sign_lemma` (:295), the ℕ-interval form (deviation from the Fin (r+3) plan,
   recorded in FREEZE.json). Hypotheses: `a + 2 ≤ c`, nodes strictly increasing on `Icc a c`
   only, nodes in `D`, `StrictConvexOn ℝ D G`, `∑ G(z i) = 0`, `∑ G(z i) z i = 0`. Checked:
   - `hbetween`: `G(z i) ≤ max (G(z p)) (G(z q))` for `p ≤ i ≤ q` via `ConvexOn.le_on_segment` and
     `segment_eq_Icc` (nodes monotone). `hmom`: moment about any centre vanishes (`h1 - t·h0`).
   - `hnot`: both endpoints `≤ 0` forces all samples `≤ 0` and `G(z(a+1)) < 0` strictly
     (`lt_on_openSegment`, needs `a + 1 < c`, i.e. `a + 2 ≤ c`), contradicting `h0`.
   - `hKa`: if `G(z a) ≤ 0` then `G(z c) > 0`; `q = max'` of the nonpositive index set, `q < c`;
     by convexity the nonpositive samples are exactly the prefix `[a, q]`; the moment about the
     midpoint of `z q, z (q+1)` is a sum of nonnegative terms with the `c` term positive
     (`moment_pos_of_prefix` :234), contradicting `hmom`.
   - `hKc`: symmetric with `min'` and `moment_neg_of_prefix` (:261); the direct `min'` argument
     replaces the planned `Fin.rev` transport and is correct.
   - Interior negative sample: otherwise all samples `≥ 0` with `G(z a) > 0`, so `∑ > 0 = h0`.
   The lemma is a complete finite statement; it uses no numerics and no assumption on
   `|dK|` or on monotonicity of differences.
7. `ktilde_endpoint_signs` (:422): instantiates item 6 with `a = m`, `c = N`, `z i = log i`,
   `G = F x w`, `D = Iio (log 4x)`; the two zero moments are transported from `blk` to
   `Icc m N` via `blk_eq_Icc` and `ktilde_eq_F_log_of_mem`. Conclusion: `0 < K m`, `0 < K N`,
   `∃ n ∈ Ioo m N, K n < 0`. Correct.
8. `slope` (:57) and `dK_eq_slope` (:472): `dK n = -(slope n)·(log(n+1) - log n)` with positive
   log spacing on `Icc m N`, so `sign dK = -sign slope` (:478-494). `slope_lt_succ` (:498) is
   mathlib `StrictConvexOn.slope_strict_mono_adjacent` (Convex/Slope.lean:51) at the three nodes
   `log n < log(n+1) < log(n+2)` after rewriting `ktilde` to `F ∘ log`; `slope_lt` (:511)
   extends it to `m ≤ n < n' < N` by induction. This is the only monotonicity used; it is a
   proved consequence of strict convexity, not an assumption.
9. `exists_slope_neg`/`exists_slope_pos` (:558/:569): telescoping (`ktilde_le_of_slopes_*`)
   from `K m > 0 > K n₀` and `K N > 0 > K n₀` yields a negative slope before `n₀` and a positive
   slope at or after `n₀`. `exists_flip` (:582): `slope m < 0` by `slope_lt`; `k = min'` of
   `{n ∈ Ico m N | 0 ≤ slope n}` (nonempty); `m < k < N`; `dK > 0` on `Ico m k` (slopes `< 0`
   by minimality), `dK k ≤ 0` (two-point tie allowed), `dK < 0` on `Ioo k N` (slopes
   `> slope k ≥ 0`). This is exactly `Flip x w k` (SC1Endpoint:56-60).
10. `ktilde_diff_single_sign` (:630), `existsUnique_flip` (:636, uniqueness from Stage A
    `Flip_unique` :182), `ktilde_endpoints_pos` (:642) has literally the shape of Stage A's `hK`
    (`∀ x : ℝ, 256 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) → 0 < K m ∧ 0 < K N`).
11. `oneSidedProjectedTwoWidthBound_of_SC1` (:647) and `riemannHypothesis_of_SC1` (:653): the
    Stage A endpoints with `hK` discharged; each has exactly one hypothesis `h : SC1 sigma`
    besides the pinned imports (`#check` in the audit log: `∀ {sigma : ℝ}, SC1 sigma →
    RiemannHypothesis`). `h.1 : sigma = 1 ∨ sigma = -1` feeds V305:492 inside Stage A.

## Hidden premises, quantifiers, vacuity

- All statements are over real `x ≥ 256` (not rounded) and both widths; no height cut, taper or
  prime-power restriction appears (the arithmetic function `V282.f = Λ - 1` enters only inside
  `SC1`, unchanged). No `sorry`/`admit`/`native_decide`/`set_option`/custom axiom (token scan
  supplementary; transitive audit authoritative).
- `SC1` is not made vacuous by `Flip`: Stage B proves a `Flip` index exists (uniquely) for every
  admitted block, so the `∃ k, Flip x w k ∧ …` conjunct in `SC1` is satisfiable; the remaining
  content of `SC1` is the one-sided `x^(1/2+ε)` head/tail/terminal control with one shared fit,
  which is the open estimate. Stage B neither proves nor weakens it.
- Minor documentation facts, not corrections: `deriv2_F_pos` needs only `x > 0`, `H > 0` and
  `√x H ≤ h` (the `256` threshold is inherited from the block lemmas and `ktilde_log_moment`);
  `two_moment_sign_lemma` is strictly more general than the plan's `Fin (r+3)` version (nodes
  need only be increasing on `Icc a c`).

## Build and axiom reproduction (fresh, not reused)

Rerun from the frozen sources through `tools/rh_collab/rh_collab.py run --host claude --session
a3ae392c-6f20-483a-90bf-fe50c31b6c1b --task v306-sc1-flip-review --workspace
.rh-worktrees/lattice-collab/.build/v306-sc1-flip-review --memory-gb 8 --threads 2 -- python3 -B
<frozen check.py> --output <workspace>` (status checked first: slot free, no grants; released
afterwards; no live Lean/check processes). Backend: native pinned Lean 4.28.0 (binary 2974847f…),
Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, LEAN_PATH over the hash-verified Stage A object
(6e19c878…) and the 42 hash-verified V305 release objects; default limits; no lake, no network.

- Result: `PASS`, exit 0 for both targets, peak RSS 5.66 GB (wrapper peak 0.95 GB of job tree).
- Object hashes identical to the author's and to FREEZE.json `source_objects`:
  `SC1Flip.olean` a9fa030cc130c6d5d41eb6b088b5d5a6aee5ca0263d766dc347a5267a979e978,
  `V306FlipAudit.olean` 34a37d4d42b266c10c01a30a3060e2e3614a8949a7f3c751446b9e66c9764b84.
- `SC1Flip.log` empty (e3b0c442…); `V306FlipAudit.log` byte-identical to the frozen one (1ac3bb18…).
- Axiom audit: 103 constants (every constant of module `SC1Flip`, including `_proof_`/`eq_1`
  auxiliaries), one record each, union exactly {`Classical.choice`, `Quot.sound`, `propext`};
  records identical to evidence/AXIOM_AUDIT.json. Direct non-library dependencies only in the six
  pinned modules (WindowLPFindings, ProjectedReader, OneSidedProjectedMellin, SC1Endpoint; the
  V305 RH endpoint and ProjectedKernel enter transitively through SC1Endpoint).
- Review evidence: `.build/v306-sc1-flip-review/BUILD_RESULT.json`
  ec3efea4ea0a10e081e8d5f0735d69d5339f714a5e562d35521483beecd6fd1f,
  `.build/v306-sc1-flip-review/AXIOM_AUDIT.json`
  2dae33065e025ba831875498e8197478a511819ae4c314e5d394e4a4905c463e,
  `.build/v306-sc1-flip-review/HOST.log` (differ from the author's only in timestamps, paths,
  thread count and RSS).

## Unresolved hypotheses (open suppliers kept by the premises)

1. `SC1 sigma` — the sole hypothesis of `riemannHypothesis_of_SC1`; open arithmetic estimate
   (one fixed sign, for every `ε > 0` uniform `C, X0` with one shared affine-in-log fit per block
   and one-sided `x^(1/2+ε)` control of the fitted partial sums on head `Ico m k`, tail
   `Ico k N` and terminal `N`).
2. Inherited: V305 `riemannHypothesis_of_oneSidedProjectedTwoWidthBound` at its released status.

The Stage A hypotheses `hK`/`hKN` (kernel endpoint positivity) are discharged by this unit.

## Recommendation

Root may integrate Stage B: the Stage B facts as `lean_verified`-eligible scoped theorems over the
actual objects (pending canonical STATE promotion), and `riemannHypothesis_of_SC1` as
`lean_conditional` on `SC1 sigma` alone. This closes no RH node and does not change the status of
`V305.OneSidedProjectedTwoWidthBound sigma` (open).
