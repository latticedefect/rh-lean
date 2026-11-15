# V306 Stage A independent review (task v306-sc1-abel-review)

Reviewer: fresh `rh:reviewer` (Claude, session a3ae392c-6f20-483a-90bf-fe50c31b6c1b), non-author.
Date: 2026-11-09. Driver at review time: claude a3ae392c (revision 7). Writes: this directory and
`.build/v306-sc1-abel-review` only. No frozen input, supplier or coordinator file was edited.

## Verdict

**PASS at the stated scope**: `lean_conditional` on `SC1 sigma` and on the explicit kernel
positivity hypotheses; no RH node moves; V305's `riemannHypothesis_of_oneSidedProjectedTwoWidthBound`
(:492) is used as a pinned, previously released supplier and is not re-reviewed here.

## Reviewed hashes (all reconciled with the task packet and FREEZE.json 0992963c)

| file | sha256 |
| --- | --- |
| SC1Endpoint.lean | 32e35f2568488f5d36b8cc59a48553a67ea01834182f95b786d2ad574205ad53 |
| V306Audit.lean | a675d8dc4d97499d16096f60807b0a54b76d6888ee173261f3de651f94324ff1 |
| check.py | e1f76f649d0c0e5ca82c0ef81b83693a411c4ec3dfec43a30ad7602f0cbf0949 |
| INPUTS.json | fef8646a8c80b5d82546b2ce6a7b34ac2a990cf210a41d0c51beb5c5a0085e47 |
| FREEZE.json | 0992963c2c2ac6b519c9bfdd7c86263776b0aa47a6bbb737195f911e6d91c68e |
| evidence/BUILD_RESULT.json | 9cc3c90de1131c98d213ddc410e8a7a7c9a9200710db3b020a7ff9975bcd2989 |
| evidence/AXIOM_AUDIT.json | 6ce8d1b8cdd0c902f42dc7e9fdc78d20e9748c303117f8756613c65392b66cc8 |
| ProjectedReader.lean | 47283a7b1f0cd53764a5753dc994a73214593c2f3cdf8624c11cb1a25a36a27d |
| ProjectedKernel.lean | 40c077949a577900a6ab841a294221503ecb3295787aa241c1b532c9e14a07e5 |
| WindowLPFindings.lean | 679ea1b519ea3da437b6f475283d216f16fd04e38b7ea7204fa0b537a2185c22 |
| OneSidedProjectedMellin.lean | b7c20db340b1c28cd18f5401dac211ed666d0ae61cd18ff2a7c2888e03f2f91f |
| OneSidedProjectedRH.lean | 706a6f1e8b0f2f1348bfb8e096125c3d1542b417fedb496f6cca1c7e933d59de |

## Definition-first check (SC1Endpoint.lean against the pinned suppliers)

- `V282.blk x w = Finset.Ico ⌈x⌉₊ ⌈w*x⌉₊` (WindowLPFindings:36), `V282.f = Λ - 1` on every `n`
  (:33, all prime powers retained), `V298.ktilde` (ProjectedReader:25), `V298.Dtilde x w g =
  ∑_{blk} ktilde·g` (:27), `ktilde_sum_zero` needs `0 < x` (:97), `ktilde_log_moment` needs
  `256 ≤ x`, `w ∈ {2,4}` (:107), `M0_nonneg` (ProjectedKernel:20), `ktilde_abs_le : 256 ≤ x →
  w ∈ {2,4} → n ∈ blk → |ktilde x w n| ≤ M0/√x` (:135), `V305.OneSidedProjectedTwoWidthBound`
  (OneSidedProjectedMellin:18-21), `V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound`
  (OneSidedProjectedRH:492, hypotheses `sigma = 1 ∨ sigma = -1` and the premise; target mathlib
  `RiemannHypothesis`, RiemannZeta.lean:160 of the pinned Mathlib 8f9d9cff).
- `m`, `N`, `Psi`, `fitted`, `dK`, `Flip`, `SC1` (:39-78) are verbatim the adopted R10-1
  signatures (CODEX_RESULT_R10-1.md), with the R10-2 content agreed by root: one `sigma` fixed
  outside `ε`; `C, X0` depend on `ε` only and are shared by all real `x ≥ X0` and both widths;
  `k, c1, c2` may depend on `ε, x, w`; one shared fit per block; head `Ico m k` with `sigma·Psi`,
  tail `Ico k N` with `(-sigma)·Psi`, terminal `N` with `sigma·Psi`; exponent `(1/2 : ℝ) + ε`;
  `Flip` = first nonpositive forward difference, two-point tie `dK k = 0` allowed, `m < k < N`.
- `blk_eq_Icc` (:87): `blk = Icc m N` for `0 < w*x` (`N + 1 = ⌈w*x⌉₊`, `N_add_one`:82). Correct,
  including `N = 0` blocks.

## Theorem-by-theorem semantics

1. `abel_Icc` (:104) / `Dtilde_partial_summation` (:129). Generic `g`, real `x > 0`,
   `w ∈ {2,4}`. Induction on the upper end; the `b < a` branch is the singleton case; the
   `m > N` branch of :136 gives `0 = ∑_∅ + K(N)·0` since `Psi g x N = ∑_{Icc m N} = 0`. The
   identity is the exact finite Abel form `D(g) = ∑_{m ≤ n < N} Ψ(n) ΔK(n) + K(N) Ψ(N)`.
2. `Dtilde_fitted_eq` (:145). `D(f - c1 - c2 log) = D(f)` from the two zero moments; the
   `256 ≤ x` hypothesis is exactly what `ktilde_log_moment` requires (variance positivity).
3. `sum_dK_Ico` (:163) telescopes `∑_{Ico a b} dK = K a - K b`. `dK_nonpos_of_flip` (:173)
   covers `n = k` (tie) and `k < n < N`. `Flip_unique` (:182) by trichotomy: a smaller flip index
   would lie in the strict-positive run of the larger one. Correct.
4. `sigma_Dtilde_le_of_flip` (:196). Head: `dK > 0` on `Ico m k` and `sigma·Ψ ≤ B` give
   `sigma·Ψ·dK ≤ B·dK`; summed, `B(K m - K k)`. Tail: `-dK ≥ 0` on `Ico k N` and
   `(-sigma)·Ψ ≤ B` give `sigma·Ψ·dK ≤ B(-dK)`; summed, `B(K N - K k)`. Terminal: `K N ≥ 0`
   (only `hKN.le` is used) and `sigma·Ψ(N) ≤ B` give `B·K N`. Masses: three `ktilde_abs_le`
   instances at `m, k, N` (memberships from `m < k < N` and `mem_blk_of_le_le`) bound
   `(K m - K k) + (K N - K k) + K N ≤ 5·M0/√x`, with `M0/√x` exactly as supplied. The
   nonnegativity of the weights comes termwise from `Flip`, not from any assumed mass sign;
   `0 < K(m)` is never used, as the file states (:20, :275).
5. `rpow_half_add_mul` (:264): `C x^(1/2+ε) · 5 M0/√x = 5 M0 C x^ε` by `Real.rpow_add`
   (needs `0 < x`) and `Real.sqrt_eq_rpow`. Exact; no hidden constant.
6. `oneSidedProjectedTwoWidthBound_of_SC1_of_terminal_pos` (:276). Witness `(5·M0·C, X0)` with
   the same `X0 ≥ 256` from `SC1`; `0 ≤ 5 M0 C` from `M0_nonneg`, `hC`; for `x ≥ X0 ≥ 256`
   the SC1 block data and `hKN x` feed item 4 after rewriting `D f` to `D (fitted c1 c2)` by
   item 2. The conclusion is literally `V305.OneSidedProjectedTwoWidthBound sigma`.
7. `_of_flip` (:296) discards the `0 < K(m)` component; `riemannHypothesis_of_SC1_of_flip`
   (:306) composes V305:492 with `h.1 : sigma = 1 ∨ sigma = -1`.

## Hidden premises, scopes, vacuity

- No hypothesis of :276/:296/:306 asserts `SC1`, RH, any estimate on `f`, or any `Flip` fact
  separately: `hKN`/`hK` are kernel-only statements (`ktilde` at `N x w`, resp. `m x` and
  `N x w`) over all real `x ≥ 256`, `w ∈ {2,4}`. `Flip` is existential inside `SC1` (:73).
- Confirmed R10-9/R10-12 scope notes: :276 needs terminal positivity only; :296/:306 assume
  both endpoints for every real `x ≥ 256` (stronger in threshold than "x ≥ X0", but `X0` is
  internal to `SC1`, so the all-`256` form is the natural outer hypothesis and is what Stage B
  intends to prove); the brief's prose "plus the Flip facts" is realised inside `SC1`, not as a
  separate hypothesis. These are documentation facts, not corrections.
- Vacuity: the `Flip` conjunct is not structurally contradictory (strict decrease, one
  nonpositive step, strict increase on a block of ≥ 256 indices is consistent with the two
  zero moments, which force a sign change of `K`). Its satisfiability for every admitted block
  is exactly the open Stage B claim `ktilde_diff_single_sign`; if that claim failed for some
  block, `SC1 sigma` would be unsatisfiable and the endpoints vacuous. No numerics were used
  for this judgement (project rule); it is recorded as a dependency, not as a defect.
- Minor, non-blocking: `sigma_Dtilde_le_of_flip` uses only `0 ≤ K(N)`; the strict hypothesis
  is harmless and matches the Stage B form. The terminal bound in `SC1` carries sign `sigma`
  (not `-sigma`), which is the sign the Abel terminal term actually requires given `K(N) ≥ 0`.

## Build and axiom reproduction (fresh, not reused)

Rerun from the frozen sources via `tools/rh_collab/rh_collab.py run --host claude --session
a3ae392c-6f20-483a-90bf-fe50c31b6c1b --task v306-sc1-abel-review --workspace
.rh-worktrees/lattice-collab/.build/v306-sc1-abel-review --memory-gb 8 --threads 2 -- python3 -B
<frozen check.py> --output <workspace>` (status checked first: slot free; released afterwards,
no live processes). Backend: native pinned Lean 4.28.0 (binary 2974847f…), Mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365, LEAN_PATH over the 42 hash-verified V305 release
objects; default limits; no lake, no network.

- Result: `PASS`, exit 0 for both targets, peak RSS 5.66 GB.
- Object hashes identical to the author's and to FREEZE.json: `SC1Endpoint.olean`
  6e19c878e19ccad921d8700df16c13e32ffae7a12339ee5b9612eff6eb96cf6e, `V306Audit.olean`
  fc7cf52ed51ed66efe1843bc83786dc724be10b2359e811267aa9cc9470a6fd4.
- `SC1Endpoint.log` empty (e3b0c442…, no warnings); `V306Audit.log` identical to the frozen one
  (8d2fe0b0…).
- Axiom audit: 35 constants (every constant of module `SC1Endpoint`, including auxiliary
  `_proof_`/`eq_1` constants), one record each, union exactly
  {`Classical.choice`, `Quot.sound`, `propext`}; records identical to evidence/AXIOM_AUDIT.json.
  Direct dependencies only in Init/Mathlib and the five pinned supplier modules.
- Review evidence: `.build/v306-sc1-abel-review/BUILD_RESULT.json`
  b29f2da1b507fb60709d3498453932ab56e5aabbde91847cc1d99fddccc366a1,
  `.build/v306-sc1-abel-review/AXIOM_AUDIT.json`
  f2fb5ae069774310e9b7b3f7ce49b43a07cb0939313bf47a498297a12fc0b2a2 (differ from the author's
  only in timestamps/paths).

## Unresolved hypotheses (open suppliers kept by the premises)

1. `SC1 sigma` — open arithmetic estimate; the content of the unit.
2. `∀ x ≥ 256, ∀ w ∈ {2,4}, 0 < ktilde x w (N x w)` — Stage B; hypothesis of :276.
3. `∀ x ≥ 256, ∀ w ∈ {2,4}, 0 < ktilde x w (m x) ∧ 0 < ktilde x w (N x w)` — Stage B form;
   hypothesis of :296/:306 (first component unused).
4. Existence of a `Flip` index for every admitted block — inside `SC1`; discharged by Stage B's
   `∃! k, Flip x w k` if proved.
5. Inherited: V305 `riemannHypothesis_of_oneSidedProjectedTwoWidthBound` at its released status.

## Recommendation

Root may integrate Stage A as `lean_conditional` with exactly the hypotheses above; it closes
no RH node and does not change the status of `OneSidedProjectedTwoWidthBound sigma` (open).
