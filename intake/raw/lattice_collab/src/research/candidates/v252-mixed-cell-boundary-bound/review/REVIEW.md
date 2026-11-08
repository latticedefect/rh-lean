# V252 (P-MC2) independent review: MixedCellBoundary

Reviewer: claude rh:reviewer, an independent non-author. I did not author V252.
Date: 2026-11-04. Driver check passed before each write (claude, session a3ae392c…, revision 3).

## Verdict

**PASS at the stated scope.** The scope is an explicit O(Y^(-σ)) estimate on the
V251 finite objects. There is no RH node and the claim says nothing about zeros. It
gives no signed G/H bound and no RH implication. The constant is linear in ‖s‖ and
is not |t|-uniform.

Corrections: none. Open suppliers: none. Every premise is a hypothesis of the stated
endpoint (0 < s.re, s ≠ 1, 1 ≤ M, Y ≥ 1 or 2M ≤ Y). The two imported suppliers are
both proved: the V251 core, lean_verified at 6afb07f, and
`Generations.norm_zeta_sub_lattice_le`, lean_proved, whose upstream aggregate audit
is verified.

## Reviewed hashes

- FREEZE.json `600b972e…84eb8`. All 12 listed files match by sha256 and bytes.
- PACKET.json (main repo) `1835e69d…6097`. P-MC2_DERIVATION.md `bc2e4f16…335c`.
- MixedCellBoundary.lean `285625dc…2832`. Audit.lean `78dc4d7a…ab56`. check.py `f4b482e9…bd73`.
  INPUTS.json `fdd00efd…6950`.
- V251 MixedCellIdentities.lean `5b50dd55…ec`. It is identical to the copy at
  `git show 6afb07f:` and has no diff against HEAD. It is pinned by V251
  RELEASE.json `c91e1a9e…53d2`.
- formal/legacy/Generations/Generations.lean `b12c1b40…6de3`. This matches the
  inventory and the upstream target, as check.py verifies. Upstream object
  `a03c17ec…3c42`. Upstream BUILD_RESULT `dde192c6…d786`.

## Semantic check against the packet text

- `CM` (:34), `env` (:41) and `mixedCell_boundary_bound` (:386) are verbatim the
  packet strings after whitespace normalisation. `pp_tail` (:120) and `wheel_bound`
  (:332) are the packet expressions with the exact hypotheses: pp_tail takes
  0 < s.re, 1 ≤ M and 1 ≤ Y; wheel_bound adds s ≠ 1 and uses 2·M ≤ Y in place of
  1 ≤ Y.
- Casts:
  - `Y ^ (-s.re)`, `(p:ℝ) ^ (-s.re)` and `(2:ℝ) ^ s.re` are real rpow.
  - `(p:ℂ) ^ s` and `(p:ℂ) ^ (-s)` are complex cpow.
  - `2 ^ card` is a natural-number power in ℝ.
  - The density is `(M:ℂ)/(Nat.totient M:ℂ)`, or its real cast in env.
  - There is no ℕ division or truncation beyond the intended `⌊Y⌋₊` and `⌊Y/d⌋₊`.
    The latter matches V251's `⌊Y / (d:ℝ)⌋₊` in `U_eq_moebius`.
- `riemannZeta` is Mathlib's. Neither Generations nor V251 defines a local one.
- Objects: the endpoints bound `V251.PP`, `V251.B`, `V251.R` and
  `Σ_{Icc 1 ⌊Y⌋₊}(Λ k − 1)·V251.w s k`, which are the actual V251 definitions. The
  helper `wheelErr` (:169) is a closed-form auxiliary term. It is not a hypothesis
  and it appears in no endpoint statement.
- `B_sub_eq` (:298) is a proved equality. It rewrites `V251.B − ζ(…)` exactly, using:
  - `V251.U_eq_moebius`;
  - `sum_moebius_cpow_eq_prod` for the ζ terms;
  - `totient_div_eq_sum_moebius_div` for exact cancellation of the Y^(1−s) main terms;
  - `wheel_term_eq` (:191);
  - `hS` (:327), a definitional identification of `Σ w` with `Generations.latticeSum`.

  I checked the algebra by hand. Nothing in it is redefined.
- The bound on each `wheelErr` (:230) combines three steps:
  - the mean value on [⌊Y/d⌋₊, Y/d] (:200);
  - the corpus lattice lemma at N = ⌊Y/d⌋₊ ≥ 1;
  - d·⌊Y/d⌋₊ ≥ Y/2.

  The divisors of M are reached through the powerset reindexing, with ∏T ∣ M ≤ M,
  so 2·∏T ≤ Y. The 2^ω(M) count and the d = 1 term give exactly the packet constant.
- The pp_tail geometric tail uses Nat.log and `Nat.lt_pow_succ_log_self` to get
  p^(A+1) ≥ ⌊Y⌋₊ + 1 > Y. This matches the paper route.

## Build and axiom audit (rerun, not reused)

I ran the frozen, unmodified check.py. Its prefix check forces a `v252-author-*`
output name.

    python3 research/candidates/v252-mixed-cell-boundary-bound/check.py --docker \
      --output .build/v252-author-review-indep-01 --upstream .build/source-rebuild-final-2026-10-31

- Environment:
  - pinned image `sha256:615d1fbc…a00bcea`, run with `--network none --memory 10g --pull never`;
  - default limits;
  - Lean 4.28.0 (7e01a1bf).
- Result: PASS, exit 0, all 3 targets exit 0. Peak RSS was 6.45 GB. The
  MixedCellIdentities and MixedCellBoundary logs are empty.
- Objects: all 3 object hashes equal the author's and the FREEZE records.
- BUILD_RESULT sha256 `fd4d3e9f…80e1c`. Byte copies are in this directory.
- Audit coverage: `Lean.collectAxioms` (transitive through Mathlib, Generations and
  V251) ran over all 111 constants defined in MixedCellBoundary (51) and
  MixedCellIdentities (60).
- Agreement: the declaration list and the per-constant axiom records equal the
  author build exactly.
- Axioms used: exactly {propext, Classical.choice, Quot.sound}.
- No `sorryAx` and no `ofReduceBool`/`ofNat_reduceBool` in the audit log. The source
  contains no sorry, admit, native_decide, axiom or set_option.
- Endpoint audits: CM, env, pp_tail, wheel_bound, mixedCell_boundary_bound,
  totient_div_eq_sum_moebius_div, wheelErr and B_sub_eq each depend on [propext,
  Classical.choice, Quot.sound].
- Generations: its complete-constant aggregate audit (shared_state_union, 2313
  declarations) has the allowed set only. check.py hash-verifies it.
- Imports are exactly Mathlib, MixedCellIdentities and Generations. LEAN_PATH holds
  only the fresh objects, the legacy-Generations object directory (one file, hash
  checked) and the pinned packages. There is no MixedCellBridge and no
  OriginalMellinRH.

`check_review.py` regenerates VALIDATION.json from these files and fails on any mismatch.
