# V232 CarryBound: independent review (v232-review-01)

**Verdict: PASS at the stated structural scope.**

The unit moves no RH node. It supplies no signed G/H bound, growing-height
statement or RH implication. `1 + tau = N(Z)/N(alpha)` is a structural norm
identity, not the signed reader.

The reviewer did not author this unit (author: rh:formalizer `claude:v232-author`).
The reviewer wrote only `review/` and `.build/v232-review-01` (+ `.host.log`).
Machine-readable details: `REVIEW.json`, `SEMANTICS.json`, `VALIDATION.json`.

## Hashes

- FREEZE.json `4c62d71b...` and CarryBound.lean `65ca9ceb...` match the task.
- All 37 FREEZE artifacts and all 14 INPUTS pins were re-hashed before and after
  the build. All match. The recovery check passed (103 manifests).

## Fresh build and audit

- `.build/v232-review-01`: PASS, exit 0. Offline image `sha256:615d1fbc...`,
  network none, pull never, repo read-only, `--memory 16g`, Lean 4.28.0 with
  default limits, 251 upstream modules verified.
- 15 fresh targets: the 10 closure modules, CarryBound and Audit are byte-identical
  to `.build/v232-author-01` (objects and logs). The suppliers PageQuadratic,
  ProductBlindness and TauThreeDigits were **recompiled**. All three are
  byte-identical to the committed FREEZE objects (`1fef0e6a`, `271ef0f7`, `c5b22974`).
- Peak RSS: 14370500 kB (ProductBlindness). CarryBound peaked at 8297088 kB.
- Axioms: all 264 constants of CarryBound (192 public, 3 private, 69 generated)
  use only a subset of {propext, Classical.choice, Quot.sound}. Identical to the
  author audit. `#print axioms` on 26 endpoints (`Inspect.log`) agrees.
- There is no sorry, admit, native_decide or set_option. `decide +kernel` is used
  32 times, only on closed integer goals: matrix steps, associators, polarC,
  latticeN/conjugate certificates and the 240-element unitList quantifier.

## Semantics (SEMANTICS.json)

- **Definitions.** PR is right-nested with a_1 outermost. PL is left-nested.
  `tau = -Phi`, and `J w = reverse (map octConj w)`. Zvec, DeltaL and DeltaR are
  exactly sgcore.py:43-72 with `B = polar`, `N = B/2`. The w114 record
  (DeltaL 0, DeltaR 1) confirms this in Lean.
- **`PR [] = idM`.** idM is the mmul identity, so this convention is harmless.
  The `[]` cases are true statements, and no endpoint uses the empty word.
- **Bound (a).** The a1, a2 and Schur identities hold for every CommRing and
  every M or word. `tau_PR_ge_neg_one` is stated for every `w : List VecR`. Its
  only hypothesis is `PR w 0 0 ≠ 0`. The equality case and the integer form on
  original octavians are also proved.
- **Witness (b).** The digits, P_R, cusp_lam, digit norms and assoc all equal the
  s8 `tiefree` record (checked by kernel/rfl in Inspect); w64 equals `lexmin`.
  The chain is proved to be `[λ/114, W1/38, W2/13, W3/4, 0]` under
  `x_k = x_{k-1}^{-1} - a_k`. Each nonzero node is nonzero and satisfies
  `B(x,u) < 1` for all 240 units. The bound is attained at 109/114 and 3/4, so it
  is not vacuous.
- **Transport (c).** The `α ≠ 0` hypothesis is carried through PL_00 and octConj.

## Corrections

None to the mathematics or the build.

**Integration blocker (not mathematical).** gitleaks on the candidate directory
reports one generic-api-key false positive at `evidence/BUILD_RESULT.json:24`.
That file is the author's frozen byte copy of the build record, and its
`verified_input_pins` is a dict keyed by file name. `review/` itself is clean.
Root must resolve this before committing.

## Non-blocking notes

- "tie-free" at :37 and :612 is only the V230 record label. Keep "strict
  root-inequality witness" in the map. The Voronoi-cell lemma is unproved, as is
  the identification of the chain digits with the nearest-point Gauss map.
- tau_w64 proves only that tau = -1, because the w64 chain has ties.
- TASK.json still shows stage `author_running`.

## Processes

No reviewer containers or jobs remain, and the run used `--rm`. `frosty_booth`
(the V229 review) is not the reviewer's.
