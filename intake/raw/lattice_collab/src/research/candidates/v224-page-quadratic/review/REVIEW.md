# V224 page quadratic: independent review (v224-review-01)

Verdict: PASS at the stated structural scope. The unit moves no RH node and
supplies no signed G/H bound or RH implication. The signed G/H bound and node I
remain open. The reviewer did not author this unit and wrote only `review/` and
`.build/v224-review-01*`. Machine-readable details are in `REVIEW.json`.

## Hashes

FREEZE.json `a9de17e7...` and PageQuadratic.lean `f8db5466...` match. Every
FREEZE file, every object/source pair, the host log and all 9 INPUTS pins were
re-hashed, and all match.

## Fresh build and audit

- Build: `.build/v224-review-01`. BUILD_RESULT `45ed0879...` reports PASS with
  exit 0. It ran in the offline image `sha256:615d1fbc...` with network none,
  pull never and the repo mounted read-only. Lean is 4.28.0, default limits
  apply, and the upstream is `.build/source-rebuild-final-2026-10-31` with 251
  modules verified.
- Build script: `review/check_review.py`, bind-mounted at the candidate
  check.py path. It differs from the frozen script only at check.py:59-60, the
  output-prefix guard.
- Reproducibility: all 10 objects and logs are byte-identical to the author's
  build.
- Axiom audit: it covers all 31 constants of the defining module PageQuadratic.
  Every one depends only on a subset of {propext, Classical.choice, Quot.sound}.
- Independent check: `#print axioms` on the 17 public endpoints, in
  `.build/v224-review-01-inspect/Inspect.log`, agrees.
- Forbidden tokens: none.

## Semantics

- **Objects.** The endpoints use the unchanged original objects `star`,
  `normSq`, `octB`, `latticeVec`, `physicalVec` (k/12) and `latticeN`. Their
  elaborated bodies were printed and checked.
- **Quantifiers and premises.** The statements quantify over every CommRing
  and every `c : VecZ`, and no theorem carries a hypothesis.
- **(3d).** The equality case is an exact iff with `imPart u = 0`, with
  `∃ a : ℤ, latticeVec c = a • e0` (the TASK wording) and with
  `∃ m : ℤ, c = m • unitCoeff`.
- **Binding edits.** `e0` and `imPart` are public defs, and "discriminant"
  appears only in comments.

## Deviation (accepted)

The coordinator's alternative form `c = c 0 • Pi.single 0 1` is false in both
directions, and the module refutes it in Lean.

- `c = e0` gives `T = 1` and `n = 1`, so `T² = 1 ≠ 4n` and equality fails.
- `c = unitCoeff` gives `latticeVec = 12 e0`, `T = 2` and `n = 1`, so equality
  holds, yet `c ≠ 2 e0`.

The replacement `∃ m, c = m • unitCoeff` is correct. `octB` is upper triangular
with nonzero diagonal, which forces `c = (-c 6) • unitCoeff`.

## Non-blocking notes

- check.py:59-60 blocks reviewer output paths. This is a tooling issue only.
- `e0` and `imPart` carry an unneeded `[CommRing R]` argument. This is cosmetic.
- The status line in the pinned TASK.json is stale.
