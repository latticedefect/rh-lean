# V228 product blindness: independent review (v228-review-01)

Verdict: PASS at the stated structural scope. The unit moves no RH node and
supplies no signed G/H bound, growing-height statement or RH implication. The
signed G/H bound and node I remain open. The reviewer did not author this unit
(author: rh:formalizer `claude:ae7f2beab0b187864`) and wrote only `review/`,
`.build/v228-review-01*` and `.build/v228-review-02-inspect`. Machine-readable
details are in `REVIEW.json`, `SEMANTICS.json` and `VALIDATION.json`.

## Hashes

FREEZE.json `27149226...` and ProductBlindness.lean `a51f1325...` match. Every
FREEZE file (21), every object/source pair (12), the host log, the final author
build and all 11 INPUTS pins were re-hashed, and all match. The recovery check
passed (101 manifests, 8408 unchanged files).

## Fresh build and audit

- Build: `.build/v228-review-01`, PASS with exit 0. It ran in the offline image
  `sha256:615d1fbc...` with network none, pull never and the repo mounted
  read-only. Lean is 4.28.0, default limits apply, and the upstream is
  `.build/source-rebuild-final-2026-10-31` with 251 modules verified.
- Build script: `review/check_review.py`, bind-mounted at the candidate
  check.py path. It differs from the frozen script only at check.py:59-60, the
  output-prefix guard.
- Reproducibility: all 12 objects and logs are byte-identical to the author's
  build. ProductBlindness.log is empty.
- Axiom audit: it covers all 101 constants of the defining module
  ProductBlindness (69 public, 2 private, 30 generated). Every one depends only
  on a subset of {propext, Classical.choice, Quot.sound}.
- Independent check: `#print axioms` on the 21 public endpoints, in
  `.build/v228-review-02-inspect/Inspect.log`, agrees.
- Forbidden tokens: none. The 4 kernel computations use `decide +kernel`, and
  no `Lean.ofReduceBool` appears.

## Semantics

- **Objects.** With `pp.fullNames`, every endpoint elaborates to the original
  `DesertOctavian.star`, `normSq`, `octConj`, `Generations.octB`, `starZ`,
  `latticeVec`, `physicalVec` (k/12), `latticeN`, `conjCoefficients` and
  `shell`. Nothing is redefined or shadowed.
- **(1)** `carry_blindness` (:108) is stated over every CommRing, with no
  hypotheses. It matches the TASK verbatim.
- **(2)/(2c)** `mem_unitList_iff` (:474) is genuine completeness:
  - a ring identity gives `144 latticeN` as a triangular weighted sum of squares;
  - the coefficient bounds are derived from it;
  - a kernel filter over the 4457-point box finishes the proof.
  `shell_one_eq` (:723) and `shell_one_card = 240` (:740) follow.
- **(2a)** The scaling is correct: `starZ (latticeVec c)(latticeVec d) = 12 •
  latticeVec (latticeProduct c d)`. Left and right multiplication by a unit, and
  conjugation, are `List.Perm`s of the nodup `unitList`, which makes them
  bijections.
- **(2b)** The constant 35942400 = 240²·624 is proved in three forms:
  - on coefficients;
  - in physical form, as the exact sum of `polar (P r) (octConj (star (P s) (P t)))^8`
    with `P = physicalVec ∘ latticeVec`;
  - as a triple sum over `shell 1`.
  The normalization needs no rescaling. Each row sums to 624, and 3⁸ > 624, so
  every unit polar value lies in {-2..2}.

## Deviation (accepted)

The proof reduces each row to the identity row through the isometry
`polarC (r a)(r b) = latticeN r · polarC a b` and `unit_left_perm`, instead of
evaluating the 57600-term pair sum in the kernel. The statements are unchanged.

## Non-blocking notes

- check.py:59-60 blocks reviewer output paths. This is a tooling issue only.
- The inventory includes the auto-generated `DesertOctavian.IsOctavian.eq_1`
  (from simp in shell_one_eq). It is audited and is not a redefinition, but it
  sits outside the V228 namespace.
- The local helper duplicates (`star_add_left`, `star_star_octConj_right`) are
  cosmetic.
- The status line in the pinned TASK.json is stale.
- A first inspection attempt with extra kernel examples and an `#eval` ran for
  more than 20 minutes. It was killed and deleted. It was a diagnostic only,
  outside the proof chain.
