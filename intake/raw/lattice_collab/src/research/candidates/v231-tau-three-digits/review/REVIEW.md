# V231 TauThreeDigits: independent review (v231-review-01)

**Verdict: PASS at the stated structural, length-3 scope.**

The unit moves no RH node. It supplies no signed G/H bound, growing-height
statement or RH implication. It says nothing at length 4 or more, where V230
shows tau >= 0 is false (tau >= -1 is sharp).

The reviewer did not author this unit; the author is rh:formalizer
`claude:aa505443dcba1627c`. The reviewer wrote only `review/` and
`.build/v231-review-*`. Machine-readable details are in `REVIEW.json`,
`SEMANTICS.json` and `VALIDATION.json`.

## Hashes

- FREEZE.json is `66bf281f...` and TauThreeDigits.lean is `564e2e3a...`. Both
  match.
- All 51 FREEZE hashes and all 13 INPUTS pins were re-hashed before and after
  the build, and all match.
- The recovery check passed (102 manifests).

## Fresh build and audit

- **Build:** `.build/v231-review-01`, PASS with exit 0.
  - It ran in the offline image `sha256:615d1fbc...` with network none, pull
    never, the repo mounted read-only and `--memory 16g`.
  - Lean is 4.28.0 with default limits. The upstream is
    `.build/source-rebuild-final-2026-10-31`, with 251 modules verified.
- **Fresh targets:** 14.
  - The 10 closure modules, TauThreeDigits and Audit are byte-identical to the
    author build `.build/v231-author-03`, objects and logs both.
  - The suppliers PageQuadratic and ProductBlindness were recompiled fresh.
    Both objects are byte-identical to the committed V224/V228 FREEZE objects.
- **Peak RSS:** 14302372 kB, from ProductBlindness. TauThreeDigits peaked at
  8854496 kB.
- **Axiom audit:** it covers all 112 constants of the defining module
  TauThreeDigits (107 public, 5 generated, 0 private).
  - Each depends only on a subset of {propext, Classical.choice, Quot.sound}.
  - The result is identical to the author's audit.
  - `#print axioms` on the 20 endpoints (`Inspect.log`) agrees.
- **Forbidden tokens:** none. There is no sorry, admit, native_decide, decide
  or set_option.

## Semantics (see SEMANTICS.json)

**Objects.** Every statement uses the original objects:

- the ClockAlgebra `star`, with `normSq` weighted 1,2,3,6,1,2,3,6;
- the V228 `polar = normSq(u+v) - normSq u - normSq v`;
- `e0 = ![1,0,...]`. `e0_eq_v224` (:74) proves it equals V224's
  `Pi.single 0 1`, and it is the two-sided identity.

**Main theorem.** `A x = !![x, e0; e0, 0]`. `tau_three_digits` (:655) is
unconditional over every CommRing:
`-Phi (A a (A b A c)) = normSq b * normSq (assoc a b c)`.

**Bracketing.** The main theorem uses the right-nested product, and tau = -Phi.
The other bracketing gives `+` (:661, :666). `Sanity.lean` evaluates Phi
directly from the definitions at (e1, e2, e4) over Z. It gets -72 for the
right-nested product and +72 for the left-nested one, which fixes the sign
convention independently of the proof.

**Over the reals.** -Phi >= 0, with equality iff `b = 0 ∨ assoc a b c = 0`
(:710, :714). The same holds for the other bracketing.

**Original octavians.** On `physicalVec (latticeVec ·)`, -Phi is the integer
`latticeN d * latticeN (assocC c d e)`, where `assocC` is built from the
original `latticeProduct`. The power of 12 is 12^0. This integer is >= 0, and
it is zero iff `d = 0 ∨ assocC c d e = 0` (:768-789).

**Controls.** `assoc = 0`, two equal digits, or a scalar digit each force both
carries to vanish (:672, :687).

**Suppliers.** No open supplier is retained.

## Author deviation (suppliers not recompiled)

The deviation is sound. The reviewer independently verified the hash chain
against git HEAD 87b59ea:

- the committed FREEZE object hashes;
- the committed PASS reviews, which record the review BUILD_RESULT hashes;
- the target records, with exit 0;
- the on-disk objects;
- the closure objects the suppliers were built against, which are
  byte-identical to V231's.

The review build also recompiled both suppliers, byte-identically, so the
reviewed evidence is self-contained.

## Corrections

None.

## Non-blocking notes

- The TASK example "any two digits commute and associate" is not formalized.
  The required minimum is proved.
- The frozen check.py has the author output guard and a 10 GB gate. The
  reviewer used `review/check_review.py`, with the differences recorded in
  VALIDATION.
- TASK.json still shows stage `author_running`.
- `identity_spotcheck.py` is not proof evidence.
- Two of the reviewer's own Sanity attempts failed on tactic errors. They are
  superseded by `.build/v231-review-04-sanity`, which exited 0.

## Processes

No reviewer containers or jobs remain; every docker run used `--rm`. The
running `ecstatic_goldstine` container (V229, 10g) is not the reviewer's.
