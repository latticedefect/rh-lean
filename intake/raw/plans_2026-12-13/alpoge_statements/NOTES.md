# alpoge_statements — Levent Alpöge's 41 released statements, built on our pin

Tom, 13 Dec 2026, relayed by the top session: add Alpöge's released Lean statements to rh-lean and compare them with
OpenAI's. What the release is, and how it meets rh-lean, is in `COMPARE.md`.

## Provenance

- `https://alpo.ge/statements_only.tar.gz`, downloaded by Tom on 13 Dec: 69,913 bytes,
  sha256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`. The hash was checked. The archive and its
  extraction stay in a session scratchpad; nothing was downloaded here.
- `upstream/` holds the 41 `.lean` files byte-identical to the extraction (7,424 lines, `diff -r` clean) and
  `upstream/SHA256SUMS`.
- 40 files `import Mathlib`. `ArtinHolomorphy.lean` uses `module` / `public import`.
- Each file has `def Statement : Prop := …` and exactly one `sorry`, in `theorem statement : Statement := sorry`.
- The scan found no `axiom`, `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `#eval`, `run_cmd`,
  `initialize`, `syntax` / `elab` / `macro`, `opaque` or `partial def`.
- Reading: `ExtendedRiemannHypothesis`, `ArtinHolomorphy` and `DedekindConjecture` were read end to end here. The other 38
  were read end to end by two agents, whose per-file summaries are the claims in `COMPARE.md`.
- The release has no shtuka file or definition. `AbsoluteShtuka.lean` is not in it. The only "absolute" names are
  `absoluteLogHeight` and Mathlib's `AbsoluteValue`.

## In the tree (2026-12-13)

The 41 statement files moved raw (`git mv`, CLAUDE.md "The loop") from `src/Alpoge/` to
`Vendor/Whole/Dec13/AlpogeStatements/<File>.lean`, modules `Vendor.Whole.Dec13.AlpogeStatements.<File>`; every name is
unchanged (`Alpoge.<File>.…`). Each was built as its own lake target (`tree_build.log`), and `scripts/mk_roots.sh` puts them
in `Vendor.lean`. One change before the move: the `-- PORT:` comment on the omitted upstream theorem no longer contains the
word `sorry` (`scripts/forbidden-scan.sh` greps `Vendor/` for it, comments included); `prepare.py` writes the same text.
`Axioms.lean` here imports the 41 tree modules and prints each `Statement`'s axioms (`Axioms.out`, run with
`lake env lean`). `Compare.lean` moved into the tree beside them (`Vendor/Whole/Dec13/AlpogeStatements/Compare.lean`) once `ERHDoors` was
there; `Axioms.lean` prints its six theorems too. `CompareKerr.lean` followed once `KerrOfRH` was in the
tree (`Vendor.Whole.Nov20.KerrOfRH.KerrOfRH`). `Axioms_scratch.out` is the earlier scratch run of both. `src/Alpoge/` no longer exists; `prepare.py` and `build.py` describe how the tree files were derived.

## What was built

`prepare.py` writes `src/Alpoge/<File>.lean` from `upstream/`. `build.py` compiles them, 4 at a time, into
`.lake/alpoge_scratch/` (outputs `out/<File>.out`, `build_status.txt`).

**41/41 build on Lean v4.33.1 / Mathlib `0df444a` with no repair of the mathematics.** The only output is one upstream
linter warning, `dupNamespace` in `PolynomialValues`. Each copy differs from upstream only by these `-- PORT:` lines, 129
in all:
- `namespace Alpoge` after the imports, or after `@[expose] public section` in `ArtinHolomorphy`, and `end Alpoge` at the
  end (41 × 2). Every name is `Alpoge.<File>.…`, so all 41 import together without clashes (`Axioms.out` imports all 41).
- `theorem statement : Statement := sorry` is left out (41 × 1). These are claims used as hypotheses, so no `sorry`
  enters rh-lean.
- `end` before `end Alpoge` in the 6 files that leave an anonymous `noncomputable section` open to the end of the file:
  `AbcInequalityRelative`, `EffectiveMordellSharp`, `FourTermEquation`, `PolynomialValues`, `ZilberPinkConjecture`,
  `ZilberPinkHeights`.
- No `def Statement` changed; `prepare.py`'s `EDITS` list is empty.

**Left out: none.**

## Comparison theorems (`Compare.lean`, `CompareKerr.lean`; `axioms.sh` writes `Axioms.out`)

`Compare.lean` imports `ERHDoors`, compiled by `../../plans_2026-12-12/openai_erh/build.sh`. `CompareKerr.lean` imports
`KerrOfRH` from `../../plans_2026-11-20/kerr_of_rh/`. Every line below is
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
- `RH.AlpogeStatements.criticalLine_of_alpoge`: Alpöge's ERH implies OpenAI's `CriticalLine`.
- `RH.AlpogeStatements.riemannHypothesis_of_alpoge`: Alpöge's ERH implies Mathlib's `RiemannHypothesis`.
- `RH.AlpogeStatements.eq_of_eq_on_re_gt_one`: entire functions equal on `Re s > 1` are equal.
- `RH.AlpogeStatements.noZeroRightOfOne_of_alpoge`: Alpöge's ERH implies no zero on `Re s ≥ 1`.
- `RH.AlpogeStatements.alpoge_of_criticalLine`: `CriticalLine` and `NoZeroRightOfOne` give Alpöge's ERH.
- `RH.AlpogeStatements.alpoge_iff`: Alpöge's ERH ⇔ `CriticalLine ∧ NoZeroRightOfOne`.
- `RH.AlpogeStatements.kerrPicture_of_alpoge`: Alpöge's ERH gives the record's `KerrPicture`.
- abc over `ℚ`, against OpenAI's abc (`Vendor/Whole/Dec14/AbcRow/AbcWire.lean`, `../../plans_2026-12-14/abc_row/`):
  - `RH.AbcRow.abc_of_alpoge`: `AbcInequalityRationals.Statement` implies OpenAI's `abc.variants.lt_constant_mul`;
  - `RH.AbcRow.naturalInequalityAt_exists`: his `NaturalInequalityAt ε K` holds for every `ε > 0` with some `K`, from
    OpenAI's theorem.
  - Only his explicit constant `tower 3 (12n + 90)` is left open.

The 41 definitions `Alpoge.<File>.Statement` are each on `[propext, Classical.choice, Quot.sound]` (`Axioms.out`).

## Open

- Alpöge's ERH ⇒ our GRH root. This needs the factorisation of `ζ` of cyclotomic fields into Dirichlet `L`-functions,
  which is not in Mathlib.
- `NoZeroRightOfOne` from Mathlib alone: the nonvanishing of `ζ_K` on `Re s ≥ 1`.
- Every implication between two of Alpöge's own files. Each file carries its own copies of its structures, so these need
  isomorphisms between the copies (`COMPARE.md`).
