# V229 CarryEigenvector: independent review (v229-review-01)

**Verdict: PASS at the stated exact, finite, structural scope.**

The unit moves no RH node. It supplies no signed G/H bound, growing-height
statement or RH implication. It does not prove that the generated group is all
of G2(2). It does not prove the degree-12 harmonic link, the theta lift
Psi -> F, the scattering block normalisation or A_Psi.

The reviewer did not author this unit. The author is rh:formalizer
`aa877a464a03e3667`. The reviewer wrote only `review/` and
`.build/v229-review-*`. Machine-readable details are in `REVIEW.json`,
`SEMANTICS.json` and `VALIDATION.json`.

## Hashes

- FREEZE.json is `5b7396eb...`. The author BUILD_RESULT is `b378d0dc...`.
- The reviewer re-hashed 142 artifacts before and after the build, and all
  match:
  - the 67 FREEZE files;
  - the 30 object/source pairs;
  - the final author build and its host log;
  - the 13 INPUTS pins.
- The recovery check passed (103 manifests).

## Fresh build and audit

- **Build:** `.build/v229-review-01`, PASS with exit 0.
  - It ran in the offline image `sha256:615d1fbc...` with network none, pull
    never, the repo mounted read-only and `--memory 16g`.
  - Lean is 4.28.0 with default limits. 251 upstream modules were verified.
- **Fresh targets:** 31.
  - These are the 10 closure modules, PageQuadratic, ProductBlindness, the 18
    owned modules and Audit.
  - Every object and log is byte-identical to `.build/v229-author-02`.
- **Peak RSS:** 14296084 kB, from the ProductBlindness recompile. The owned
  modules peaked at 9624696 kB (Chunk06).
- **Axiom audit:** it covers all 1048 constants of the 18 owned defining
  modules.
  - Each depends only on a subset of {propext, Classical.choice, Quot.sound}.
  - The result is identical to the author's audit.
  - `#print axioms` on 32 endpoints (`Inspect.log`) agrees.
- **Forbidden tokens:** none. There is no sorry, admit, native_decide, custom
  axiom, set_option or ofReduceBool.
- **decide usage:** the proofs use 116 `decide +kernel` and 5 `decide`. These
  are kernel evaluations, not native code.

## Semantics (see SEMANTICS.json)

**Objects.** Every statement uses the original objects:

- `latticeN`;
- `latticeProduct` (from `Generations.octC`);
- `physicalVec` (k/12);
- the V228 `unitList`: 240 entries, nodup, equal to `{latticeN = 1}`.

The mirrors `mulV` and `nV` are proved equal to the originals.

**IsIm5.** It is exactly `latticeN c = 5 ∧ physicalVec (latticeVec c) 0 = 0`.

**(1) The partition.** These are proved:

- `O1512` and `O6048` have lengths 1512 and 6048, and both are Nodup.
- They are disjoint.
- `isIm5_iff_mem` holds for every c. Completeness goes through
  `mem_enum`, a Fincke-Pohst enumeration whose completeness is proved from
  `latticeN_expand`, not computed.

**(3) The pointwise theorem.** `carry_eigenvector` holds for every c with
`latticeN c = 5`, which is all of S5, including points with nonzero real
coordinate where Psi = 0:

`Σ_{u ∈ unitList} Psi (latticeProduct u c) = 40 Psi c`

It is pointwise, not an aggregate. The proof:

1. Kernel-checked words carry each point to one of 14 representatives.
2. Invariance of the relation under the automorphisms is proved
   mathematically: they permute the units and preserve Hsplit.
3. The relation is checked at the representatives.

**Variants.** These are also proved:

- the K1 and conj variants;
- `carry_defect`, which gives -8000 from 40·40 - 240·40;
- `mem_O1512_iff` / `mem_O6048_iff`, via the product-intrinsic Hsplit.

**(5) The automorphisms.** `genZ_aut` gives eight explicit integer maps. Each is
additive and Z-linear. Each preserves the original `latticeProduct`,
`latticeN`, the real coordinate and 1. Each has a two-sided inverse.

Both lists are closed under these maps, and each is one orbit of the generated
group.

**Deviation.** The split into 18 modules is sound:

- The reviewer reran the generator, and all 18 modules are byte-identical.
- The chunks hold only hex literals and closed, hypothesis-free
  `decide +kernel` theorems.

**Exact external cross-check.** `xcheck_external.py` and
`group_order_external.py` are supplementary and not proof evidence. They find:

- 0 failures of the relation and of the defect over all 30240 points;
- that the lists equal two V227 G2(2) orbits;
- that the 4 generators generate all 12096 V226 `g2_mats`.

**Suppliers.** No open supplier is retained.

## Corrections

None.

## Non-blocking notes

- `evidence/generator/select.py` shadows the stdlib module `select`. The
  reviewer renamed it to run the generator.
- The docstring "14 orbit representatives" (Core:964) is stronger than what is
  proved. Distinct orbits are shown only for reps 6 and 7, and no theorem
  depends on distinctness.
- G2(2) completeness of the generated group is exact_external only. It is not
  proved in Lean.
- The reviewer used `review/check_review.py` with a 16g cap. The differences are
  recorded in VALIDATION.
- TASK.json still shows stage `author_running`.

## Processes

No reviewer containers or jobs remain. The docker run used `--rm`.
