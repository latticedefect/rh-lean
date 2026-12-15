# alpoge_verified: Levent Alpöge's 41 statements, verified outside the tree

Tom, 14 Dec 2026: "Record them", after reading Sutherland's report (https://math.mit.edu/~drew/alpoge-anon-claude/).

Lean in the tree: `Vendor/Whole/Dec14/AlpogeVerified/AlpogeVerified.lean`, namespace `RH.AlpogeVerified`, 11 theorems,
standard axioms (`axioms.out`). It is one hypothesis, `Verified`, holding the six statements the tree uses, plus what
that hypothesis closes here. The proofs themselves are NOT in this tree.

## The source

- **Report:** Andrew Sutherland (MIT), "alpoge-anon-claude", a verification report run with Claude Code. Page last
  updated 2026-12-14 16:28 UTC; all checks finished. Logs, inputs and export hashes were RFC 3161 timestamped on
  13 Dec 2026.
- **What was checked:** 15 Lean projects, the Alpöge–Anonymous–Claude proofs, received on 12 Dec 2026: 100,327 modules,
  14,577,554 lines of Lean on top of Mathlib. Lean v4.34.1, Mathlib `d13f23b7`. They were checked against the 41
  statements Alpöge published on 7 Dec 2026 (`https://alpo.ge/statements_only.tar.gz`).
- **Same statements as the tree's port:** the report gives the statements tarball's sha256 as `8320c39d8c43ba74…`
  (truncated on the page). The tree's port (`Vendor/Whole/Dec13/AlpogeStatements`,
  `intake/raw/plans_2026-12-13/alpoge_statements/`) came from the tarball Tom downloaded on 13 Dec, sha256
  `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, which has the same prefix. The full hash was not
  compared, because the page shows only 16 hex digits.
- **Source tarballs** (`source/tarballs.sha256` on the report):

```
da4b01cfbdbbf320fd141933a33f5334154f95b62f0b72a9c8f19d246fbb6180  Arithmetic_part1of14.tar.gz
a21c642f909036f3fac05939bd00107906876ef12da9418b71fd67f7151eebbf  Arithmetic_part2of14.tar.gz
4ce776c7c7aa7874e4425d5743c053ffdbe333d9acdfe96e3aad317213ca82ac  Arithmetic_part3of14.tar.gz
2643141a539f1c9f9d21b97081d998a94dd85813c9edccdcc083c35690f131ef  Arithmetic_part4of14.tar.gz
4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a  Arithmetic_part5of14.tar.gz
a815d8d127bf509d214a280e3ea23ef8b2837ab097872fd6442f25d440bde2cb  Arithmetic_part6of14.tar.gz
cc06dc1c962f630d2ba1e245543e52f4e15fc0015298c1797317c3977b692ea5  Arithmetic_part7of14.tar.gz
0cd3c09281effb05278b92b1b5ba99eac6683aa2649873fc8d4794abb8aabc2a  Arithmetic_part8of14.tar.gz
2b7d50fa5566b997136edb1049bc09c027391863e7e8e3134dc9ff9fe72cd6db  Arithmetic_part9of14.tar.gz
2806b4b5ab3f7917e134ec6f0e3a9e38f3cd87bc96474a455afed7efe46a40bc  Arithmetic_part10of14.tar.gz
d2cef27a4339fd50c92153af5da89cd0a80a2a4b7ee61324eca3b7dd3fbc1d62  Arithmetic_part11of14.tar.gz
824760f2607481c851d00aa8c5c52718ac53d715400694bda23120e6219d9334  Arithmetic_part12of14.tar.gz
5ceffdf3e88272b03279575cdaa49d3f1ca27f0e8f9e2b16728a29fc29d44082  Arithmetic_part13of14.tar.gz
9b63fb31bda2ae4f7b75dc930bd2264aeda842e34a2d6317429a74ce0baec8d8  Arithmetic_part14of14.tar.gz
```

- **Checks run, per target** (exports by lean4export v4.34.0):
  - con-leche and con-ron in `--compare` mode;
  - Lean v4.36.0 `leanchecker --from-export`, default and paranoid;
  - nanoda;
  - newer builds of con-leche and con-ron where the bundled ones hit limits;
  - `lake comparator` with external kernels.
- **Checks run, per project:**
  - a sandboxed build with no network;
  - a pristine Mathlib compile, and a byte-identity check of the proof's Mathlib against it;
  - a source scan for `axiom`, `sorry` and `native_decide`;
  - `#print axioms` on every target;
  - whole-closure `leanchecker --fresh` and `lean4lean --fresh`.
- **Result:** every target depends only on `propext`, `Classical.choice` and `Quot.sound`, and all 41 pass every check
  that finished.
  - Only one replay did not finish: lean4lean on VojtaConjectureProved stopped at its own step budget without
    rejecting.
  - Some tools hit their own limits without rejecting: nanoda's stack on two targets, and the con-leche and con-ron
    fuel.
- **The report's caveat:** the checks show Lean accepts proofs of the published statements. Whether those statements
  say what is intended is a separate question the report does not settle.

## The 41 statements (module `Statements.<Target>`, machine-generated theorem name, project)

For the statements split into named parts, the targets together cover the parts listed.

| # | Statement | Target(s) | Project |
|---|---|---|---|
| 1 | AbcInequalityFields | AbcInequalityFieldsProved `w490576.w765667` | 13 |
| 2 | AbcInequalityRationals | AbcInequalityRationalsProved `w072955.w765667` | 11 |
| 3 | AbcInequalityRelative | ProvedA `w001493.w765667` (RelativeForm, 13); ProvedB `w079092.w765667` (AllDegrees, 02) | 13, 02 |
| 4 | ArtinHolomorphy | ArtinHolomorphyProved `w897157` | zeros |
| 5 | BogomolovMiyaokaYau | BogomolovMiyaokaYauProved `w954115.w765667` | 02 |
| 6 | BombieriLangConjecture | ProvedA `w453711.w765667` (BombieriLangBound, 05); ProvedB `w692440.w765667` (LangVojtaFiniteness, 01) | 05, 01 |
| 7 | BombieriLangHeights | ProvedA `w623813.w765667` (FromEquations, 04); ProvedC `w193599.w765667` (WithForms, 05); ProvedD `w349047.w765667` (ExplicitlyComputed, 09) | 04, 05, 09 |
| 8 | BombieriLangHypersurface | `w702949.w765667` | 04 |
| 9 | ClassGroupsAndFields | `w193900.w765667` | 11 |
| 10 | DedekindConjecture | ProvedC `w257247.w765667` (Quotient); ProvedE `w638770.w765667` (Compositum) | zeros |
| 11 | EffectiveFaltings | `w490576.w765667` | 02 |
| 12 | EffectiveFaltingsCosets | `w601852.w314313` (AckermannBounds), `w601852.w754360` (CutOutInWeight), `w601852.w765667` (Statement) | 05 |
| 13 | EffectiveMordell | `w739354.w765667` (Statement), `w739354.row` (JointStatement) | 03 |
| 14 | EffectiveMordellSharp | ProvedA `w281325.w765667` (Special, 03); ProvedB `w638209.w765667` (AllDegrees, 06) | 03, 06 |
| 15 | EffectiveRidout | `w893560.w765667` | 03 |
| 16 | EffectiveRoth | `w310549.w765667` | 11 |
| 17 | EffectiveShafarevich | `w729630.w765667` | 02 |
| 18 | EffectiveSubspace | `w546447.w765667` | 11 |
| 19 | ErdosSzemeredi | `w574923.w765667` | 03 |
| 20 | ExtendedRiemannHypothesis | ProvedB `w493061.w765667` | zeros |
| 21 | FourTermEquation | ProvedA `w532850.w765667` (Bound) | 12 |
| 22 | FueterPolyaConjecture | ProvedA `w966573.w765667` (IntegerStatement, 07); ProvedB `w484705.w765667` (RationalCase, 05) | 07, 05 |
| 23 | FueterPolyaExplicit | `w223513.w765667` | 03 |
| 24 | HeightConjecture | `w390513.w765667` | 03 |
| 25 | LangSilvermanConjecture | `w189314.w765667` | 01 |
| 26 | MordellPlaneCurves | `w363960.w765667` | 11 |
| 27 | PolynomialValues | ProvedA `w364194.w765667` (FewValues); ProvedB `w338165.w765667` (Sectors) | 07 |
| 28 | SerreUniformityQuestion | WA `w081103.w765667` (LargeImageAbove (2^2^2^20), 06); WB `w764040.w765667` (StrongUniformity, 04); WC `w245239.w765667` (SerreUniformity, 08); WD `w041520.w765667` (SerreUniformityRatAbove (2^2^161), 07) | 06, 04, 08, 07 |
| 29 | ShafarevichVarieties | ProvedA `w190838.w765667` (Hypersurfaces); ProvedB `w836680.w765667` (Varieties) | 01 |
| 30 | SharpMordellConjecture | `w256726.w765667` | 02 |
| 31 | SkolemPositivity | `w888854.w765667` | 03 |
| 32 | SkolemProblem | `w106464.w765667` | 03 |
| 33 | SzpiroConjecture | ProvedA `w307933.w765667` (OverField ∧ ConstantComputable, 05); ProvedB `w266767.w765667` (OverRationals, 10) | 05, 10 |
| 34 | SzpiroConjectureSharp | ProvedF `w791800.w765667` (OverField, 01); ProvedQ `w345333.w765667` (OverRationals, 10) | 01, 10 |
| 35 | TorsionConjecture | `w200431.w765667` | 01 |
| 36 | UniformBombieriLang | `w823025.w765667` | 04 |
| 37 | UniformMordellCount | `w958279.w765667` | 08 |
| 38 | UniformMordellCountSharp | ProvedC `w767795.w765667` (Count, 03); ProvedM `w138221.w765667` (Model, 08) | 03, 08 |
| 39 | VojtaConjecture | `w946862.w765667` | 06 |
| 40 | ZilberPinkConjecture | ProvedC `w078528.w765667` | zilber-pink |
| 41 | ZilberPinkHeights | ProvedC `w225141.w765667` | zilber-pink |

## What this closes in the tree, and what it doesn't

`RH.AlpogeVerified.Verified` holds EffectiveSubspace, EffectiveRoth, EffectiveRidout, AbcInequalityRationals,
ExtendedRiemannHypothesis and SzpiroConjecture. Given it, the module proves the following:

- **abc:** abc over ℚ with the explicit constant `tower 3 (12n + 90)`, and with it the three Formal Conjectures abc
  statements (`abc_explicit`). Also `c ≤ 2 e^B rad(abc)^B` (`abc_effective`).
- **ERH:** ERH in the totally real / CM form for every number field, including zeros with `re s ≥ 1`. This is the part
  OpenAI's theorem doesn't cover (`cm_form_all`, `totallyReal_form`, `cm_form`).
- **Szpiro:** Szpiro over ℚ with his constant (`szpiro_overRationals`). The abc session's
  `RH.FreyStitch.szpiro_frey_of_overRationals` takes exactly this.
- **Roth and Ridout:** both with explicit thresholds.

The following stay open, because none of the 41 statements builds a Galois representation from Hecke data or transfers
forms between groups:

- GlobalHolonomy for the genus's matter (`QuadraticDescent`, `UnitaryTransfer`, the 5040 twist);
- the Frey curve's ℓ-adic representation (the trace of Frobenius);
- semistable modularity and Mazur–Ribet.
