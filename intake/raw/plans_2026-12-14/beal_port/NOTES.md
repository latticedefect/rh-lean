# beal_port: OpenAI's Beal's conjecture, compiled on our pin

Tom, 2026-12-15: pasted the alphaXiv page of "Beal's conjecture and primes of order three" (OpenAI, December 14, 2026)
and the openai/math `history.md` entry for December 14, then "Yes, download it" and "Yes, wire both". The port of
`../../plans_2026-12-12/openai_erh/port/` and `../abc_port/` is extended by the import cone of their Beal theorem. The
bridge built on it is `../beal_bridge/`.

## What was copied, and from where

- **Source.** openai/math @ `d8a83e95f2784780115951f4e26343f0de305676` (main on 15 Dec 2026), folder `lean/`, Apache-2.0
  (`Ports/OpenaiErh/LICENSE`). Their pin is Lean v4.34.1 / Mathlib `d13f23b7`. The checkout was a sparse clone (`lean/`
  only) in a session scratchpad and was not committed.
- **Their scope** (`lean/docs/385.md`): Lean proves Beal's conjecture and, for equal exponents, Fermat's Last Theorem.
  The Lean proof differs from the paper's, and the main results of the other three papers of family 385
  (Erdős–Mollin–Walsh, simultaneous adelic comparison, absolute spectral height inequalities) are not formalized.
- **The cone.** `OAI.NumberTheory.Beal.Main` and `OAI.NumberTheory.Beal.FermatLastTheorem` import 925 files
  (`cone_Beal_Main.txt`): 655 under `NumberTheory/Beal/`, 214 `Transcendence`, 47 `ExtendedRiemannHypothesis`, 7 `ABC`,
  1 `Combinatorics`, 1 `SetTheory`. Mathlib is the only outside dependency.
  - 258 of them were already in `Ports/OpenaiErh/OAI/` from the ERH and abc ports, byte for byte the upstream text up to
    those ports' own `-- PORT:` repairs. They were left alone; no tracked file was replaced.
  - 667 are new (101,498 lines): all 655 Beal files and 12 others (`Combinatorics/WeakComposition`,
    `SetTheory/CountableIncompleteness`, `ABC/LogRootDiscriminant`, `ABC/Witt/Shape`, `Transcendence/AffineSol`,
    `Transcendence/Arith/Place/FixedEmbedding`, `Transcendence/Curves/Cover/{BaseChange,Defs,IsChange,Splitting}`,
    `Transcendence/Shared/PolyAction/Basic`, `Transcendence/Shared/Smooth`).
  - They were copied into `Ports/OpenaiErh/OAI/` with their paths kept, so module names stand. `MANIFEST.sha256` lists
    the 667 new files as copied, before the repairs.
- **Library.** The `OAIPort` library already globs `OAI`, so the lakefile is unchanged.
- **The statements.** `Beal/Main.lean`, `Beal/FermatLastTheorem.lean` and `Beal/GCD.lean` are byte-identical to upstream.
  `OAI.NumberTheory.Beal.conjecture`: for positive `a, b, c` and `x, y, z ≥ 3` with `a ^ x + b ^ y = c ^ z`, some prime
  divides `a`, `b` and `c`. `BealConjecture.beal_conjecture` is the Formal Conjectures gcd form (`GCD.lean`, Formal
  Conjectures header, "This file was modified"). `OAI.NumberTheory.Beal.fermatLastTheorem : FermatLastTheorem` is
  Mathlib's statement at our pin (`∀ n ≥ 3, FermatLastTheoremFor n`).

## Scan

The new files were scanned, not read end to end, following the ERH and abc ports.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `#eval`, `ofReduceBool` or
  `partial def` in code.
- About a dozen files run code at compile time; each was read before building: four tactics (`beal_num`, `rates`,
  `packed_ring`, `quartic_pack`) and several smaller ones, two data-table readers (`Klein/Verify`, `Klein/Params`),
  local macros and a positivity extension (`Rate`). Each builds proof terms that the kernel checks; none does IO, adds an
  axiom or changes the environment beyond ordinary declarations.
- Several files raise `maxHeartbeats` (up to `0`) and use `decide +kernel`.
- `scripts/forbidden-scan.sh` does not scan `Ports/`; its pattern plus `sorry`, `admit`, `ofReduceBool` was run over the
  667 new files: no hits.

## Repairs (every change marked `-- PORT:`, with the original text in the comment)

92 of the 667 files changed, 115 marks; the full diff against upstream is `port_diff.txt`. All edits are inside proofs
or import lines; no statement changed. No new shim file.
- By the earlier ports' rules: 68 files import `OAI.PortShim`; 6 `Mathlib.Basic.X` imports map to `Mathlib.Data.X`;
  5 `| zero` cases for tensor-product induction.
- By hand (38 lines):
  - Mathlib modules missing at our pin: `Ideal.Quotient.HasFiniteQuotients.{Basic,Norm}` → `HasFiniteQuotients`;
    `Topology.Algebra.Group.ContinuousDiv` → `Group.Basic`.
  - Side arguments our lemmas don't take: `IsNonarchimedean.apply_{nat,int}Cast_le_one`; `add_eq_{left,right}_of_lt`
    and `add_eq_max_of_ne` (no `map_neg`; in one place named arguments `x`, `y` for `a`, `b`).
  - Renames: `apply_sum_eq_of_lt` (argument order), `finsum_le_finsum` → `finsum_le_finsum'`,
    `LDL.isLowerTriangular_lowerInv` → `LDL.lowerInv_triangular`, `TensorProduct.inductionOn` → `induction_on`,
    `Finsupp.equivMapDomain_apply` → `mapDomain_equiv_apply`.
  - `logDeriv_mul` is stated for `fun z => f z * g z` at our pin, for `f * g` at theirs: restated in two places.
  - `MvPolynomial.coeff` (the abc port's issue): Mathlib's `coeff_sum`, `coeff_C_mul`, `coeff_X`, `coeff_C`, `coeff_add`
    named in `simp` sets in place of unfolding `coeff`.
  - Tactic behaviour: one `simp` needed `apply_ite`; `unfold slope` → `unfold Enumeration.slope` (Mathlib's
    `_root_.slope` is in scope at our pin); two zero cases closed by hand.

## Build and axioms

- 926 modules (the cone plus `OAI.PortShim`), 667 new compiles, about 15 minutes with at most 6 Lean processes. The final
  `lake build OAI.NumberTheory.Beal.Main OAI.NumberTheory.Beal.FermatLastTheorem` completed successfully.
- `axioms.out` (from `Axioms.lean`): `OAI.NumberTheory.Beal.conjecture`, `OAI.NumberTheory.Beal.fermatLastTheorem` and
  `BealConjecture.beal_conjecture` each depend on `[propext, Classical.choice, Quot.sound]`.

## Not checked

Their Mathlib at `d13f23b7` was not available here, so the definition `FermatLastTheorem` was compared only at our pin.
The paper's Theorem 1.2 (the explicit bound in terms of primes of order three) is the paper's route; the Lean proof
differs and was not read for an explicit constant.
