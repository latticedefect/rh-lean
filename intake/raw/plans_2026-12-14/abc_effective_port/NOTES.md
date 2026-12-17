# abc_effective_port: OpenAI's effective abc, compiled on our pin

Tom, 2026-12-15: "why aren't we doing that" (go-ahead to port OpenAI's effective abc and put its explicit constant on
the tree's Szpiro bound for the Frey modification). The port of `../../plans_2026-12-12/openai_erh/port/`,
`../abc_port/` and `../beal_port/` is extended by the import cone of their effective abc. The bridge built on it is
`../abc_effective/`.

## What was copied, and from where

- **Source.** openai/math @ `d8a83e95f2784780115951f4e26343f0de305676`, folder `lean/`, Apache-2.0
  (`Ports/OpenaiErh/LICENSE`), the commit of the Beal port. Their pin is Lean v4.34.1 / Mathlib `d13f23b7`. The
  checkout was a sparse clone in a session scratchpad and was not committed. Only `.lean` files were copied out; none
  of its scripts or its lakefile was run.
- **Their scope** (`lean/docs/383.md`, "Comparator links"). In `ComparatorChallenges/EffectiveABC.lean`:
  - L59–L69: the explicit threshold for the logarithmic radical and the explicit abc inequality;
  - L73–L81: the strict cutoff and attainment of the least multiplier;
  - L86–L103: primitive recursive computation of all maximizing triples and of the optimum.

  The proofs are in `OAI/NumberTheory/ABC/Effective/Main.lean`: `log_radical_bound`, `explicit_abc_bound`,
  `strict_cutoff`, `optimal_multiplier`, `primrec_maximizers`, `primrec_optimum` (and `effective_abc`,
  `computable_optimal_search`, from which they follow). Their definitions (`eta`, `wittLength`, `digitCount`,
  `heightThreshold`, `cutoff`, `RawTriple`, `Admissible`, `cut`, `ratio`, `optimum`, `multipliers`) are in
  `Effective/Statement.lean`, and `radical` in `ABC/Basic.lean` (already ported). Each comparator definition and each of
  the six comparator theorem statements was compared with OAI's text, whitespace ignored: all identical, including the
  comparator's own `radical` (`n.primeFactors.prod id`).
- **The cone.** `OAI.NumberTheory.ABC.Effective.Main` imports 569 files (`cone_ABC_Effective_Main.txt`; the walk follows
  `import`, `public import`, `meta import` and `public meta import` lines): 289 under `NumberTheory/ABC`,
  229 `Transcendence`, 45 `ExtendedRiemannHypothesis`, 6 others. Mathlib is the only outside dependency.
  - 500 of them were already in `Ports/OpenaiErh/OAI/` from the ERH, abc and Beal ports. For each, the d8a83e95 text
    was hashed and compared with the upstream-as-copied hashes in the three earlier manifests
    (`../../plans_2026-12-12/openai_erh/port/MANIFEST.sha256`, `../abc_port/MANIFEST.sha256`,
    `../beal_port/MANIFEST.sha256`): all 500 are unchanged upstream since they were copied. **No port file was
    replaced.** All 500 were already built.
  - 69 are new (8,325 lines as copied): 65 under `NumberTheory/ABC/Effective/` and 4 under `RingTheory/LogValuation/`.
    They were copied into `Ports/OpenaiErh/OAI/` with their paths kept, so module names stand. `MANIFEST.sha256` lists
    the 69 as copied, before the repairs.
- **Library.** The `OAIPort` library already globs `OAI`, so the lakefile is unchanged.

## Scan

The 69 new files were scanned, not read end to end, following the earlier ports.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `#eval`, `ofReduceBool`,
  `partial`, `opaque`, `run_cmd`, `initialize`, `elab`, `macro`, `syntax` or `meta` anywhere in them. No `set_option` at
  all (no raised `maxHeartbeats`, no `backward` option). There is no compile-time code to read.
- `decide` appears only on small numeral goals (`4 ≤ 300`, `10 ^ 10 ≤ 2 ^ 34`, …) and inside the definitions of the
  search (`Statement.lean`: `candidates`, `compareLE` filter by `decide`). No `decide +kernel`.
- The explicit cutoff is never evaluated: `Statement.lean` says to keep it symbolic, and no file does otherwise.
- `scripts/forbidden-scan.sh` does not scan `Ports/`; its pattern plus `sorry`, `admit`, `ofReduceBool` was run over the
  69 new files: no hits.

## Repairs (every change marked `-- PORT:`, with the original text in the comment)

9 of the 69 files changed, 10 marks; the full diff against upstream is `port_diff.txt`. All edits are import lines or
inside proofs; no statement or definition changed. No new shim file.
- By the earlier ports' rule (`port_edits.py`, from the Beal port's tools, run on a staging copy): 9 files import
  `OAI.PortShim` (they use `ite_eq_left`, `ite_eq_right` or `Finset.prod_le_prod₀`). No Mathlib import needed renaming;
  no tensor-product induction needed a zero case.
- By hand (1 line): `Effective/Price/Transfer.lean:25`, their `Finset.prod_le_prod` (ordered monoid) is our
  `Finset.prod_le_prod'`, as in the abc port's `ABC/Assembly/NetworkProof`.

## Build

The cone was built with the Beal port's `lake_cone` script (batches of 4 modules, waiting while another `lake build`
ran in the checkout or more than 6 Lean processes were up).

| run | built | failed | blocked |
|---|---|---|---|
| first | 566/570 | 1 (`Price/Transfer`) | 3 |
| after the repair | 570/570 | 0 | 0 |

(570 = the cone plus `OAI.PortShim`.) Then `lake build OAI.NumberTheory.ABC.Effective.Main` completed successfully.
`lake build OAI.NumberTheory.ABC.Main OAI.NumberTheory.Beal.Main OAI.NumberTheory.ExtendedRiemannHypothesis.Main`
completed successfully with nothing to rebuild (no file of theirs was touched).

## Axioms (`Axioms.lean`, output `axioms.out`)

`log_radical_bound`, `explicit_abc_bound`, `strict_cutoff`, `optimal_multiplier`, `primrec_maximizers`,
`primrec_optimum`, `effective_abc` and `computable_optimal_search` (namespace `OAI.NumberTheory.ABC.Effective`) each
depend on `[propext, Classical.choice, Quot.sound]`. So do the three earlier capstones, `OAI.NumberTheory.ABC.abc`,
`OAI.NumberTheory.Beal.conjecture` and `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`.

## The constant

`cutoff δ = 3 ^ 2 ^ (2 ^ (2 ^ ⌈64000/η⌉₊) ^ 50) ^ 3`, `η = δ/(1 + 2δ)`, is both the explicit multiplier and the cutoff
of the search. It is a concrete term, but not one that can be evaluated: at `δ = 1` it is
`3 ^ 2 ^ 2 ^ (3 · 2 ^ 9600000)` (proved in the bridge, `RH.AbcEffective.cutoff_one`). See `../abc_effective/NOTES.md`.

## Outside

The effective abc is in openai/math at d8a83e95 (main on 15 Dec 2026); `docs/383.md` ties it to the paper *The abc
conjecture* (dated December 11, 2026). When the effective part first appeared upstream was not checked. It has not been
refereed.

From a session scratchpad, 2026-12-17: `classify.py` and `lake_cone_eff.py` are the port tools.
