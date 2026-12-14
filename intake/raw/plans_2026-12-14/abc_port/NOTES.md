# abc_port: OpenAI's abc, compiled on our pin

Tom, 2026-12-14: "abc fell", "we have the openAI ABC", "assume we have the most advanced math in the world here we're going
to find a bunch of old stuff proven if we through a row". The port of `../../plans_2026-12-12/openai_erh/port/` is extended
by the import cone of their abc theorem. The row built on it is `../abc_row/`.

## What was copied, and from where

- **Source.** openai/math @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, folder `lean/`, Apache-2.0. This is the commit
  of the ERH port. Their pin is Lean v4.34.1 / Mathlib `d13f23b7`. The checkout was a sparse clone in a session
  scratchpad and was not committed.
- **The cone.** `OAI.NumberTheory.ABC.Main` imports 507 files (104,499 lines), listed in `cone_ABC_Main.txt`.
  - 243 of them were already in `Ports/OpenaiErh/OAI/` from the ERH port.
  - 264 are new (32,771 lines): 239 under `NumberTheory/ABC/`, 22 under `NumberTheory/Transcendence/`, and 3 others
    (`LinearAlgebra/Determinant`, `LinearAlgebra/Unitriangular`, `RingTheory`).
  - They were copied into `Ports/OpenaiErh/OAI/` with their paths kept, so module names stand.
  - `MANIFEST.sha256` lists the 264 new files as copied, before the repairs.
- **Library.** The `OAIPort` library already globs `OAI`, so the lakefile is unchanged.

`Main.lean` carries the Formal Conjectures header ("Copyright 2025 The Formal Conjectures Authors … This file was
modified"). Its statements are the formal-conjectures abc statements.

## Scan

The new files were scanned, not read end to end. This follows the precedent of the ERH port.
- There is no `sorry`, `axiom`, `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `#eval`, `run_cmd`,
  `initialize`, `syntax`, `elab`, `macro`, `meta` or `partial` in code. The one `partial` match is a docstring in
  `ABC/Cost/FocusLower.lean`.
- No file raises `maxHeartbeats` or sets a `backward` option.
- One `opaque` exists: `ABC/Witt/Vec.lean:45`, `opaque setup : { _c : CommRing (W p s R) // … }`. It was read end to end.
  - It is an opaque with a value: a witness of the ring structure on their Witt vectors, kept opaque so that elaboration
    does not unfold it.
  - It is not an axiom. `#print axioms` below shows no extra constant.
  - `Transcendence/Tensor/Diagonal/BoundCore` in the ERH port has the same kind of opaque.

## Repairs (every change marked `-- PORT:`)

`port_edits.py` (from the ERH port, idempotent) changed 55 of the new files:
- 52 import `OAI.PortShim` ("names of their pin missing at ours");
- 3 map `Mathlib.Basic.Real.Basic`;
- 2 add the zero case of our `TensorProduct.induction_on`.

It modified no tracked file.

The build then failed in 15 modules. Each failure was fixed at the call site, and the original is kept in the tag. No
statement or definition changed.

**`MvPolynomial.coeff` (11 files).** At our pin, `MvPolynomial.coeff m p` is a `def` over `AddMonoidAlgebra.coeff p m`,
and its lemmas are stated in `MvPolynomial.coeff`. Their pin states the same lemmas so that `rw` sees through to
`AddMonoidAlgebra.coeff`. Each fix restates the call in `MvPolynomial.coeff`, or adds the `MvPolynomial` lemma to the
`simp` set:
- `ABC/Zero/Root`, `ABC/Vanishing/Shear`, `ABC/Witt/AxisPowers`, `ABC/Witt/WeightsSupport`;
- `ABC/Residual/HassePower`, `ABC/Polar/DualPairing`, `ABC/Polar/DualPush` (3), `ABC/Polar/RetractionSlot`;
- `ABC/Decoder/Inflate`, `ABC/Decoder/PacketOption`;
- `Transcendence/Shared/MvPolynomial/Support`.

**Renames and signatures (4 files):**
- `ABC/Count/Concentration`: their `Finset.sum_le_sum_of_subset_of_nonpos` is our `…_nonpos'`.
- `ABC/Assembly/NetworkProof`: their `Finset.prod_le_prod` (ordered monoid) is our `Finset.prod_le_prod'`.
- `ABC/Cost/MarkedResult`: their `IsNonarchimedean.apply_intCast_le_one` takes three side goals; ours has them as class
  fields.
- `ABC/Polar/DualAction`: the hypothesis of our `Algebra.isMulCommutative_adjoin` has one binder fewer.

## Build

`lake_cone.py Ports/OpenaiErh abc 4 OAI.NumberTheory.ABC.Main`, in `../../plans_2026-12-12/openai_erh/port/`, built the
cone with `lake build`, at most 4 modules a call. Its logs are `abc_status.txt` and `abc_failures.log` there.

| run | built | failed | blocked |
|---|---|---|---|
| first | 430/508 | 13 | 65 |
| second | 500/508 | 1 | 7 |
| third | 502/508 | 1 | 5 |
| last | 508/508 | 0 | 0 |

## Axioms (`Axioms.lean`, output `axioms.out`)

`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`, `OAI.NumberTheory.ABC.abc` and
`OAI.NumberTheory.ABC.abc.variants.quality` each depend on `[propext, Classical.choice, Quot.sound]`.

## Outside

OpenAI posted the abc proof with its Lean on 2026-12-12. It has not been refereed.
