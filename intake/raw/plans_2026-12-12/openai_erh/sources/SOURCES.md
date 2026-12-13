# sources/: OpenAI's ERH Lean (the December 12, 2026 release)

**Source.** openai/math @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, their release of December 12, 2026 (PR #8,
"update-12-12"). It pins Lean v4.34.1 and Mathlib `d13f23b7`; the licence is Apache-2.0. `LICENSE` here is the copy in
`../../glued_genus/sources/openai-erh/`.

**Fetch.** A blobless sparse shallow clone into a session scratchpad, deepened once to the release's first parent `231fff3d`
to list what the release changed. Files are copied here unchanged; `SHA256SUMS` lists them (42 files and `LICENSE`).

**The release** (their `history.md`, December 12 section; `README.md`; both read in the scratchpad, not copied):
- 12 manuscripts in three families: 382 (transcendence: Schanuel, odd zeta values, Mumford–Tate, Leopoldt), 383 (abc, Vojta,
  Zilber–Pink) and 384 (ERH).
- Lean folders `NumberTheory/Transcendence` (11,724 files), `ExtendedRiemannHypothesis` (631), `Vojta` (569), `ABC` (332)
  and `EffectiveVojta` (234).
- Comparator challenges, including `ExtendedRiemannHypothesis.lean` and `HeckeArtin.lean` (read in the scratchpad, not
  copied).

## Fetched 2026-12-12, Tom: "fetch their five definition files and rebuild it"

These were read end to end by this session.
- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/EulerFactors.lean`: the Hecke and Artin definitions.
  `../ERHDefs.lean` is it as text.
- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean`: `CriticalLine`, `CriticalLine.riemannHypothesis`.
- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/CriticalStrip.lean`: Corollary 1.2 from Theorem 1.1, through
  their class field theory.
- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CriticalLine.lean`: `critical_line_of_comparison`.

## Fetched 2026-12-12, Tom: "we care about the stuff underneath it"

**Scope.** The statement layer under their Theorem 1.1 is the import closure of `Comparison/CriticalLine.lean`, the
definitions their four inputs need. It is 40 modules and 5,734 lines: 29 under `ExtendedRiemannHypothesis/` and 11 under
`Transcendence/`. They import only Mathlib.

**Who read what.**
- Every file was read end to end by one of two Opus agents, 20 files each, before the copy.
- This session also read `Primes/Target`, `Primes/Digit/Defs`, `Activation/Statement`, `Comparison/Gain`,
  `Comparison/CriticalLine` and `Rational`.

**What the reading found.**
- No metaprogramming, `set_option`, `opaque`, `implemented_by`, `sorry` or `axiom`. The word "axiom" occurs only in two
  comments.
- `Price/Geometry/Base.lean:8–9` credits Mathlib's `Convex/Body.lean` (Apache-2.0); kept as is.

**How it compiles.**
- `../port_layer.py` compiles them on our pin with their `module` headers.
- It makes three edits, each marked `-- PORT:` in the compiled copy: two Mathlib imports renamed (`Mathlib.Basic.Finite.Prod`
  and `Mathlib.Basic.Real.Basic` become `Mathlib.Data.…`) and one proof term (`ite_eq_left ‹_›` becomes `if_pos ‹_›`).
  No statement or definition is edited.

ExtendedRiemannHypothesis/:
- `Activation/Statement`, `Activation/Transfer/Defs`, `Angular/Defs`
- `Comparison/CoreTest`, `Comparison/CriticalLine`, `Comparison/Gain`, `Comparison/LowSignal`, `Comparison/TagTest`
- `DedekindZeta`, `Label/Holds`, `Pressure/PL/Basic`, `Pressure/PL/Pair`
- `Price/Defs`, `Price/Geometry/Axis`, `Price/Geometry/Base`, `Price/Geometry/Cell`, `Price/IRes`, `Price/View/Cost`,
  `Price/View/Defs`, `Price/View/Expansion`
- `Primes/Band`, `Primes/Chebotarev`, `Primes/Digit/Defs`, `Primes/Dirichlet`, `Primes/Excess`, `Primes/Frob`,
  `Primes/Scale`, `Primes/Target`, `Rational`

Transcendence/:
- `Arith/Adelic/Defs`, `Arith/Place/Below`, `Arith/Place/Defs`, `Arith/Place/Padic`, `Arith/Place/Value`
- `Tensor/Flat/Defs`, `Tensor/Layout`, `Tensor/Layout/Basic`, `Tensor/Price`
- `Tensor/SensorTwo/FlatSpec`, `Tensor/SensorTwo/Spec`

## Fetched into the scratchpad, not copied

The whole `ExtendedRiemannHypothesis/` folder (631 files) was fetched for its import graph. Only the 40 files above were read
in full. The proofs of their four inputs, which were not read, are:
- `Primes/Theorem.lean:123` `primeTarget`
- `Primes/Digit/Exists.lean:128` `hasDigitPrimes`
- `Activation/Theorem.lean:109` `arithmeticBound`
- `Comparison/UnboundedGain.lean:32` `gainLowerBound`

`LFunction/Hecke.lean` and `LFunction/FinitePlace.lean`: declaration lines only.
