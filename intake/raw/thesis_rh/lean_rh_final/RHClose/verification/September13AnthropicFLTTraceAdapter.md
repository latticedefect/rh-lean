# Anthropic FLT trace adapter verification — 2026-09-13

## Upstream source

- Repository: `https://github.com/anthropics/fermats-last-theorem`
- Commit: `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`
- A fresh `git fetch --depth=1 origin main` returned the same commit for
  `HEAD`, `FETCH_HEAD`, and `origin/main`.
- Eight added files: four theorem statements and their four `P2M/Sol` proof
  modules for the orthonormal cuspidal basis, cut-trace equality, spectral
  `HasSum`, and two-point cusp projection.
- Exact byte comparison against the partial upstream checkout: `8/8` passed.
- Updated selected-source manifest: valid JSON, `57` files, `2,547,309` bytes.
- The later GitHub filename-tree audit found and retained the abbreviated
  `JLData`, `JLConverse`, and `JLSynthesis` definitions. They construct the
  converse-theorem cusp candidate from a supplied Hecke eigensystem; they do
  not directly state the definite-quaternion Brandt/class-set transfer.
- The statement/proof pairs for constructing arbitrarily deep `JLData` and
  for producing a genuine cusp realization agreeing away from a finite set
  are retained as well.
- All ten added eigensystem, Langlands--Tunnell, and direct cusp-realization
  interface files compare byte-for-byte with the same pinned partial checkout.
  A full manifest verification checked all 57 files'
  byte counts and SHA-256 values with zero mismatches.
- The public cusp theorem weakens its result to agreement away from a finite
  set, but its exact solution defines `withLevel` with `a := Pi.a` and
  `b := Pi.b`, witnesses agreement using the empty set, and returns that exact
  object.  The stronger all-place coefficient preservation is therefore
  present in the proof witness but not exported by the public interface.
- A more direct retained theorem over `ℚ` constructs
  `IsArithGenuineCuspRealizable` with the exact input coefficients `a,b` from
  an explicit continuous, automorphic, cuspidal adelic Hecke eigenfunction.
  This makes the quaternionic Brandt-packet-to-adelic-cusp-function
  Jacquet--Langlands construction the preferred missing interface; the longer
  converse-theorem route is not forced.

The selected bundle remains a source-reading bundle, not a transitive Lean
package.  Upstream uses Lean 4.33.1; RHClose uses Lean 4.28.0.

## Local adapter

Checked only the new module, with one Lean process and two Lean threads:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/AnthropicFLTTraceAdapter.lean
```

This stopped during imports with Lean's interpreter memory exception.  After
that process exited, the authorized serialized retry was:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/AnthropicFLTTraceAdapter.lean
```

Result: exit code `0`.

All five selected declarations printed exactly the standard trio:

```text
[propext, Classical.choice, Quot.sound]
```

Declarations:

1. `coherentTraceSquare_eq_compactCovariance`
2. `coherentTrace_tendsto_of_fltCovarianceWeld`
3. `TraceLimitSupplier.coherentTrace_tendsto`
4. `SecondMomentSupplier.toGoldenHorizonSecondMomentLimits`
5. `riemannHypothesis_of_anthropicFLTSecondMomentSupplier`

No full project or Gate build was run.  This check validates the local
composition of the explicitly supplied welds; it does not instantiate the
Brandt-to-automorphic weld, compile the upstream theorem dependency closure,
or prove RH.

## Canonical JL finite spectral layer

The extended local module was checked separately with the authorized
serialized command:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o RHClose/verification/September13JacquetLanglandsAdelicLift.olean \
  -i RHClose/verification/September13JacquetLanglandsAdelicLift.ilean \
  RHClose/JacquetLanglandsAdelicLift.lean
```

Result: exit code `0`.

The new declarations prove real all-index Hecke commutation, preservation of
commutation by the common Eichler normalization, symmetry of every normalized
operator, pairwise commutation of the corresponding Euclidean endomorphisms,
spanning by their complete joint eigenspaces, and the associated internal
orthogonal direct sum.  All 27 selected declarations in the module print
exactly:

```text
[propext, Classical.choice, Quot.sound]
```

In particular, no selected declaration contains `sorryAx`.  This verifies the
finite simultaneous spectral decomposition.  It does not package its joint
characters as Anthropic `HeckeEigensystem`s or prove their arithmetic
cuspidal multiplicity/completeness, cut-trace identity, covariance match, or
cofinal limit.
