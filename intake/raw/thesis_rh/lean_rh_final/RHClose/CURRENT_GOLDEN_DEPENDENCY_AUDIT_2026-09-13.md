# Current Golden RH Build and Dependency Audit — 2026-09-13

## Result

The corrected current-path audit compiles. It imports only the live golden
three-color route and its Galois, Krein, metric, Ward, Jacquet--Langlands,
packet-trace, and Wick modules. It does not import the `RHClose.lean` umbrella
or mix legacy proof doors into the result.

Command:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M12288 \
  RHClose/verification/September13CurrentGoldenDependency.lean \
  -o /private/tmp/rhclose-rebuild-2026-09-13/September13CurrentGoldenDependency.olean \
  -i /private/tmp/rhclose-rebuild-2026-09-13/September13CurrentGoldenDependency.ilean
```

Result: exit code `0`. The generated typed audit is
`verification/September13CurrentGoldenDependency.lean`.

All ten selected declarations print only:

```text
propext, Classical.choice, Quot.sound
```

No selected declaration contains `sorryAx`.

## Actual terminal dependency

Lean reports that
`riemannHypothesis_of_threeColorHorizonLimits` has a depth-seven graph of 122
declarations and 569 edges. Its direct proof dependencies are the abstract
supplier `ThreeColorHorizonLimits`, the exact sharp-gap theorem, and the
Pólya/RH equivalence. The terminal theorem is at
`ThreeColorHalfClose.lean:168`; it accepts a supplied
`ThreeColorHorizonLimits` and does not construct one.

The supplier fields are explicit at `ThreeColorHalfClose.lean:89-115`:

1. a metric and window coefficient;
2. pre-color and first-color moments;
3. a cofinal golden-level sequence;
4. convergence of the pre-color moment to Pólya variance;
5. the first exact factor `1/2`;
6. the second exact factor `1/2`, identifying the coherent Hecke trace;
7. convergence of orientation energy to Pólya weighted energy.

Those fields, together with the already-proved final parallelogram half,
produce the exact `1/8` inequality at `ThreeColorHalfClose.lean:142-174`.

## Where the existing bricks stop

### Galois / golden wave

`GoldenPrimeWaveFamily` already carries both conjugate waves for every golden
orbit copy and every `Q <= P`, together with the endpoint involution and the
full photon/golden/complement trace split
(`InvoluteQToP.lean:522-603`). This object is still an interface: the source
itself says that constructing the all-level arithmetic family is not proved
(`InvoluteQToP.lean:533-535`). No concrete inhabitant of
`GoldenPrimeWaveFamily` was found in the active RHClose source.

### Krein / signed golden frame

`SignedGoldenShellFamily` treats both strict-golden trace signs in one metric
frame and supplies commuting self-adjoint intertwined shell actions
(`SignedMetricCovariantGolden.lean:156-190`). This resolves the finite sign
branch algebra. It does not construct the global arithmetic coefficients or
the three-color moments.

### Metric trace transport

`GoldenPrimeMetricTraceFamily` retains every golden-orbit copy with
multiplicity and pairwise reciprocal-Eichler orthogonality
(`GoldenMetricTraceTransport.lean:223-244`). Its theorem at lines 271-295
transports the complete all-`Q <= P` square and sums it over all orbit copies.
Lean's reverse type search finds no consumer that converts this family into
`ThreeColorHorizonLimits`.

The level-167 instance is concrete: the corrected face-to-Brandt map is an
exact isometry and intertwiner (`FaceBrandtMetric167.lean:79-96`). That is one
level, not a cofinal family.

### Ward / JL / FLT covariance

Ward centering is proved. The JL and canonical packet modules prove exact
complete-square transport and spectral Parseval. `BrandtCovarianceWeld`,
however, feeds `TraceLimitSupplier`, whose current target is the older
full-variance identity (`AnthropicFLTTraceAdapter.lean:122-163`). The remaining
finite equality is still passed as `hmatch` at
`CanonicalHeckePacketTrace.lean:141-152`.

That old full-variance supplier must not be inserted into the corrected route:
the complete two-orientation inequality would then force the already-recorded
spurious half-gap. The corrected route needs the two color quotients before
the final mirror half.

### Wick / complex time

The Wick modules exactly re-express the two second moments:

- Hecke even curvature equals the complete coherent trace square
  (`CanonicalWickTrace.lean:175-187`).
- endpoint-even shell curvature equals compact horizon covariance
  (`WickCovariance.lean:199-224`).

They are not dependencies of the terminal three-color RH theorem. They provide
a language for the finite second-moment comparison, not an inhabitant of the
three-color supplier.

## Exact current gap

The codebase has the algebraic pieces, but they are not connected to the live
terminal type. The missing construction is one theorem/constructor of the
following shape:

```text
existing cofinal GoldenPrimeWaveFamily
+ signed golden shell data
+ metric packet embeddings for every orbit copy
+ the two equivariant color projections
+ the corresponding continuum limits
    -> ThreeColorHorizonLimits
```

The genuinely mathematical obligations inside that constructor are the two
operator-equivariant color-halving identities and the two continuum limits.
Galois pairing, Krein sign covariance, level-167 metric transport, Ward
centering, complete-square Parseval, and Wick curvature are already proved
finite bricks. RH is not proved until the global family and these four fields
are supplied.

## Generated maps

The older source import-map generator omitted RHClose entirely. It now scans
all active local Lean libraries, their root entry modules, and excludes
verification/recovery snapshots. The regenerated artifacts are:

- `DEPENDENCY_MAP_2026-09-13.md`
- `DEPENDENCY_MAP_2026-09-13.json`
- `dependency_graph_2026-09-13.dot`
- `dependency_graph_2026-09-13.svg`

The source map is useful for build reachability. The declaration-level audit
above is authoritative for the actual current proof term.
