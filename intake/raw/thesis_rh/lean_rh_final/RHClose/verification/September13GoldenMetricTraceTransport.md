# Golden-prime metric trace transport — 2026-09-13

Sources:

- [`RHClose/GoldenMetricTraceTransport.lean`](../GoldenMetricTraceTransport.lean)
- [`RHClose/FaceBrandtMetric167.lean`](../FaceBrandtMetric167.lean)

The general module proves the exact left-inverse identity

```text
E^T D E = G,  B E = E A
  ==> G^(-1) E^T D B E = A
```

and its trace-square consequence.  It then applies the identity after the
complete finite Hecke operator is assembled and squared.  Consequently every
cross-index term remains present before the trace is taken.

The tower wrapper is intentionally indexed by the existing
`GoldenPrimeWaveFamily`.  Its outer levels are the selected golden level
primes `P`.  The exact `primeWave_square_trace_eq` specialization uses
`primeWaveSupport (levelPrime P)`, hence all and only Hecke primes `Q <= P`.
The more general finite-support theorem also admits the prime-power teeth.
The full family uses the dependent orbit index `i : Orbit P`, so distinct
golden copies have separate shell coefficients and embeddings.  Pairwise
reciprocal-Eichler orthogonality is recorded, and the trace identity is summed
over all copies with multiplicity.

“Golden level” here means the resonance condition
`X^2+X-1 | charpoly(B_2(P))`, not simply the inert condition `(5/P)=-1`.
The general global route can still index all prime levels and use an empty
orbit type at non-resonant levels; this specialized theorem does not assert
that the resonance levels are cofinal.

Selected checks:

```sh
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o .lake/build/lib/lean/RHClose/GoldenMetricTraceTransport.olean \
  -i .lake/build/lib/lean/RHClose/GoldenMetricTraceTransport.ilean \
  RHClose/GoldenMetricTraceTransport.lean

LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o .lake/build/lib/lean/RHClose/FaceBrandtMetric167.olean \
  -i .lake/build/lib/lean/RHClose/FaceBrandtMetric167.ilean \
  RHClose/FaceBrandtMetric167.lean
```

The first 4096 MiB attempt for the trace module stopped during imports with
Lean's interpreter memory exception.  The already-authorized serialized
6144 MiB retry passed.  The dependent level-167 module was then rebuilt
against that object and also passed.

All eleven printed declarations in `GoldenMetricTraceTransport` and all six in
`FaceBrandtMetric167` depend only on `propext`, `Classical.choice`, and
`Quot.sound`; none depends on `sorryAx`.

At the concrete golden prime `P=167`, Lean proves

```text
metricCompression(D^(-1), B_2(167), E) = covariantGoldenOperator
trace(metricCompression(D^(-1), B_2(167)^2, E)) = 3.
```

Proof boundary: the metric trace algebra and the literal `167` instance are
closed.  The current exact Sage receipt
`sage/_out/348_metric_covariant_measured_golden_tower.json` certifies the
analogous all-prime-power embeddings at the four measured strict-golden
levels `23, 67, 107, 167` (723 exact checks), but that finite census has not
been ported to Lean as a cofinal family.  A compatible packet embedding over
cofinally many golden primes, the two finite color-half trace identities, and
the continuum moment limits remain required.  RH is not yet proved.
