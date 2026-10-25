# Face-to-Brandt metric transport at level 167 — 2026-09-13

Source:
[`RHClose/FaceBrandtMetric167.lean`](../FaceBrandtMetric167.lean)

The module encodes receipt 198's literal golden Brandt columns
`delta_4-delta_6` and `delta_7-delta_8` in the zero-based class ordering.  It
uses the existing actual `B_2(167)`, actual reciprocal Eichler weights, and
the previously verified `octantToGolden` frame.

Verified identities:

```text
B_2(167) * S_g = S_g * M_g
S_g^T * D^(-1) * S_g = 2 I

E = S_g * octantToGolden
E^T * D^(-1) * E = A2_Gram
B_2(167) * E = E * covariantGoldenOperator
metricCompression(D^(-1), B_2(167), E) = covariantGoldenOperator
trace(metricCompression(D^(-1), B_2(167)^2, E)) = 3
```

Selected check:

```sh
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o .lake/build/lib/lean/RHClose/FaceBrandtMetric167.olean \
  -i .lake/build/lib/lean/RHClose/FaceBrandtMetric167.ilean \
  RHClose/FaceBrandtMetric167.lean
```

The initial 4096 MiB import attempt stopped with Lean's interpreter memory
exception.  The authorized serialized 6144 MiB retry passed.  All six
printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`; none depends on `sorryAx`.

Proof boundary: this closes the metric-corrected face/Brandt transport at the
single concrete golden level 167, including its intrinsic squared trace.  It
does not construct a compatible family at all golden levels or prove the
cofinal Pólya moment limits.  RH is not proved by this finite module.
