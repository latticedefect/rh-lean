# V packet synthesis check — 2026-09-19

`BrandtVPacketSynthesis.lean` connects three existing pieces without an additional
spectral or arithmetic hypothesis. For a supplied `InvolutedHeckeTower S` and
`HeckeEichlerMetric M`, `packetV` is the canonical symmetric normalization of the
actual V-Hecke matrix. `packetCoeff` uses its `(i,j)` matrix entry and the packet
weight is `12/(p-1)`. The file proves:

- `packetGram_eq_vTraceProduct`: the complete entry Gram equals the normalized
  actual V trace-product Gram;
- `packetEnergy_eq_vTraceGram`: the generic Hilbert-valued synthesis energy is
  exactly the existing V trace Gram contraction;
- `packetEnergy_tendsto_fullPrime`: on all prime powers below the moving level,
  this synthesis tends to the full Pólya prime energy, assuming a cofinal tower,
  an Eichler metric at each level, and `EichlerTraceTower`.

Selected check, serialized and within the requested one-worker memory cap:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/BrandtVPacketSynthesis.lean
exit 0; no warnings
```

All three selected `#print axioms` outputs report only `propext`,
`Classical.choice`, and `Quot.sound`. This does not construct the arithmetic
tower or metric, identify the coordinate packet with an automorphic newform,
prove the same-coefficient horizon limit or the corrected two-color moment
identities, establish the sharp `1/8` gap, or prove RH. The older direct
coherent-trace-to-full-variance supplier is superseded by the half-gap audit
in `PROOF-PATH.md`.
