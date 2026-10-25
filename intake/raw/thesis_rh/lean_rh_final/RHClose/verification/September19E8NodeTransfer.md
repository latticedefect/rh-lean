# Two-node E8 color transfer — 2026-09-19

`E8NodeTransfer.lean` uses the existing `A_E8` order-five integral isometry
and `G_E8` Gram certificate from `RiemannHypothesis/GoldenTerminiLeech`.
The transfer on tagged E8 basis coordinates goes forward by `A_E8ᵀ` and
backward by its fourth power. Lean proves the two-node map is an involution,
has no fixed tagged node, reverses the Boolean color sign, and preserves
the E8 quadratic form and its norm-two root-coordinate level.

Selected serialized check:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/E8NodeTransfer.lean
exit 0; no warnings
```

All six printed axiom sets contain only `propext`, `Classical.choice`, and
`Quot.sound`. This is a certified finite E8 lattice-coordinate transfer,
not an identification of either node with a Brandt class set or the
photon-free V-Hecke packet at all indices. A separate finite `q=2`
golden-plane map is checked in `September19E8BrandtGolden167.md`; it does
not supply coefficient/trace-Gram invariance for the moving support, a
second color half, the horizon limit, or RH.
