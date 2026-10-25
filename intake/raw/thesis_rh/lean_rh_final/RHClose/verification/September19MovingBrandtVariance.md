# Moving Brandt variance: selected Lean check, 2026-09-19

Source: `RHClose/MovingBrandtVariance.lean`.

The first import attempt used `BrandtVPhotonSplit` and stopped because its
`.olean` is absent; no dependency build was started.  The source was changed
to reuse the cached `BrandtVPhoton` photon eigenline directly.  A selected
4096 MiB check then reached Lean but stopped with `memory_exception` before
diagnostics.  One serialized 6144 MiB lane was used for source repairs and
the final check:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/MovingBrandtVariance.lean
exit 0
'RHClose.MovingBrandtVariance.goodPrimeMarkov_photon' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'RHClose.MovingBrandtVariance.goodPrimeDirichlet_sub_cuspNormSq_abs_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'RHClose.MovingBrandtVariance.eighth_le_goodPrimeGap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'RHClose.MovingBrandtVariance.eighth_cuspNormSq_le_goodPrimeDirichlet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

The result is a finite conditional estimate on the actual normalized
first-power V-Hecke packet, including a one-eighth cusp Poincaré inequality
for `q ≥ 3`.  Its cusp Ramanujan quadratic bound is an explicit hypothesis,
not constructed from `HeckeTower`.  No all-level Brandt tower,
window-to-class map, Pólya variance limit, or RH theorem is supplied here.
