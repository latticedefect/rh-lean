# V photon line — 2026-09-19

`BrandtVPhoton.lean` proves the exact Ward eigenvalue of the prime-power V
operator is its mass norm `q^(a-1)+q^a`, including `a=1`. For a supplied
`InvolutedHeckeTower`, all prime-power teeth strictly below the level share
the all-ones eigenline. Given a positive Eichler metric, their canonically
normalized packet matrices share its normalized image.

Selected serialized check:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/BrandtVPhoton.lean
exit 0; no warnings
```

The three printed axiom sets contain only `propext`, `Classical.choice`, and
`Quot.sound`. No rank-one trace split or asymptotic photon bound is claimed.
In particular this finite common eigenline does not remove the residual
from the two separately squared horizon orientations.
