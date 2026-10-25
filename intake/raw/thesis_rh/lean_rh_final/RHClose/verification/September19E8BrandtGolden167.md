# Finite E8-to-Brandt golden plane — 2026-09-19

`E8BrandtGolden167.lean` reuses the certified integral E8 clock and Gram
from `RiemannHypothesis/GoldenTerminiLeech` and the actual level-167 Brandt
golden basis from `RHClose/FaceBrandtMetric167`. The E8 coordinate roots
`e₁,e₅` are an orthogonal cyclic plane for `theta_E8ᵀ`: its restriction is
the same symmetric golden companion matrix `[[0,-1],[-1,-1]]` as the Brandt
`B₂(167)` restriction. The E8 four-times-lattice plane Gram is `8I₂`;
scaling by `1/2` gives `2I₂`, exactly the Brandt reciprocal-Eichler Gram.
`e8ToBrandt167` is an explicit `15×8` matrix that maps these scaled E8
columns to the Brandt columns and intertwines on that plane only.

The fixed-level extension is also kernel-checked. Given a supplied
`InvolutedHeckeTower 15 167` whose endpoint is the concrete Fricke matrix
and whose `T₂` is the concrete `B₂(167)`, the existing
`FrickeOddGoldenTransport167` theorem restricts every `T_n` to the golden
plane. `e8ShellOfTower` defines the corresponding E8-side affine action
using the *same Brandt-extracted coefficients*. Lean proves the E8 clock
commutes with every such shell and `e8ToBrandt167` intertwines the shell
with the actual `T_n` on the selected plane for all `n`. This does not
construct the tower or independently derive E8 Hecke operators.
The identical linear-combination argument reaches the actual V prime-power
operators, including the lower-power subtraction. The E8 clock commutes
with the extracted V shell at every index, and the map intertwines the V
action on the same golden plane.

This is only the two-dimensional golden sector of the level-167
`15=1+2+12` mode ledger. The Ward photon occupies one line, and twelve
remaining modes are not mapped by this selected E8 plane. The existing
`RiemannHypothesis/RicciClip.lean` proves conditional step-size convergence
of the level-167 flow to the photon line; its theorem does not turn this
finite mode count into cofinal prime-level transport or a color moment.

The existing integral order-five E8 clock maps the selected plane to a
different one. Lean proves the image plane again has golden action and
Gram `8I₂`; the script `sage/315_e8_fold_involution_root_test.sage` checks
exactly that the first two planes have combined rank four. Its separate
enumeration finds 120 of 240 roots with an orthogonal golden cyclic mate.
These rank and count results are Sage checks, not Lean theorems.

The exact Sage run used the fresh writable `DOT_SAGE` cache and exited 0;
its relevant output was:

```text
E8 roots: 240
roots mapped to E8 roots by ambient fold J: 0
E8 roots with orthogonal golden cyclic mate: 120
first cyclic Gram: [8 0; 0 8]
clock image of selected E8 golden plane equals itself: False
rank of first two golden planes: 4
rank of all five clock-orbit planes: 4
```

Selected serialized check:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/E8BrandtGolden167.lean
exit 0; no warnings
```

All sixteen selected `#print axioms` results contain only `propext`,
`Classical.choice`, and `Quot.sound`. The earlier 4096 MiB attempt stopped
during imports/finite elaboration; the final 6144 MiB selected check is the
accepted one. The all-index statement is conditional at fixed level 167;
no FLT class-set tower, cofinal levels, full trace-Gram/color-moment limit,
or RH theorem is claimed.
