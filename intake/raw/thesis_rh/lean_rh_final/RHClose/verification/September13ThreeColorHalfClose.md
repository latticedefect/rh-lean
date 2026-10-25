# Three-color half close verification — 2026-09-13

Source:
[`RHClose/ThreeColorHalfClose.lean`](../ThreeColorHalfClose.lean)

The module corrects the former one-stage trace normalization.  It treats the
already-proved forward/reflected `1/2` bound as the third of three independent
color halvings, so the intermediate coherent trace has target
`variance / 4`, not full variance.

Exact scalar identifications:

- `(1/2) * (1/2) * (1/2) = 1/8`;
- the same product equals the spherical-octant fraction;
- the same product equals the golden `q = 2` orbit phase.

The factorization is also realized on the actual finite octant face space:
[`OctantUniformQuotient.lean:108–120`](../OctantUniformQuotient.lean#L108-L120)
rewrites its uniform pairing as three nested Boolean half-averages for
arbitrary face waves.  That companion selected check passed at the authorized
serialized 6144 MiB retry after its 4096 MiB import attempt stopped with
Lean's interpreter memory exception.  Its seven printed declarations use only
the same standard axiom trio.

Selected check:

```sh
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o RHClose/verification/September13ThreeColorHalfClose.olean \
  -i RHClose/verification/September13ThreeColorHalfClose.ilean \
  RHClose/ThreeColorHalfClose.lean
```

Result: passed with no errors or warnings.  All seven printed declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`; none depends on
`sorryAx`.

Checked declarations:

1. `three_half_factors_eq_eighth`
2. `three_half_factors_eq_sphericalOctant`
3. `three_half_factors_eq_goldenPhase`
4. `eighth_le_of_three_color_halves`
5. `coherentTrace_tendsto_quarter_of_threeColorHorizonLimits`
6. `sharpGap_of_threeColorHorizonLimits`
7. `riemannHypothesis_of_threeColorHorizonLimits`

Proof boundary: the scalar composition, the face-space three-half
factorization, and the conditional RH consumer are verified.  Transporting
the face-space half-averages through the actual Brandt/Hecke intertwiner to
construct `fullColorMoment`, `firstColorMoment`, and their two finite
operator-equivariant half identities remains open globally.  The companion
[`September13FaceBrandtMetric167.md`](September13FaceBrandtMetric167.md)
constructs the exact metric-preserving intertwiner at the base level `167`;
extending it compatibly through the golden tower and proving its moment limits
is still required.  Deligne's local critical-circle control does not by itself
fill those fields.  RH is not proved by this module.
