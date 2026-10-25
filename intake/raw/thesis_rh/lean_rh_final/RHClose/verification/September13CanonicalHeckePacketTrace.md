# Canonical Hecke packet trace verification — 2026-09-13

Source:
[`RHClose/CanonicalHeckePacketTrace.lean`](../CanonicalHeckePacketTrace.lean)

## Result

The canonical reciprocal-Eichler normalization makes the complete all-tooth
operator real Hermitian.  Spectral Parseval then proves the exact finite
identity

```text
coherentHorizonTraceSquare
  = sum_i (canonical complete-operator eigenvalue_i)^2.
```

The sum includes multiplicity and all cross-prime terms.  It canonically
constructs the abstract finite packet expansion and the finite
`BrandtCutTraceWeld`; these are no longer RH assumptions.  Exact equality of
the squared-packet sum with `compactHorizonPairCovariance` feeds the existing
three-moment quadrature directly.  Separately, the former orientation-energy
limit follows from the trace limit and

```text
horizonMirrorRemainder - goldenPolyaLevelResidual -> 0.
```

The same module also proves the exact finite diagnostic

```text
(1/2) * coherentHorizonTraceSquare <= horizonOrientationEnergy.
```

Therefore any `GoldenHorizonSecondMomentLimits` supplier would imply the
universal `StrongHalfGap`, four times stronger than the intended `1/8` gap.
A certified window with energy below half its variance would rule that supplier
out.  The existing numerical Pólya probe is consistent with a quotient near
`1/8`, but it is explicitly uncertified and is not used by the Lean theorem.
This structural half-gap is a reason to avoid treating the complete
two-orientation trace route as the primary RH close.

The packet/covariance equality, remainder comparison, and any certified
half-gap counterexample are not proved by this module, so this result does not
prove RH.

## Checked declarations

1. `trace_mul_self_eq_sum_eigenvalues_sq`
2. `canonicalCompleteAdelicOperator_isHermitian`
3. `coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution`
4. `canonicalPacketContribution_nonneg`
5. `canonicalCuspidalCutTraceExpansion`
6. `canonicalBrandtCutTraceWeld`
7. `canonicalBrandtCovarianceWeld_of_packetSum_eq`
8. `coherentTrace_tendsto_of_canonicalPacketCovariance`
9. `orientationEnergy_tendsto_of_trace_and_remainderResidual`
10. `half_coherentHorizonTraceSquare_le_orientationEnergy`
11. `strongHalfGap_of_goldenHorizonSecondMomentLimits`
12. `no_goldenHorizonSecondMomentLimits_of_halfGap_counterexample`

Every selected `#print axioms` result was exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` in these declarations.

## Serialized check

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o RHClose/verification/September13CanonicalHeckePacketTrace.olean \
  -i RHClose/verification/September13CanonicalHeckePacketTrace.ilean \
  RHClose/CanonicalHeckePacketTrace.lean
```

The command completed successfully under the RHClose one-process rule.
