# Jacquet--Langlands adelic lift verification — 2026-09-13

## Source distinction

The earlier thesis module
`thesis_final/lean/Framework/NumberTheory/JacquetLanglandsB2.lean` contains an
opaque Brandt eigenvalue and the axiom `brandt_eq_newform_hecke`.  Its newform
is existentially selected after the prime, so it does not construct one common
Hecke-equivariant linear map or an Eichler--Petersson isometry.

`RHClose/JacquetLanglandsAdelicLift.lean` instead types the simultaneous object
required by the current complete-wave route and proves all of its finite linear
algebra consequences.  It also constructs the finite metric normalization
canonically; it does not identify the conjugated matrices with the arithmetic
automorphic convolution operators.

The pinned Anthropic source now also includes a direct theorem over `ℚ` that
constructs an arithmetically genuine cusp realization with exact coefficients
from an explicit continuous cuspidal adelic Hecke eigenfunction.  It does not
construct that function from a Brandt packet; this is the remaining classical
Jacquet--Langlands crossing.

## Selected check

The dependency `AnthropicFLTTraceAdapter.olean` was first saved explicitly.
Then one serialized Lean process with two Lean threads checked and saved the
new module:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o .lake/build/lib/lean/RHClose/JacquetLanglandsAdelicLift.olean \
  -i .lake/build/lib/lean/RHClose/JacquetLanglandsAdelicLift.ilean \
  RHClose/JacquetLanglandsAdelicLift.lean
```

Result: exit code `0`.

After adding the module to the umbrella imports, the whole RHClose entry point
was also checked in one serialized process:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M12288 RHClose.lean
```

Result: exit code `0`.

The latest selected rerun saved its artifacts under `RHClose/verification`:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o RHClose/verification/September13JacquetLanglandsAdelicLift.olean \
  -i RHClose/verification/September13JacquetLanglandsAdelicLift.ilean \
  RHClose/JacquetLanglandsAdelicLift.lean
```

Result: exit code `0`.

All twenty-seven selected declarations printed exactly:

```text
[propext, Classical.choice, Quot.sound]
```

Declarations:

1. `eichlerNormalization_mul_denormalization`
2. `eichlerDenormalization_mul_normalization`
3. `canonicalNormalizedHeckeLift`
4. `canonicalNormalizedHeckeLift_adjoint`
5. `realHeckeMatrix_commute`
6. `canonicalNormalizedHeckeLift_commute`
7. `canonicalHeckeEnd`
8. `canonicalHeckeEnd_isSymmetric`
9. `canonicalHeckeEnd_pairwise_commute`
10. `canonicalHeckeEnd_jointEigenspaces_span`
11. `mem_canonicalHeckeEnd_jointEigenspace_iff`
12. `canonicalHeckeEnd_jointEigenspaces_directSum`
13. `NormalizedHeckeLift.adelicHecke_eq_conj`
14. `NormalizedHeckeLift.complete_intertwines`
15. `NormalizedHeckeLift.completeAdelic_eq_conj`
16. `NormalizedHeckeLift.trace_completeAdelic_sq`
17. `NormalizedHeckeLift.complete_wave_intertwines`
18. `NormalizedHeckeLift.complete_wave_petersson_eq_eichler`
19. `CutTraceMatch.toBrandtCutTraceWeld`
20. `CutTraceMatch.toBrandtCovarianceWeld`
21. `WardCutTraceMatch.toCutTraceMatch`
22. `CenteredHorizonCutTraceMatch.toCutTraceMatch`
23. `CenteredHorizonCutTraceMatch.toBrandtCutTraceWeld`
24. `CenteredHorizonCutTraceMatch.toBrandtCovarianceWeld`
25. `CanonicalCenteredCutTraceMatch.toCenteredHorizonCutTraceMatch`
26. `CanonicalCenteredCutTraceMatch.toBrandtCutTraceWeld`
27. `CanonicalCenteredCutTraceMatch.toBrandtCovarianceWeld`

No full Lake project or Gate build was run.  This establishes the exact finite
consequences of the simultaneous lift and constructs its finite metric
normalization from the positive Eichler weights.  Together with
`PhotonWardCentering`, its centered constructor now proves photon cancellation
from the identity-tooth adjustment instead of accepting it as a separate
field.  It does not identify the normalized class-set matrices with the
concrete automorphic convolution representation.  The finite normalized tower
is now proved to be a commuting symmetric family, exhausted by an internal
orthogonal direct sum of joint eigenspaces, and joint-packet membership is the
exact all-index Hecke eigenlaw.  What remains is to construct the adelic cusp
function for each non-photon packet, prove multiplicity/completeness, and
identify the remaining cuspidal trace with the FLT cut trace.  The covariance
and cofinal-limit seams remain as well; RH is not proved.
