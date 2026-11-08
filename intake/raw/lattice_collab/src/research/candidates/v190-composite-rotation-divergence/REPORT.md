# V190 actual composite rotation frame and divergence candidate

Status: `lean_candidate`, awaiting fresh independent intended-object review.
One new mathematical module, `CompositeRotationDivergence.lean`, imports the
unchanged accepted `CompositeEscapeOscillation` and verified `RotationFrame`.
No prior source, release or checker was edited.

## Intended objects and exact scope

For arbitrary real composite parameters `b i j : VecR`, let `P,Q` be the
unchanged V180 composite/input polynomials in orthonormal coordinates, `C`
the V181 oriented vector, `E` the V188 escape, and `a_rs,B_rs` the V189
coefficient and oscillatory amplitude. The actual phase is exactly
`V179.physicalCompositePhase b i j (unweigh v)`, with positive `+I*t` sign.
Every sum is over all ordered `r,s : Fin 8`, including the diagonal.
The V189 coefficient remains `(v_r E_s - v_s E_r)/2`.

The eleven public declarations supply:

- `compositeEscapeRotationCoefficient_frame`: on every `ClockSphere` point,
  the ordered sum `sum a_rs • X_rs = E`, for every real epsilon. The literal
  half cancels the accepted full ordered frame factor two.
- `compositeEscapeRotationCoefficient_phase`: for epsilon positive and
  explicit `P(y) != 0`, `Q(y) != 0`, the sum of `a_rs * L_y(X_rs)` equals
  the unchanged V187 cutoff, where the statement displays
  `L_y = (8 * P(y) * Q(y))^-1 • innerSL C(y)`.
  `compositeEscapeRotationCoefficient_fderiv_phase` states the same sum for
  the actual ambient phase derivative. Neither excludes stationary `C=0`.
- `compositeEscapeDivergence`: independently defines the real function
  `D(v) = sum (fderiv Real a_rs v)(X_rs(v))`, without using the desired
  oscillatory identity as a definition. `compositeEscapeDivergence_continuous`
  proves ambient continuity for every real epsilon and arbitrary parameters.
- `compositeEscape_divergence_identity`: for every epsilon positive, every
  real `t` (including zero and negative), and every sphere point,
  `sum tangentDeriv r s B_rs = exp(+I*t*actualphi) * D + I*t*localized`.
  It has no profile-nonzero, nonmatch, almost-everywhere or nonzero-`C` premise.
- Five positive-shell endpoints: frame restriction with original profiles,
  covector contraction with literal original sphere `P,Q` denominator and
  explicit nonzero profile hypotheses, actual ambient phase derivative sum,
  divergence with `V179.compositePhase`, and divergence with the unchanged
  `V177.outerIntegrand`.

The sphere restrictions retain `physicalVec` and thus physical `k/12`, both
outer `b` appearances, both inverse norms and literal return-after-outer
`R_j` after `R_i` after `A_b` order. The phase/cutoff/amplitude definitions
are reused rather than modified. The sphere statements restrict ambient
functions/derivatives; they do not assert manifold differentiability.

## Proof suppliers and zero strata

The frame proof uses `coordinateTangent_frame_sphere` and V188 radial
orthogonality. Applying the exact covector to that frame and then V188
`compositePhaseDifferential_escape` proves the phase sum. V181's actual
`physicalCompositePhase_hasFDerivAt_inner` supplies the derivative variant.
V189 coefficient smoothness and continuous coordinate tangents prove
continuity of the independently defined finite sum.

The nonzero-profile divergence branch sums V189's exact product rule and
uses the proved coefficient-phase sum. At either profile zero, V185 gives
`C=0`, V187 gives zero cutoff, and the accepted V189 full ambient derivatives
of both `a` and `B` are zero. The proof does not differentiate total-log phase
at profile zeros. No new localization factor is introduced.

## Validation and frozen evidence

The affected-module check passed first after two local simplification
normalizations; its final log is empty. Full diagnostics and exact iteration
commands are retained. The fresh combined command is:

```sh
python3 research/candidates/v190-composite-rotation-divergence/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v190-author-final
```

It passes all 15 fresh targets: the unchanged 13-module V177-through-V189
chain, the new module and its audit. The checker verifies all 251 available
upstream source/object/log identities and 27 compiler input pins. The
28th packet entry is historical navigation excluded from compiler inputs.
`RotationFrame` is among the verified upstream modules. Frozen V189 source
and release membership are explicitly checked and rebuilt as a prerequisite.
All 13 prior-module source/object/log triples match the accepted V189 author
build. The affected new-module object matches the fresh combined object.

The offline Docker image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
Lean is 4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, with
unchanged default proof limits and pinned dependency HEADs. The audit selects
every constant by defining-module index, including any private, generated
or prior-namespace-owned names. All 13 constants (11 public, zero private,
two generated) use only `propext`, `Classical.choice`, `Quot.sound`.
No admission, custom unproved axiom, native proof shortcut or raised limit
occurs in the new source.

`evidence/BUILD_RESULT.json` contains full commands, environment, hashes,
upstream records and transitive axioms; `COMMANDS.json`, all module logs,
`DECLARATIONS.json`, `PRESERVATION.json` and `FREEZE.json` retain the exact
candidate evidence. The final source SHA256 is
`2bede5f9c5208dd69831969146e6c90665e7a503ac3c358e81bdcc3face13a34`.
The full build record SHA256 is
`4cf6acb29dfa7d2b15edfab9d1d5d0dd81c51370b42f1b12947d52c4f4ffcad4`.

## Boundary and handoff

This unit supplies pointwise identities and ambient continuity only.
Integration, integration by parts, finite/uniform cost, oscillatory decay,
quantitative height control, independent signed control and an RH conclusion
are outside its scope. The already proved actual-height connection remains
intact. Uniform H-G transfer, an independent signed every-height bound and
the exact RH implication remain three distinct open duties.

No author or build job remains live. Next: a fresh nonauthor independently
reviews the frozen intended objects and reproduces the build/audit. Root
handles any accepted release, registration and focused commit/verified push.
No successor research unit has started.
