# V188 actual composite smooth escape

Author verification: PASS; independent intended-object review is pending. The single 143-line proof module defines the exact
composite escape field and proves its ambient phase directional identity.

## Exact objects and scope

For arbitrary real `b,i,j : VecR`, write P for the unchanged evaluation of
`V180.orthonormalCompositePolynomial b i j`, Q for the unchanged evaluation
of `V180.orthonormalInputPolynomial`, and C for the unchanged
`V181.compositeCrossGradientVector b i j`. V181 defines the orientation
`C=P*dQ-Q*dP` and identifies the actual phase
`V179.physicalCompositePhase b i j (unweigh v)` with `(log Q-log P)/8`.

The independent definition `compositePhaseEscape` is literally

```text
E_epsilon(v) = (8*P(v)*Q(v)/epsilon^2
  * phaseScalarQuotient(V187.compositeGradientRatio b i j epsilon v)) • C(v).
```

V187's ratio and cutoff are reused unchanged, with no duplicate definition.
The scalar quotient is the existing total function `phaseScalarCutoff(u)/u`.

- `compositePhaseEscape_contDiff` proves global real smoothness for every real
  epsilon, a strengthening of the requested positive-epsilon scope.
- `compositePhaseEscape_inner_radial` proves `inner_R(v,E(v))=0` for all real
  parameters, scales and points, using V185's exact Euler cancellation.
- `compositePhaseEscape_zero_of_cutoff_zero` proves cutoff zero implies field
  zero. `compositePhaseEscape_eventually_zero` proves local vanishing near C=0
  for every epsilon>0. The profile-zero corollary uses V185 to derive C=0;
  V187 supplies local vanishing of the unchanged cutoff there as well.
- `compositePhaseDifferential_escape` proves the exact represented covector
  `((8*P*Q)^-1 • innerSL_R C)(E)=V187.compositePhaseCutoff` on explicit
  `Q!=0,P!=0`, with epsilon>0. Its algebra uses the generic scalar quotient
  identity and the actual composite field. `physicalCompositePhase_fderiv_escape`
  then applies V181's actual `HasFDerivAt` result to obtain `Dphi(E)=cutoff`.
  Neither theorem assumes C!=0: regular stationary points are included.
- The four sphere theorems specialize to every positive actual n,m and every
  ordered b,i,j. The field restriction, radial identity and represented
  covector explicitly display
  `P(y)=sphereFieldNorm(returnMap n hn i j (outerMap m hm b y))` and
  `Q(y)=sphereFieldNorm y`. The fderiv theorem has these exact nonzero-profile
  premises. The phase is the same ambient physical phase whose sphere
  restriction is already proved by V181, with physical k/12, both b appearances,
  both inverse norms, literal R_j after R_i after A_b, and the same log sign.

No nonmatch or almost-everywhere premise is used. No differentiability at a
profile zero is asserted. The radial statement is ambient orthogonality;
no manifold derivative is asserted. This real field unit has no height parameter.
Coordinate amplitudes, exponential derivatives, frame sums, integration by parts,
cost bounds, oscillatory decay, height/sign/reader estimates and RH remain
outside the unit. The actual-height connection is preserved, and uniform H-G
transfer, independent signed every-height control and exact RH implication
remain separate and open.

## Verification and reproduction

The first affected-module compilation passed with an empty diagnostic log.
The final evidence records a fresh default-limit PASS for 13 targets through
V187 and this module, followed by an exhaustive defining-module axiom audit.
It covers 22 constants: 12 source public, zero source private, and
10 generated. All transitive axioms are drawn from propext,
Classical.choice and Quot.sound; the proof module emits no diagnostics.
The audit selects constants by their defining module index, including any
private or generated names outside the namespace; it is not a source-name list.

Reproduce with a fresh empty `.build/v188-*` destination:

```sh
python3 research/candidates/v188-composite-phase-escape/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v188-author-final
```

The offline pinned image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The checker verifies Lean 4.28.0 at commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, every locked dependency HEAD and
clean tracked dependency tree, all 251 unchanged upstream source/object/log
identities, all 22 immutable input pins, and accepted prerequisite release
membership including V187. The additional NEXT_TASK pin is historical navigation
and deliberately excluded from compiler enforcement. No V186 AE input is used.

`evidence/BUILD_RESULT.json`, `COMMANDS.json`, `DECLARATIONS.json`, `Audit.log`
and the target logs retain the decisive evidence. Compiled objects and iteration
artifacts remain in ignored `.build` paths. All retained logs have exactly one
EOF newline when nonempty, and no bytes when empty. No admission, custom axiom,
native proof shortcut or raised limit is used.

## Handoff

Freeze source, checker and evidence before fresh independent review. Root owns
release registration, minimal maps, the focused commit and verified normal push.
The author starts no successor and makes no changes outside the assigned
candidate directory and `.build/v188-author-*` paths.
