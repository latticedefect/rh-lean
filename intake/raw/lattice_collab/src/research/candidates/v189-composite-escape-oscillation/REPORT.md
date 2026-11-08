# V189 actual composite ordered rotation amplitudes

Author verification: PASS; independent intended-object review is pending.
The single 264-line module independently defines the ordered real coefficient
and its positive-sign actual composite oscillation, and proves the exact
ambient product rule and sphere restrictions.

## Exact objects and quantifiers

For arbitrary real `b,i,j : VecR`, P and Q are the unchanged V180 orthonormal
composite and input polynomial evaluations. C is the unchanged V181 vector
with orientation `P*dQ-Q*dP`; phi is literally
`V179.physicalCompositePhase b i j (unweigh v)=(log Q-log P)/8`. E is the
unchanged accepted `V188.compositePhaseEscape b i j epsilon`. For every
ordered `r,s : Fin 8`, including diagonal pairs, the independent definitions are

```text
a_rs(v) = (v_r*E(v)_s - v_s*E(v)_r)/2
B_rs(v) = (a_rs(v):Complex) * exp(+I*t*phi(v)).
```

There is no additional cutoff in B. The coefficient's only regularization is
already inside E. No `r<s` restriction changes the ordered multiplicity or
literal half factor. The real time parameter is unrestricted, including zero
and negative values. None of these results assumes whole-profile nonmatch or
an almost-everywhere premise.

- Global `ContDiff Real infinity` for a holds for every real epsilon.
  Global smoothness for B holds for every epsilon>0 and every real t. Away
  from profile zeros this is scalar composition and product calculus; at
  profile zeros it uses local vanishing. No phase differentiability at a
  profile zero is asserted.
- Both a and B vanish on an ambient neighborhood of every C-zero point for
  epsilon>0. Explicit profile-zero corollaries apply V185's proved profile-zero
  law. Their full real Frechet derivatives are zero on both these strata;
  the equalities are equalities of continuous linear maps, not selected
  directional evaluations.
- On explicit Q(v)!=0 and P(v)!=0, for every ambient direction w,
  `DB(v)[w]=exp(+I*t*phi(v))*(Da(v)[w]+I*t*a(v)*L_v(w))`, with the literal
  unchanged V181 covector `L_v=(8*P(v)*Q(v))^-1 smul innerSL Real C(v)`.
  The derivative proof uses V181's actual phase `HasFDerivAt`, real-to-complex
  linear composition, exponential differentiation and the product rule. It
  retains regular stationary C=0. The formula itself holds for every real
  epsilon, strengthening the requested positive-epsilon scope.
- Eight sphere endpoints cover exact restrictions of a and B, equality to
  a times the original V177 outer integrand, the ambient product rule at
  y.val, and both local-zero and full-derivative-zero conclusions at either
  original sphere profile zero. The coefficient and B restrictions display
  the half factor and V188 scalar using the original
  `P(y)=sphereFieldNorm(returnMap n hn i j (outerMap m hm b y))` and
  `Q(y)=sphereFieldNorm y`; the B phase is exactly V179.compositePhase. The
  product rule retains the literal original-profile denominator and explicit
  nonzero P,Q hypotheses. All positive shells and ordered indices are universal.

The sphere statements retain physical k/12 through the unchanged physicalVec
supplier. ShellProfile.collisionMap_physical identifies the displayed literal
return-after-outer map with CollisionCore.collisionLinear. That definition
retains `(normSq i)^-1` and `(normSq b)^-1`, `R_j` after `R_i` after `A_b`,
and both outer b appearances. The zero-profile statements assert vanishing
in the full ambient neighborhood of y.val. No manifold derivative is claimed.

Frame sums, divergence, integration by parts, finite/uniform cost, oscillatory
decay, height/sign/reader estimates and RH remain outside this unit. The proved
actual-height connection is preserved. Uniform H-G transfer, independent
signed every-height control and exact RH implication remain three separate
open obligations.

## Verification and reproduction

The first affected-module compilation passed with no diagnostics. The final
fresh 14-target chain, including accepted V188 and the new module followed by
its defining-module audit, passed. All 24 defining-module constants (21 source
public, zero private, three generated) have transitive axioms drawn only from
propext, Classical.choice and Quot.sound. All 13 mathematical target logs
are empty; the audit log is the exhaustive constant/axiom inventory.

Reproduce with a fresh empty `.build/v189-*` destination:

```sh
python3 research/candidates/v189-composite-escape-oscillation/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v189-author-final
```

The offline pinned image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The checker verifies Lean 4.28.0 at commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, every locked dependency HEAD and
clean tracked dependency tree, all 251 unchanged upstream source/object/log
identities, all 25 immutable input pins, and accepted prerequisite release
membership including V188. The additional NEXT_TASK pin is historical
navigation and is deliberately excluded from compiler enforcement. V186 AE
is not a compiler or mathematical premise.

Audit.lean selects every constant by defining-module index, including private
and generated names outside the V189 namespace. Exact declaration-name
classification distinguishes 21 source public declarations from generated
constants; no namespace prefix is used to limit audit coverage. Permitted
transitive axioms are only propext, Classical.choice and Quot.sound. No
admission, unproved custom axiom, native shortcut or raised proof limit is used.

Evidence retains the exact build result, commands, target logs, complete
constant classification and axiom inventory. Compiled objects and iteration
artifacts remain ignored under .build/v189-author-*. Nonempty retained logs
end with exactly one newline; empty logs contain zero bytes.

## Handoff

The frozen candidate is for fresh independent nonauthor semantic review and
reproduction. Root owns release registration, minimal maps, focused commit and
verified normal push. The author starts no successor and changes no files
outside the assigned candidate directory and .build/v189-author-* paths.
