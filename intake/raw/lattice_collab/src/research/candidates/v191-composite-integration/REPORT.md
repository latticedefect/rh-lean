# V191 actual composite sphere integration and finite derivative cost

Status: `lean_candidate`, awaiting independent intended-object review.
One new mathematical module, `CompositeIntegration.lean`, imports accepted
`CompositeRotationDivergence`. Prior sources and releases are unchanged.

## Exact scope

For arbitrary real composite parameters `b i j : VecR`, every `epsilon > 0`
and every real `t`, both the unchanged localized oscillation and
`exp(+I*t*physicalCompositePhase) * D` are integrable on the original
`ClockSphere` with `sphereMeasure`. Here `D` is the independently defined V190
full ordered rotation divergence. The weighted integrability proof writes
the integrand as `S - I*t*localized`, using the pointwise V190 identity and
the V189 smooth rotation amplitudes. It includes profile zeros without
assuming global regularity of the total-log phase.

The generic integral identity is `integral(exp(+I*t*phi)*D) +
I*t*integral(localized) = 0`. Every ordered `r,s : Fin 8` is integrated,
including diagonal pairs, using `RotationFrame.integral_tangentDeriv_eq_zero`.
The accepted literal-half coefficient is unchanged. The physical endpoint
is exactly

```
I*t*V187.localizedCompositeCorrelation n hn m hm b i j epsilon t
  = - integral exp(+I*t*V179.compositePhase n hn m hm b i j y)
      * V190.compositeEscapeDivergence (physicalVec b) (physicalVec i)
          (physicalVec j) epsilon y.val.
```

All positive shells, ordered triples and real times are retained. Reusing
V179's physical/sphere equality preserves original `k/12`, both appearances
of `b`, both inverse norms, and literal `R_j` after `R_i` after `A_b` order.
No nonmatch, profile-nonzero or almost-everywhere premise is added.

`compositeEscapeCost b i j epsilon` is independently defined as the real
integral of `abs(D)` on that same sphere. The absolute divergence is explicitly
proved integrable, and the cost nonnegative, for all real parameters and every
real epsilon, including nonpositive epsilon. Thus this is finite derivative
cost, not merely a totalized integral definition.

For actual shells and positive epsilon, the integral identity yields
`abs(t) * norm(localizedCompositeCorrelation) <= cost` for every real `t`,
including zero. For `t != 0`, the original V177 outer correlation satisfies
the all-triple bound

```
norm(outerCorrelation) <= sphereMeasure.real {y | norm(C(y)) <= 2*epsilon}
                          + cost / abs(t).
```

The last theorem reuses V187's one absolute `K > 0`, outside all shell,
triple, epsilon and time quantifiers, to replace only the localization error
by `K * (m^8*n^8*(2*epsilon))^(1/3840)`. Its independent hypothesis is
`not V158.outerProfileMatch`, the original whole-sphere relation. The
derivative cost has no uniform estimate here.

## Verification

The affected module passed first, before the fresh combined check:

```sh
python3 research/candidates/v191-composite-integration/check.py --docker --upstream .build/source-rebuild-final-2026-10-31 --output .build/v191-author-final
```

The combined check passes. `evidence/BUILD_RESULT.json` records the fresh 16-target chain,
251 upstream source/object/log identities and 30 compiler input pins. The
31st packet entry is historical navigation excluded from compiler enforcement.
V190 is a frozen, release-verified and freshly compiled prerequisite. The
defining-module audit covers every owned constant in any namespace, including
private/generated names. Its 11 constants comprise 10 public declarations and
one generated older-namespace constant,
`V187.localizedCompositeCorrelation.congr_simp`; there are no private constants.
Exact inventory and axiom sets are recorded in `evidence/DECLARATIONS.json`.
Only `propext`, `Classical.choice`, `Quot.sound` occur. All 14 prerequisite
source/object/log triples match the accepted V190 build, and the affected
module object matches the fresh combined object. No admissions, native shortcuts,
custom axioms or raised limits
are used. Exact commands, final logs, meaningful diagnostics and preservation
checks are retained. The offline image, Lean 4.28.0 and dependency revisions
are recorded in the build result. `FREEZE.json` identifies all author artifacts.

## Remaining obligations

Independent intended-object review and root release integration remain.
No uniform composite cost estimate, epsilon optimization, shell sum, decay
rate for the original correlation, or height-transfer conclusion is proved.
The already proved actual-height connection is preserved. Uniform actual
H-G transfer, independent signed every-height control and the exact RH
implication remain three distinct open obligations. No successor is launched.
