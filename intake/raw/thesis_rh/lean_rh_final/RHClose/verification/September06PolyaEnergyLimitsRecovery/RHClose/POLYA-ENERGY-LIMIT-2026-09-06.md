# Pólya energy limit — continuation checkpoint, 2026-09-06

RH remains unproved. Six additive modules now remove the analytic cutoff
obligations and justify the quotient window domain in the weighted-energy
route. They do not assume or establish the sharp gap.

## Verified selected-file results

`PolyaCutoffMoments.lean` has five public declarations: the exact
`poleMoment Phi = 1/4`, convergence of the cutoff pole moments to `1/4`, and
eventual exactness of the cutoff on fixed compactly supported factors and
their squared companions.

`PolyaWeightedJumpLimit.lean` has seven public declarations: integrability of
the full jump integrand for each fixed shift and continuous compactly supported
factor, monotonicity and nonnegativity of the cutoff weights and jumps, and
convergence to the full Pólya jump at each fixed shift. The proof uses the
existing `PhiPositivity.phiNonneg_holds`, not a new sign assumption.

`PolyaWeightedEnergyLimit.lean` has seven public declarations. For `1 < x`
and `IsWindow x f`, put

```
D_n = weightedLevyEnergy (cutoffPhi n) f
    + weightedPrimeEnergy (max x (cutoffLevel n)) (cutoffPhi n) f.
M(g) = poleMoment g.
```

The checked limit is

```
D_n → weilForm x (Phi*f) - 2*M(Phi*f)^2 + (1/2)*M(Phi*f^2).
```

Each `D_n` is nonnegative, so the limit is nonnegative. Equivalently,

```
2*M(Phi*f)^2 - (1/2)*M(Phi*f^2) ≤ weilForm x (Phi*f).
```

The right correction can be negative. This is not positivity of the Weil
form. The limit theorem uses the actual mixed-remainder convergence proved
in the previous swing, exact compact-factor stabilization, and the pole
moment limit. It does not split out a divergent prime diagonal mass.

All 19 declarations have warning-free selected-file checks and complete
axiom reports containing only `propext`, `Classical.choice`, and `Quot.sound`.
The first actual guarded MCP audit completed successfully: all ten requests
returned complete diagnostics or standard-only theorem axioms, with no
warnings. Its receipt prefix is
`verification/September06PolyaEnergyLimitsInitial`. The session exited zero
and the subsequent host Lean process check was empty.

## Infinite-energy identification and complete window coverage

`PolyaLevyEnergyLimit.lean` proves integrability in the shift variable of
every full exponential component by Fatou, using the finite scalar cutoff
bound. It then proves the component cutoff limits, full-series summability,
and convergence of the summed Lévy energy. Seven public declarations passed.

`PolyaPrimeEnergyLimit.lean` bounds every fixed finite collection of full
prime terms by the scalar energy limit. This proves summability; an indicator
sequence and Tannery's theorem remove the moving prime cutoff. Six public
declarations passed.

`PolyaWeightedIdentity.lean` combines these results. With

```
D_Phi(f) = fullWeightedLevyEnergy f + fullWeightedPrimeEnergy f
V_Phi(f) = 4*M(Phi*f^2) - 16*M(Phi*f)^2,
```

the actual infinite identity, for `1 < x` and `IsWindow x f`, is

```
weilForm x (Phi*f) = D_Phi(f) - (1/8)*V_Phi(f).
```

No finiteness assumption appears: both series and the relevant integrals
were proved finite before the final assembly. Strict positivity of Phi is
proved from the existing positive-series theorem and evenness. Consequently
`g/Phi` is a smooth even window whenever `g` is, and `Phi*(g/Phi)=g` exactly.

The final theorem `polyaGap_iff_rh` proves

```
(∀ x > 1, ∀ f with IsWindow x f, (1/8)*V_Phi(f) ≤ D_Phi(f)) ↔ RH.
```

The RH target is the project's explicit proposition that every zeta zero
in the open critical strip has real part `1/2`. This is an exact
reformulation, not a proof of its left side or a reduction that removes cases.
All eleven assembly declarations passed with standard-only axioms.

All six modules (43 public declarations) now have warning-free serialized
selected-file checks. The combined isolated Gate audit also passed: all 43
complete axiom reports contain only the standard three axioms. Its exact
six imports and 43 queries were added to Gate; the full Gate/project was not
built. Both actual guarded MCP sessions completed successfully: 20 requests,
including full diagnostics for all six modules and verification of the final
identity, quotient window, and RH equivalence. All responses were complete,
warning-free, and matched the current source hashes. Both sessions exited
zero. The final host process check was empty and both Sol agents returned
their compiler lanes; no proof process is left running.

The acceptance inventory is
`verification/September06PolyaEnergyLimits.accepted-manifest.json`.
The source/receipt recovery copy is
`verification/September06PolyaEnergyLimitsRecovery/`.
The independent review is
`verification/September06PolyaWeightedIdentityReview.md`.

All checks were serialized using cached dependencies and two Lean threads.
The existing heavy-import exception capped each process at 6144 MiB. CLI
and MCP never overlapped; the guarded MCP allowed at most one normal file
worker and one serial scratch worker. No project build or dependency
regeneration was invoked. Failed attempts remain separately preserved.

## Mathematical boundary

The substantive remaining inequality is the sharp
`D_Phi(f) >= (1/8)*V_Phi(f)` on the even window domain. The intended
probabilistic notation is `V_Phi(f) = Var_nu(f)`, with
`dnu = 4*cosh(w/2)*Phi(w) dw`. Normalization and variance-under-that-measure
statements have not been packaged as Lean probability theorems in this swing;
the checked RH equivalence uses the explicit polynomial correction above and
does not need that interpretation. The compact quotient domain is now proved.

The identity and convergence estimates alone do not supply this bound. In
particular, nonnegativity of the jump energy is weaker than the required gap,
and a finite trial-space Rayleigh quotient supplies an upper bound on an
infimum, not the needed lower bound. The physical interpretation remains a
research guide, not a formal assumption.

Chapter 4 is unchanged. Earlier proofs and recovery snapshots are preserved.

## Reuse audit: entropy and Ricci-flow material

Read `GraphRelativeEntropy.lean` and `EvolvingBrandtEntropy.lean` again after
searching the sibling namespaces and thesis material for spectral gaps,
Poincaré inequalities, log-Sobolev estimates, curvature, and variance.

The checked finite-graph tools give exact reverse-relative-entropy
dissipation for positive densities with detailed balance. The evolving-rate
version permits every symmetric nonnegative edge multiplier. It proves
mass conservation and dissipation; it does not establish a uniform decay
rate. For example, multiplying all rates by a positive scalar preserves
those hypotheses and scales the dissipation by that scalar. Hence the
qualitative hypotheses alone cannot imply a prescribed positive gap.

The useful next transfer must match both the stationary measure and the
quadratic energy to the Pólya form and preserve a quantitative constant.
The existing finite Brandt gap, a Ricci-flow interpretation, or prime labels
alone do not provide that transfer. This audit does not reject those paths;
it specifies the missing mathematical statement.
