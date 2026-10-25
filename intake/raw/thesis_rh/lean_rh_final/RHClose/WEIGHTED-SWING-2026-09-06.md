# Weighted ground-state swing — 2026-09-06

**Continuation:** The pole limit, actual infinite weighted-energy identity, and compact quotient domain have since passed selected Lean and complete axiom checks. See [POLYA-ENERGY-LIMIT-2026-09-06.md](POLYA-ENERGY-LIMIT-2026-09-06.md) for current verification status and the exact remaining gap. Earlier next-step lists below retain their historical scope.

RH is not proved. The compact weighted identity below is proved; its noncompact
Pólya specialization and the sharp entropy/Poincaré bound remain separate tasks.

## Accepted compact identity

For `IsWindow x phi`, `1 < x`, and any smooth even real `f`, put

```
J_phi(f,u) = integral_w phi(w) phi(w+u) (f(w)-f(w+u))^2,
D_arch = sum_{k>=0} integral_{u>0} exp(-(2k+1/2)u) J_phi(f,u) du,
D_prime,x = sum_{1<=n<=floor(x)} Lambda(n)/sqrt(n) J_phi(f,log n).
```

`WeightedJumpIdentity.lean` proves the translated-correlation identity,
including its integrability from compact support. `WeightedWeilIdentity.lean`
then proves

```
W_x(phi*f) = D_arch + D_prime,x
  + 2 M(phi*f)^2 - 2 M(phi) M(phi*f^2)
  + B_x(phi, phi*f^2).
```

Here `M` and `B_x` are the project's actual `poleMoment` and
`PairGram.weilFormBilinear`. The theorem assumes neither a null-vector equation
nor positivity of `phi`. Nonnegative `phi` separately makes the two weighted
energies nonnegative. The latter fact alone does not control the pole correction.

The archimedean series is proved summable: each term is the difference of the
quadratic and bilinear Lévy terms, and both original series are proved summable.
The diagonal mass cancels before summing. The identity retains the mixed
remainder, rather than silently setting it to zero.

Verification: 5 public declarations in the small module, 12 in the full module;
all 17 have complete axiom reports containing only `propext`, `Classical.choice`,
and `Quot.sound`. The small module passes direct cached Lean at 4096 MiB. The
existing `LevyBilinear` import alone exceeds 4096 MiB, so the full module and
combined axiom audit pass at the documented isolated 6144 MiB cap. Actual guarded
Lean MCP returned complete diagnostics for both modules and verified the
translated identity, series summability, and final Weil identity. All five MCP
requests passed and its process exited successfully. No dependency builds or
concurrent CLI/MCP processes were used.

Receipts:

- `verification/September06WeightedJumpIdentity.cli.json`
- `verification/September06WeightedWeilIdentity.attempt1.json`
- `verification/September06WeightedGroundStateAxioms.json`
- `verification/September06WeightedGroundState.safe-mcp.json`
- `verification/September06WeightedWeilReview.md` (independent Sol review)

## The actual mixed cutoff limit

Three companion modules complete this analytic step:

- `MixedMellinControl.lean` proves absolute summability of the single Mellin
  transform of every compact window with zero multiplicities, then a quantitative
  bound on the mixed zero form from a uniform bound on its other Mellin factor.
- `MixedWeilBridge.lean` proves equality of the compact bilinear Weil form and
  the bilinear zero-side form by polarizing three summable square sequences.
- `PolyaMixedCutoff.lean` uses the explicit `taper (2*n+2*taperδ)` and proves
  that the actual mixed Weil remainder tends to zero against every fixed window.

The cutoff is exactly one on `[-n,n]`. Endpoint Mellin integrability of `Phi`
provides the fixed integrable envelope

```
|Phi(w)| * (exp(-w/2) + exp(w/2)).
```

The first dominated convergence argument sends each cutoff Mellin transform to
`Mellin(Phi,rho)=0` at every xi zero. The second argument passes through the
mixed zero sum using the summable bound `C*divisor(rho)*norm(Mellin(h,rho))`.
All decay in the zero variable comes from the fixed compact companion `h`.
No uniform cutoff-derivative bound, RH, or Weil positivity is assumed.

The final statement uses the common window level `max x (cutoffLevel n)`:

```
B_max(x,x_n)(Phi*chi_n, h) -> 0      for each fixed IsWindow x h.
```

This is a genuine limit theorem for the project's actual kernel and forms.
It is not a statement about an arbitrary hypothetical null vector. The proof
uses two dominated-convergence arguments; the quantitative tail-error variant
in the audit is a separate possible route, not the implementation chosen here.

All companion selected-file Lean checks are warning-free at the documented
6144 MiB cap. All 31 public declarations across the five modules have complete
standard-only axiom reports. All 13 actual guarded MCP requests across the two
sessions passed, including the final cutoff theorem. The exact five added Gate
imports and 31 axiom queries match the compiled isolated audit file; the full
Gate was not run. No Lean processes remained after verification. Acceptance
inventory: `verification/September06WeightedCutoff.accepted-manifest.json`. Independent mathematical reviews are saved in
`verification/September06WeightedCutoffAudit.md` and
`verification/September06PolyaMixedCutoffReview.md`.

## Exact next attack

1. Fix compact smooth even `f`. Once its support lies in the flat core,
   `phi_n*f=Phi*f` and `phi_n*f^2=Phi*f^2` stabilize. The latter is precisely the
   fixed companion needed by the proved mixed-remainder limit.
2. Prove the pole moment limit and package `M(Phi)=1/4` from the existing
   transform identity. Combine these with the compact identity to obtain
   convergence of the already-cancelled total weighted energy.
3. Identify that limit with the displayed infinite weighted prime and Lévy
   energies. The explicit cutoffs are monotone because
   `Real.smoothTransition.monotone` is proved in Mathlib; nonnegativity of `Phi`
   and monotone convergence offer a direct path. The needed finiteness and
   interchange statements have not been proved in this swing. Never split out
   the divergent raw prime diagonal mass before cancellation.
4. Prove `D_Phi(f) >= (1/8) Var_nu(f)` on the required even form domain, where
   `dnu=4*cosh(w/2)*Phi(w)dw`. This is the sharp entropy/Poincaré question that
   remains after the identity. A finite trial-space Rayleigh quotient is an
   upper bound on the global infimum, not a proof of this lower bound.

For an arbitrary target window `g`, the choice `f=g/Phi` additionally needs the
smooth compact-domain justification. Global positivity follows on paper from
`RealRootedClosed.phi_pos_of_nonneg` and Pólya evenness, but that quotient/domain
bridge is not yet packaged here. These are explicit remaining suppliers; RH
has not been closed.
