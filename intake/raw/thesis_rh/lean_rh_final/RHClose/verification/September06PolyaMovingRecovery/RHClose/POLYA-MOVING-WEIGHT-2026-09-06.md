# Moving Pólya prime weights — 2026-09-06

RH remains unproved. The fixed-compact-profile prime-sum and normalized-rate
limits are now accepted. They specialize existing PNT and Abel machinery;
these are not new proofs of PNT, Abel summation, or the change-of-variable theorem.

## Verified statement

Fix R>=0 and a real C1 profile F supported in [-R,R], with F(-R)=F(R)=0.
Write I_w=(floor(exp(w-R)),floor(exp(w+R))], as a finite set of naturals, and

```
M_R(F) = integral_(-R,R] exp(-v/2) F(v) dv
K_R(F) = integral_(-R,R] exp(-v/2) |F(v)/2+F'(v)| dv.
```

The accepted modules prove

```
S_w(F) = exp(-w/2) sum_{n in I_w} Lambda(n)/sqrt(n) F(w-log n)
S_w(F) -> M_R(F),
|S_w(F)-M_R(F)| <= C/(w-R)^2 K_R(F) for all w>=W,
```

for some C>0 and W>R. The implementation uses the equal positive-domain
weight exp(-log(x)/2), with the sqrt conversion proved in `PolyaMovingRate`.
The PNT estimate is discharged through the already audited uniform Abel bound.

The actual two-translate finite rate

```
q_R,F(w) = sum_{n in I_w} [Lambda(n)/sqrt(n)]
             [F(w-log n)+F(w+log n)] / [4 cosh(w/2)]
```

satisfies q_R,F(w)=S_w(F)/(2(1+exp(-w))) for w>R and therefore tends to
M_R(F)/2. The profile is fixed before w grows; the finite prime interval grows
with w. No fixed-finset limit has been substituted for a growing one.

## Module and verification record

- `PolyaMovingWeight`: 12 audited public declarations, including global C1 of
  the zero extension at x<=0, support, endpoints and the positive derivative.
- `PolyaMovingIntegral`: 3 declarations, applying the existing interval
  substitution theorem and specializing it to the two required integrands.
- `PolyaMovingPrime`: 5 declarations, including definitions, the quantitative
  estimate, and the actual finite-sum limit.
- `PolyaMovingRate`: 4 declarations, connecting actual prime coefficients and
  the two translates to the checked sum and its normalized limit.

All 24 declarations passed warning-free selected checks and an isolated
combined axiom audit, with only propext, Classical.choice and Quot.sound.
All 11 actual guarded MCP requests completed successfully: four complete
file diagnostics and seven theorem checks, with no Lean verification warnings.
The MCP process exited zero. Its Python transport printed an ignored
BaseSubprocessTransport event-loop-closed exception after the last successful
response; raw output is preserved and the final host check found no Lean or
Lake worker. This cleanup message is not being suppressed or confused with
a failed proof check.

All checks used 4096 MiB and two threads. There was one CLI owner at a time,
no CLI/MCP overlap, at most two MCP file workers, and no dependency/full Gate
build. The four Gate imports and 24 queries match the isolated audit. All
three Sol agents returned the compiler lane. Earlier failed attempts are
preserved separately from the successful receipts.

Acceptance: `verification/September06PolyaMoving.accepted-manifest.json`.
Recovery: `verification/September06PolyaMovingRecovery/manifest.json`.
Raw MCP: `verification/September06PolyaMoving.safe-mcp.json` and `.out`.
Combined audit: `verification/September06PolyaMovingAxioms.json` and `.out`.

## Reuse and the user's correction

The user asked us to carry on while avoiding reinvention of earlier work.
The reuse audit identifies the actual foundations:
`RiemannHypothesis/PNTCite.lean`, the active `PrimeNumberTheoremAnd` vendor,
Mathlib Abel summation, and Mathlib interval substitution. Searches did not
locate an older exact current moving-profile adapter. The two thin integral
corollaries and the PNT reexports remain described as specializations.
Audited declaration counts include definitions and adapters, not only
mathematically new results.

The closest historical precursor is July's `175b_weighted_absorb_room`:
it already compares the prime comb to the continuum density exp(u/2), using
an ordinary autocorrelation. The correction in `../proof.md:17422-17463`
identifies the low-end offset that invalidated the registered room test and
proposes 175c using partial summation against psi(t)-t. No 175c source or
receipt was found in the searched inventory. The next ledger entry also
corrects a separate overclaim: proving payment did not discharge the
RH-equivalent confinement hypothesis. Both corrections must survive reuse.
September's `255_levy_energy_identity` is the earlier translation-energy
precursor; the current weighted-jump identity supplies the ground-state
subtraction. These ingredients should be assembled rather than rediscovered.

The broader comparison experiments already exist under
`thesis_final/experiments/sage/ch14_number_theory`: `094_form_dictionary`,
`070b_positivity_transport`, and the 240 Ricci-gap receipt. Their actual saved
outputs and unresolved comparison steps should be reused. In particular,
094's saved graph-Gram/Weil mismatch is substantial; its printed success
interpretation is stronger than the recorded numbers. No broad historical
experiment was rerun in this pass.

Read the companion provenance records:

- `verification/September06MovingPrimeReuseAudit.md`.
- `verification/September06ExistingComparisonReuse.md`.
- `verification/September06PolyaMovingPrimeReview.md`.
- `verification/September06PolyaExteriorReview.md`.
- `verification/September06PolyaSharpThresholdAnalysis.md`.

The reuse-before-new-work rule is now explicit in `RHClose/AGENTS.md`.
Chapter 4 and the fifteen proof sources from the previous three accepted
swings retain their hashes; their recovery snapshots remain intact.

## Exact remaining work

For actual Pólya cutoffs, prove the adapter from compactPoleMoment to the
existing poleMoment and apply `poleMoment_cutoffPhi_tendsto`. The support
radius of cutoffPhi n is n+taperδ; 2n+2taperδ is the taper parameter, twice
the radius. Then the quantifier order is: choose a cutoff for epsilon, let w
grow, and choose a finite prime cutoff covering its moving support. The
resulting finite actual-Phi lower approximation approaching 1/8 remains to be
formalized. Full real-tsum rate statements require their own summability proof.

The independent research calculation gives a candidate exact continuum-form
identity on the even window domain:

```
L_0(f) + E_cont(f) = Var_nu(f)/8,
E_cont(f) = integral_{u>0} exp(u/2) weightedJump Phi f u du.
```

Its algebra was independently checked on paper; the full integral identity is
not a theorem of the accepted modules. Check the earlier form-comparison work
before assigning a fresh proof. If established, it would isolate the remaining
sign as primeEnergy-E_cont plus the nonnegative higher archimedean terms.
This is still a reformulation until a real signed-error comparison is proved.

The sharp all-window energy inequality remains open. Neither the prime-rate
limit, the unsigned PNT error, a finite graph gap, nor a positive sampled
matrix supplies that inequality. No packing/Hecke identification or RH-equivalent
comparison has been assumed.
