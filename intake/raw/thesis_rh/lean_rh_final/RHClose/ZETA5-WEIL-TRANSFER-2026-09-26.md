# Direct Lean test: the ζ(5) weight in the complete Weil form

2026-09-26. Tom Blackburn requested a direct Lean test of the ζ(5)
moment construction against Weil positivity. No numerical experiment was
run for this test. The work reuses the existing RHClose and SpherePacking
analytic lemmas rather than introducing a new closing framework.

## What the transfer proves

Write the exact weight from the pinned mo271/Zeta5 `Apery/Weight.lean` as

\[
w(y)=\frac{(2\pi)^4y^5}{12}
\sum_{m\ge1}m^4e^{-2\pi m y},\qquad y>0.
\]

`Zeta5LevyKernel.weight` uses this series literally. Its positivity and
series summability are adapted from the external source at commit
`f19a1960609f7d38e7b63fd2acb05e6f60a7b741`, with narrow cached imports for
Lean 4.28. This is not an import of the external irrationality theorem.

For every a>0, Lean proves the new transfer identity

\[
T(a):=\int_0^\infty\frac{2t^3}{(t+a)^5}w(t+a)\,dt
=\frac1{e^{2\pi a}-1}.
\]

The mechanism is explicit: the Gamma integral
\(\int_0^\infty t^3e^{-bt}dt=6/b^4\) cancels the fourth power of m
in the weight. Summing the remaining exponentials gives the geometric
series. Each term is integrable, and the sum of its integral norms is
proved finite before interchanging the sum and integral.

Consequently, at every positive translation u,

\[
K(u):=\frac{e^{-u/2}}{1-e^{-2u}}
=e^{3u/2}T(u/\pi).
\]

This is the existing `candidateKernel`, whose identification with the
Lévy exponential series was already proved in
`verification/September21LevyKernelSeries.lean`. It is the full kernel,
not a finite expansion or a special-frequency equality.

## The actual Weil form, with all terms retained

For an admissible window g, put
\(D_g(u)=\int g(w)^2dw-A_g(u)\). The existing autocorrelation theorem
proves D_g(u)≥0. `Zeta5WeilTransfer` proves

\[
E_5(g):=\int_0^\infty 2e^{3u/2}T(u/\pi)D_g(u)\,du
=E_{\mathrm{L\acute evy}}(g)\ge0.
\]

This uses `LevyFloor.integrable_levy_integrand` and
`LevyFloor.summable_levyTerm`, which reuse the existing `LevyBilinear`
analysis. The sum of integral norms justifies passing from the full
exponential series to K inside the window-energy integral. No window,
prime power, or translation tail is dropped.

The resulting checked theorem `weilForm_eq_zeta5_weight` is

\[
W_x(g)=2M_0(g)^2+E_5(g)+k(0)\|g\|_2^2
-2\operatorname{primeComb}_x(g).
\]

This is an exact representation of the complete existing Weil form.
The prime comb and the constant archimedean contribution remain explicit.
It is not a claim that the entire expression has been represented as one
nonnegative square.

## The direct closing attempt

A separate, isolated Lean test requested `StabilityHypothesis`, rewrote
the exact complete form above, supplied `weightEnergy_nonneg` and the
pole-square positivity, and tried `linarith`. It did not close. The
reported state is the possible negativity of

\[
2M_0(g)^2+E_5(g)+k(0)\|g\|_2^2
-2\operatorname{primeComb}_x(g).
\]

Thus this test supplies a complete kernel/energy identity, but no new
bound paying for the remaining terms. A failed tactic is not a theorem
that another argument cannot work. The exact source and compiler output
are saved as `ClosingAttempt.lean.txt` and `ClosingAttempt.log` under
`verification/September26Zeta5Weil/`. The failing example was compiled
from a temporary directory with no `.olean` output and is not imported
by any accepted module. It is not an admitted RH theorem.

The external proof's determinant integrality and quantitative small-value
estimates have not been transferred. Those are additional content beyond
the positive weight itself. The new identities use neither irrationality
of ζ(5) nor the authorized `Zeta5Input` proof hole.

## Follow-up: the other existing pieces, tested together

After Tom pointed out that the other pieces already exist, a broader
verification-only file `ExistingPieces.lean` was compiled successfully.
The earlier two-inequality tactic failure was not a test of this full
collection and must not be read as evidence that the suppliers are absent.

`all_pieces_agree` proves, at every admissible width and window, that the
new ζ(5) expression for W(Φf) equals the existing full weighted Lévy energy
plus the reconstructed golden prime energy minus the integrated four-Weyl
channel norm. It uses the actual mixed-term cancellation and pole
normalization through `PolyaWeightedIdentity`, the full prime-energy
identity through `GoldenPrimeEnergy`, and the integrated Weyl norm through
`GoldenWeylVarianceDensity`. No extra matching hypothesis is introduced.

`existing_band_closes_zeta5_form` and `existing_band_pays_weyl_norm` then
apply `TheSwing.exists_stability_region_unconditional`. They prove the
complete sign and the energy/Weyl-norm comparison in the already proved
small-window band. This is composition of existing results, not an
extension of the width range; the base supplier chooses a threshold ≤2.

All three checks, plus fresh axiom prints for `poleMoment_Phi` and the
weighted Weil identity, use only the standard trio. The separate
`existing_pieces_manifest.json` records the source hash and exact audit.

The global suppliers inspected retain additional requirements:
`GoldenWindowAdapter.ofEnergyBlocks` requires `henergy` and `hnorm` for
the same finite Hecke lift; the Petersson target requires its trace and
support hypotheses and the quantitative `PeterssonDominance` bound.
The ζ(5) kernel identity is an equality of analytic integrals, so it does
not by itself fill those finite-lift or dominance fields. This records the
types checked, not a claim that every possible supplier in the repository
has been exhausted.

## Verification and reuse

The two modules pass direct cached Lean 4.28 checks. The kernel file uses
4096 MiB; the Weil continuation and combined audit use the existing
serialized 6144 MiB lane. No Lake/project build, dependency regeneration,
MCP compiler overlap, toolchain installation, or numerical probe was run.
The kernel build has one harmless tactic-style linter warning.

The independent `Axioms.lean` imports the complete transfer and requests
every public declaration. Its manifest records source hashes, exact axiom
sets, and successful selected-check receipts separately from the failed
closing attempt.

The source search covered moment representation, Stieltjes/Gram integrals,
cubic exponential integrals, and iterated derivatives across SpherePacking,
Mathlib, ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd and RHClose.
The concrete reused reductions are
`SpherePacking.ForMathlib.integrableOn_pow_mul_exp_neg_mul_Ioi`,
`Real.integral_rpow_mul_exp_neg_mul_Ioi`,
`integral_tsum_of_summable_integral_norm`,
`September21LevyKernelSeries.tsum_levy_weight`, and
`ArchDominance.weilForm_eq_levy_form`.
