# Independent review of the clock-transport branch

Reviewer: norm-transfer agent, 2026-10-29. Reviewed the sibling
clock-transport/TRANSPORT.md; did not author that construction.

**Pass at its stated scope.** The following were checked independently:

- The three relative half-trace inequalities follow by AM–GM within the two
  pairs of positive conjugates. All B_D are positive, so every logarithm is
  defined.
- The original PB-basis expansion independently supplies the coefficient
  grids. Thus the branch gaps are exactly 1/(8n²), 1/(12n²), 1/(24n²) in
  the radius-log convention; the total gap 1/(24n²) follows.
- For w_k=k+sqrt2+i(k-1-sqrt2), the exact modulus is
  (2k²-2k+5)+2sqrt2, so the stated n^-2 asymptotic and optimal exponent
  are valid.
- The triangular kernel has integral one and Fourier transform
  sinc²(Hδ/2). The uniform constant 2304=4*24² is correct. The same bound
  holds in diagonal-operator norm and for the product of the three branch
  filters. At nonzero center t those filters need not be positive, a
  distinction the note states correctly.
- The auxiliary integer spectrum A=6E is correct, and averaging through
  2πn² annihilates each nonzero integer label exactly.
- None of these averaging/projection statements bounds prime bias at a
  single height. The explicit persistence-window and missing odd-sector
  caveats are necessary and are present.

A concrete follow-up communicated by the author is the two-step inverse
return x_bar star (x star y)=N_oct(x)y. This restores every prime clock in
the half-radius after an EF-to-nonEF-to-EF return, including p=23mod24.
It is a universal backtrack identity; a useful gate claim would have to
control additional paths or amplitudes rather than mistake this identity
for cancellation. The one-step exclusion P_EF L_p P_EF=0 remains correct.

I did not independently audit every cached-domain count in the sibling
script; this review covers the general paper claims and exact infinite
family. The sibling computation's finite scope is described accurately.
