# Cancellation swing, 2026-09-06

This bounded experiment responds to the request to try speculative constructions
while checking what the existing corpus already contains. It is not a proof of
RH, a certified lower bound, or a new Lean theorem. No formal proof source was
changed, and no Lean/MCP process was launched for this numerical experiment.

## Candidate and provenance

Candidate: after removing a short family of derivative near-null directions,
the remaining finite Pólya trial space might have a useful positive margin.
The actual form tested is Q(f)=D_Phi(f)-Var_nu(f)/8, with
nu(dw)=4 cosh(w/2) Phi(w) dw. No zero ordinates or assumed RH enter the code.

The derivative family itself is old work: see
`September06PolyaNullDirectionsAudit.md`, Chapter 16 experiment 272, and the
unfinished translate pencil 275. The older exterior pencil already warned that
four derivatives poorly resolve the lowest mode. This experiment adds a
covariance projection in the actual weighted jump form to the earlier
`September06PolyaComparisonProbe.py`; it does not introduce a new RH route or
establish novelty in the literature.

## Experiment

Nine even smooth compact trial functions:

- Phi^(k)/Phi for k=2,4,6,8, multiplied by a smooth cutoff equal to one on
  [-1.4,1.4] and zero outside [-2,2]. These cutoffs are approximate null
  directions, not exact null functions.
- Five existing even bump trials, centers 0,0.35,0.7,1.05,1.4, width 0.42.

Compute covariance C and the summed Lévy kernel
exp(-u/2)/(1-exp(-2u)), plus prime terms Lambda(n)/sqrt(n). Normalize each
trial by its computed standard deviation. Project the bump trials off the
derivative span using C, without altering Q. With all four derivatives
removed, the five projected bumps span the full C-orthogonal complement
**within this nine-dimensional trial space**. Intermediate rows in the JSON
are only projected bump spaces. All covariance directions were retained.

| Gauss order per panel | Smallest projected Q/Var | Smallest Q/Var after deleting n=2, full nine-dimensional space |
|---:|---:|---:|
| 16 | 2.37354e-9 | -0.04987841185 |
| 24 | 2.57969e-9 | -0.04987842307 |
| 36 | 2.58040e-9 | -0.04987841951 |

At order 36, the normalized covariance condition number is about 818.
The derivative/mixed Q block residuals are respectively 2.50e-16 and 2.78e-16;
the full nine-dimensional spectrum has four values at floating-point zero.
The smallest original five-bump margin is about 8.52e-10. Removing the four
directions increases it only about threefold; the finite complement still
contains a very small direction. The test therefore did not reveal a robust
margin for this proposed reduction.

Deleting n=2 necessarily decreases the form because that jump term is positive
semidefinite. Its substantial crossing below zero is a sensitivity control,
not a unique mechanism for selecting primes and not evidence for a physical
spacetime interpretation. The modified form is not the original Weil form.

## Error boundaries and review

Single process, single-thread BLAS/OpenMP; three quadrature orders. Twelve theta
terms, primes through 64, Lévy u in [0,6]. Covariance integration contains the
full compact trial support. Each jump integral includes both complete supports
of f(w) and f(w+u), using the union of base and shifted integration knots.
There is no omitted w tail of those compact-trial integrands in the revised run.

Theta-series tails, prime tails, Lévy tails, quadrature error, and floating-point
roundoff are not rigorously enclosed. Refinement agreement is not an enclosure;
no sign claim follows for the exact infinite form. A finite Ritz calculation
also cannot lower-bound the unrestricted Rayleigh infimum.

Sol independently reviewed normalization and the projection. Its support and
reporting concerns were addressed before the final run. Original code/data
remain under `September06PolyaDeflationProbeInitial.*`; revised code, JSON and
stdout are `September06PolyaDeflationProbe.py/.json/.out`. The revised JSON
includes SHA-256 hashes of the script and its imported prior probe.

## More useful structural constraint

The accompanying Sol derivation is in `September06NullModeStructureSwing.md`.
For symmetrized translates T_a(w)=Phi(w-a)+Phi(w+a), translation of the Mellin
integral gives M(T_a)(rho)=cosh(a(rho-1/2))*xi(rho). Thus each zero-side Mellin
factor vanishes at every xi zero, without assuming RH.

For complementary cuts I_a and O_a of T_a, the Mellin factors at those zeros
are negatives. Consequently the relevant bilinear blocks obey

    B(I_a,I_b) = B(O_a,O_b) = -B(I_a,O_b).

An exact positive packing feature representation on that domain would have to
obey the same block identity. This is a necessary cancellation test for a
proposed representation, stronger than matching a lowest eigenvalue. It does
not construct such a map or establish positivity. Translation integrability,
cut domains, and any extension of the compact weighted identity must be proved;
the existing Lean theorem for the Phi cut does not automatically supply all
translated statements. The new generalization is a paper derivation only.

The useful next speculative construction should preserve these cancellations
explicitly. Merely removing four modes and asking for a gap repeats a weakness
already visible in the user's earlier experiments.
