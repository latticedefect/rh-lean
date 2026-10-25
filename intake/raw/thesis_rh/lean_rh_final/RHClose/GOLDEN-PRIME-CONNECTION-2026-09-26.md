# Golden-depth photon sums, prime products, and the actual RH energy

2026-09-26. Follow-up to Tom Blackburn's instruction to chase the
ζ(5), prime sum/product, and golden-energy connection in Lean.
**Tier: theorem-grade composition of existing arithmetic and analytic results.**
No new physical spectrum or proof of RH is claimed.

## Exact arithmetic reconstruction

`GoldenPrimeArithmetic.lean` defines ℓ = log φ > 0 and

\[
h(n)=\frac{\log n}{\ell},\qquad b=\mu*h,
\]

where * denotes Dirichlet convolution. Lean proves

\[
h(mn)=h(m)+h(n)\quad(m,n>0),\qquad
\phi^{s h(n)}=n^s\quad(n>0,\ s\in\mathbb R),
\]
\[
b(n)=\frac{\Lambda(n)}{\ell},\qquad
b(p^k)=h(p)\quad(p\text{ prime},\ k>0).
\]

The prime-power depth is k h(p); its extracted prime weight is h(p),
not k h(p). All other indices have zero extracted weight. In particular,
the signed Möbius extraction has a nonnegative result, proved for every n.

The full Ward relation characterizes these weights uniquely:

\[
b*\sigma_1=h*\mathrm{id},\qquad
a*\sigma_1=h*\mathrm{id}\ \Longrightarrow\ a=b.
\]

This reuses Mathlib's `moebius_mul_log_eq_vonMangoldt`,
`RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one`, and
`ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel`.
It does not introduce another free prime-weight assumption.

## The complete photon family, including the prime product

`GoldenPhotonProduct.lean` uses exp(−s ℓ h(n)) to define the complex golden
weight. For a prime level N and Re s > 2, it proves

\[
\sum_{\substack{n\ge1\\(n,N)=1}}\sigma_1(n)e^{-s\ell h(n)}
=(1-N^{-s})(1-N^{1-s})\zeta(s)\zeta(s-1).
\]

Each zeta factor is also identified with its actual prime product
\(\prod_p(1-e^{-s\ell h(p)})^{-1}\), in its convergence half-plane.
`photonSum_eq_primeProduct` retains both factors removed at N.
`heckeL_goldenPhoton` identifies this sum with the eigenvalue of the
existing Hecke L-operator on its constant vector, for every supplied
`HeckeTower`. It does not construct a new concrete all-index tower.

At s=5, `photonSum_five` gives the existing normalization

\[
\lambda_{\gamma,N}(5)
=(1-N^{-5})(1-N^{-4})\zeta(5)\pi^4/90.
\]

The Euler-product input is Mathlib's
`riemannZeta_eulerProduct_tprod`; the operator input is
`HeckeLOperator.sigmaRestricted_eq_zeta` and `heckeL_photon`.
No zero-location conclusion is drawn outside Re s > 2. The definitions
use Lean's total `tsum`/`tprod`; interpreting them as convergent sums or
products requires the stated domains.

## Connected to the actual all-window RH prime energy

Let J_f(u) be the existing `weightedJump Phi f u`. The new
`GoldenPrimeEnergy.lean` proves, term by term and for the full series,

\[
\sum_{n\ge1}\frac{\ell b(n)}{\phi^{h(n)/2}}J_f(\ell h(n))
=\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}J_f(\log n)
=\texttt{fullWeightedPrimeEnergy}(f).
\]

The n=0 term is handled separately in Lean and vanishes. Every prime
power is retained. `reconstructed_terms_summable` proves summability on
the existing window domain, and `reconstructed_cutoffs_tendsto` proves
convergence of the literal cutoffs n ≤ P. These reuse the established
`PolyaPrimeEnergyLimit` results after proving equality of the terms.

`weilForm_eq_reconstructed_energy` then connects the reconstruction to
the complete existing Weil identity for every admissible window:

\[
W_x(\Phi f)=\mathcal E_{\rm Levy}(f)
+\mathcal E_{\rm prime,golden}(f)
-\tfrac18\,\texttt{polyaVarianceCorrection}(f).
\]

This retains the archimedean energy and pole/variance term. It does not
replace the complete form with the photon scalar or drop an error term.

## Precise remaining RH target

The new modules establish identities and convergence, not a new lower
bound on that complete expression. The required inequality is still

\[
\mathcal E_{\rm Levy}(f)+\mathcal E_{\rm prime,golden}(f)
\ge\tfrac18\,\texttt{polyaVarianceCorrection}(f)
\quad\text{for every admissible window.}
\]

In particular, `reconstructed_cutoffs_tendsto` concerns the explicit
prime-energy sum. It is **not** `ClippedGlobalClose`'s `henergy`: that
requires convergence of the finite orientation trace to the full energy,
using the same coefficient map as its covariance comparison. Neither
that limit nor `htrace` is supplied by this edit.

The prime weights are now expressed through the full golden-depth Ward
data in the actual energy consumer. The finite tower's cross terms and
the global quantitative comparison remain the substantive next task.
The source-first comparison used the unchanged controlling `PROOF-PATH.md`,
especially its photon-family section and September 23 same-map tests.

These coordinate identities hold for any positive logarithmic scale;
they do not independently select φ. The thesis's golden-unit/operator
selection is a separate geometric input. The arithmetic depths h(n)
are not assumed to be integers. Also, the full σ₁ characterization is
not an assertion that the bad indices of a fixed level are present in
its restricted photon series.

## Verification scope

All three modules and the combined audit passed serial checks with cached
Lean 4.28 dependencies: **28 theorems and 9 definitions**, all 37 public
declarations audited with only the standard axiom trio.
Arithmetic and photon checks use 4096 MiB; the Pólya-energy continuation
and combined audit use the existing 6144 MiB exception. No Lake build,
dependency regeneration, umbrella/Gate rebuild, or toolchain installation
is part of this check.

`verification/September26GoldenPrime/Axioms.lean` imports both branches
and prints every public declaration. The separate manifest records their
source hashes and exact axiom sets. The new proofs do not use ζ(5)
irrationality or its authorized external `sorry`; every accepted axiom set
is a subset of `propext`, `Classical.choice`, and `Quot.sound`.
The selected-check runner is the existing
`verification/September26Zeta5/check_selected.py`; final receipts for
this extension are copied into `verification/September26GoldenPrime/`.
