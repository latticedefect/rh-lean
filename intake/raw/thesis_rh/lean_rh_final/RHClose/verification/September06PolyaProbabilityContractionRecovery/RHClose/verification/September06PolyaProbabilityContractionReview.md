# Independent driver review — Pólya probability and contraction

Root read all three new proof sources, the final selected-file axiom reports,
the combined 36-declaration axiom report, the numerical probe, and the two
analytic audits. Final acceptance and exact hashes belong to
`September06PolyaProbabilityContraction.accepted-manifest.json`; this review
records the mathematical boundary rather than substituting for those receipts.

## Probability measure

`PolyaProbability` uses the actual previously accepted Phi and pole moment.
The density is `4*cosh(w/2)*Phi(w)`, not a replacement chosen to make a gap
automatic. Nonnegativity precedes all `ofReal`/`toReal` simplification. The
proof establishes integrability before evaluating mass, so the Bochner
integral's default value on nonintegrable functions cannot create a false
normalization. The two exponential half-moments equal `1/4` by the accepted
pole identity and Phi's evenness, yielding total mass one.

The expectation identity uses window evenness; it is not asserted for arbitrary
noneven functions. Continuous compact support gives genuine `MemLp f 2` under
the probability measure. Squaring preserves the window, and Mathlib's variance
identity then yields precisely `4*M(Phi*f^2)-16*M(Phi*f)^2`. No RH or Gibbs
positivity hypothesis is introduced.

## Normal contraction

`PolyaContraction` proves `D(eta o f)<=D(f)` for every 1-Lipschitz real eta
with eta(0)=0 and every original smooth compact window, with `x>1` where the
existing full-energy integrability/summability theorems need it. Eta is not
assumed differentiable. Its composition is continuous and compactly supported.

The proof controls the actual weighted jump integrands by square-difference
domination and the proved nonnegativity of both Phi factors. Joint continuity
gives measurable dependence on the shift. Domination supplies integrability of
each Levy component, and termwise nonnegativity plus the original summable
series supplies summability for the contracted function. Thus the final
tsum comparison is not exploiting a nonsummable-series default value.

This proves a Markov normal-contraction property on the stated finite-energy
domain. It does not establish density/closability of a form domain, a closed
Dirichlet form, a Markov semigroup, or a quantitative entropy decay rate.

## Failed pointwise comparison

`PolyaKernelComparisonObstruction` has an exact strictly interior witness:
`a=4*log 2`, `b=2*log 2`. Kernel and product values are rational calculations
using exp/log identities and ordinary kernel-checked arithmetic. The strict
inequality is large and is independent of quadrature error.

The module explicitly defines the candidate elementary kernel; its equality
with the infinite summed Levy kernel is not formalized here. Consequently its
final negation concerns only the stated pointwise candidate comparison. It
does not negate the integrated RH-equivalent gap.

## Numerical and asymptotic boundaries

The probe's energy coefficients and stationary density agree with the accepted
definitions. The diagonal singularity is omitted in the finite quadrature,
the covariance is numerically normalized, and small covariance eigendirections
are discarded according to a documented threshold. These approximations have
no rigorous error enclosure. Polynomial and Gaussian spaces are noncompact;
the separate translated bump tests are compact. None proves a lower bound or
an off-critical zero.

Root corrected the folded prime support description: it includes both
`|a-b|=log n` and `a+b=log n`. The null-set measure observation still obstructs
direct pair-measure domination, but does not obstruct a multistep comparison.

The finite-prime zero-gap statement and the full prime rate's proposed limit
`1/8` remain analytic targets. The normalization of the latter is consistent
with `M(Phi)=1/4`; uniform moving-weight estimates and a verified PNT supplier
remain absent. Even the limit would not imply the all-window sharp gap.

All three modules use only existing mathematical definitions and hypotheses.
No Kerr/packing interpretation, RH claim, new axiom, `sorry`, or native decision
procedure has been inserted into their accepted theorem statements or proofs.
