# Pólya weighted comparison audit (2026-09-06)

## Scope and status

This is a bounded analytic and floating-point audit of possible comparison
proofs for the exact missing inequality in
`RHClose/PolyaWeightedIdentity.lean`.  It does not prove a spectral gap, a
certified numerical lower bound, or RH.  No Lean process was run.

The new probe is `September06PolyaComparisonProbe.py`; its machine-readable
receipt is `September06PolyaComparisonProbe.json` and its captured stdout is
`September06PolyaComparisonProbe.out`.  It uses at most 401 grid points and was
run with all BLAS/OpenMP thread counts set to one.

## Exact normalization being tested

The source definitions are:

- `WeightedJumpIdentity.lean:40-42`,
  `weightedJump phi f u = integral phi(w) phi(w+u) (f(w)-f(w+u))^2 dw`;
- `WeightedWeilIdentity.lean:30-42`, the archimedean Levy sum and finite prime
  energy with coefficient `Lambda(n)/sqrt(n)`;
- `PolyaWeightedIdentity.lean:34-37`, the full energy as the sum of the full
  Levy and prime energies;
- `PolyaWeightedIdentity.lean:52-56`, the exact identity
  `Weil(Phi*f) = D_Phi(f) - (1/8) V_Phi(f)`;
- `PolyaWeightedIdentity.lean:70-75`, the remaining inequality
  `D_Phi(f) >= (1/8) V_Phi(f)`.

The numerical normalization is therefore

`nu(dw) = 4 cosh(w/2) Phi(w) dw`,  `D_Phi(f)/Var_nu(f) >= 1/8`.

This agrees with the earlier reviewed probe.  It is not inferred from a Gibbs
entropy analogy.

## A direct folded-kernel comparison is false

For even functions folded to `a,b >= 0`, the archimedean pair kernel is

`K(|a-b|) + K(a+b)`, where `K(u)=exp(-u/2)/(1-exp(-2u))`.

The proposed pointwise inequality

`K(|a-b|)+K(a+b) >= 4 cosh(a/2) cosh(b/2)`

already fails exactly at `a=0`, `b=log 4`: its left side is `16/15`, while its
right side is `5`.  This is not only a boundary phenomenon.  At
`a=4 log 2`, `b=2 log 2`,

- the left side is `8/15 + 512/4095 = 2696/4095`;
- the right side is `85/8`.

Moreover, on the boundary `a=0`, with `q=exp(-b)`, the ratio is

`K(b)/(2 cosh(b/2)) = q / ((1-q)(1+q)^2)`,

which tends to zero.  Thus no positive constant version of this pointwise
archimedean product-kernel domination can hold globally.

Before folding, prime jumps are supported on `v-w=log n`; after folding they
give the countable collections of lines `|a-b|=log n` and `a+b=log n`.
Consequently they cannot repair an absolutely continuous
two-dimensional pointwise measure domination away from those lines.  This is
a measure-theoretic obstruction to that particular proof strategy, not an
obstruction to a path, multistep, or global Poincare argument.

## Exploratory Ritz calculations

On `[-2,2]`, with primes through 64, the 401-point Ritz minima were:

| even test space | archimedean only | prime only | combined |
|---|---:|---:|---:|
| powers `w^2,...,w^10` | 0.04535319 | 0.00012378 | 0.12499004 |
| five Gaussians | 0.05437966 | 0.00012681 | 0.12499099 |
| five compact smooth bumps | 0.03657960 | 0.00006810 | 0.12500000 |

For `f=Phi''/Phi`, the same grid gives archimedean `0.08614172`, prime
increment `0.03885304`, and combined `0.12499476`.  These are ordinary
trapezoid/Ritz values.  In particular, each Ritz minimum is only an upper bound
on the unrestricted infimum, and values near `1/8` have no certified error
direction.  Covariance matrices were diagonalized and directions below
`max(1e-11*lambda_max,1e-15)` were discarded before whitening.  The Gaussian
space retained rank 4 rather than 5 on the 401-point grid; the JSON records all
covariance eigenvalues and retained ranks.  This numerical rank truncation can
raise a reported minimum.  The small separate minima also show complementarity:
the combined minimum is not the sum of the two separate minima.

## Off-center bump test and the finite-prime obstruction

For smooth even bumps of width 0.24 near `+/-R`, evaluated with a log-sum-exp
implementation of the positive series for `Phi`, the exploratory Rayleigh
quotients were:

| `R` | arch only | through 2 | through 4 | through 8 | through 16 | through 64 |
|---:|---:|---:|---:|---:|---:|---:|
| 0.5 | 0.104573 | 0.132394 | 0.132491 | 0.132491 | 0.132491 | 0.132491 |
| 1.0 | 0.047288 | 0.084629 | 0.124893 | 0.125005 | 0.125005 | 0.125005 |
| 1.5 | 0.028714 | 0.029198 | 0.095189 | 0.125003 | 0.125004 | 0.125004 |
| 2.0 | 0.018375 | 0.018375 | 0.023355 | 0.119111 | 0.125546 | 0.125546 |

Here “through N” means archimedean energy plus prime-power terms with index at
most `N`.  The finite box was `[-2.6,2.6]`; no tail error is certified.  Very
small variances at the larger centers were handled by log-domain Phi and
energy quadrature, but remain floating-point data.

The pattern is structurally meaningful: a fixed finite prime set stops helping
once the bump lies beyond all of its translations.  A prime with
`log n` comparable to `R` reconnects the tail bump to the central mass.  At
`R=2`, this occurs near `n=exp(2)`, explaining the large change when the cutoff
reaches 8.

There is a plausible direct asymptotic route to a rigorous obstruction.  For a
fixed finite set of shifts `L=log n` and a fixed-width even bump translated to
`+/-R`, normalization by the tail variance cancels one factor of `Phi`.
Each fixed prime contribution is then controlled by a factor of the form
`Phi(R-L-O(1))/cosh(R/2)`, which tends to zero by the super-exponential Pólya
tail.  The local archimedean contribution leaves a factor comparable to
`Phi(R-O(1))/cosh(R/2)`, while jumps back to a fixed central region acquire
`K(R-O(1))/cosh(R/2)=O(exp(-R))`.  With a standard split into local,
intermediate, and central regions, the whole archimedean quotient should also
tend to zero.

This suggests the following concrete conjectured obstruction and theorem
target, stronger and more useful than more finite truncation numerics:

> For every finite cutoff `N` and every `epsilon>0`, there is a nonconstant
> smooth compactly supported even `f` with positive Pólya variance such that
> the archimedean energy plus the terms `n<=N` is at most `epsilon` times its
> Pólya variance.

The sketch and numerics do not establish this universal statement.  In the
current Lean vocabulary, the conclusion should be stated using
`weightedLevyEnergy Phi f`, a finite sum of
`fullWeightedPrimeTerm f n` (`PolyaPrimeEnergyLimit.lean:34-36`), and
`polyaVarianceCorrection f`.  The likely missing suppliers are explicit upper
bounds for the Pólya tail and for the Levy kernel after splitting its `u`
integral.  This theorem would rigorously rule out every fixed finite-prime
truncation as a supplier of the uniform `1/8` gap.

The full prime family behaves differently.  The relevant indices satisfy
`n` near `exp(R)`, and the aggregate weight `Lambda(n)/sqrt(n)` over a fixed
multiplicative interval is of order `exp(R/2)` by prime-number-theorem scale.
That can balance the `cosh(R/2)` tail normalization.  Turning this heuristic
into a sufficient comparison requires a quantitative prime-distribution/path
lemma and control for arbitrary even windows; the finite-prime obstruction
shows that unbounded prime translations are essential.  Nothing in this audit
establishes the sharp constant `1/8`.

## Receipt

Final SHA-256 values are recorded below after the successful serial run:

- `September06PolyaComparisonProbe.py`: see the receipt's self-hash;
- `September06PolyaComparisonProbe.json`: identical to captured stdout except
  for its filesystem name; hashes can be checked directly;
- all input hashes and the exact kernel witnesses are embedded in the JSON.
