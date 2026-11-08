# Independent review of the source-potential covariance kernel

2026-10-29. Reviewed the root's proposed two-plane Gaussian derivation.
Its radial subtraction, constants, and normalization are correct.

For a real Gaussian vector with coordinate variance 1/2, total squared
radius T has Gamma(4,1) law. The squared projection R_A onto a real two-plane
has Gamma(1,1) law, and R_A=T U_A with the spherical direction independent
of T. Hence

    Cov(log U_A,log U_B)
      =Cov(log R_A,log R_B)−ψ₁(4),
    ψ₁(4)=π²/6−49/36.

If a,b are the squared principal cosines of the two planes, the joint
Laplace transform is exactly

    [((1+s)(1+t)−ast)((1+s)(1+t)−bst)]^(−1/2).

Frullani's covariance integral and the substitutions u=s/(1+s),
v=t/(1+t) leave

    ∫₀¹∫₀¹ {[(1−auv)(1−buv)]^(−1/2)−1} du dv/(uv).

Its nonnegative series can be integrated by Tonelli, giving
`K(a,b)=Σ_(n≥1)q_n(a,b)/n²`, with the stated product of central-binomial
coefficients. The equivalent identity
`q_n=E_θ(a cos²θ+b sin²θ)^n` follows from the beta moments of the circle.
Thus K is the angular average of the dilogarithm at that argument,
`K(1,1)=π²/6`, `K(0,0)=0`, and the series remainder after n=N is at most
`Σ_(n>N)1/n²≤1/N`.

For real signed source coefficients α_A summing to zero and
`W=−(1/8)Σ_A α_A log U_A`, both its mean and the common radial covariance
term cancel. The exact formula is therefore

    ||W||²=(1/64)Σ_(A,B)α_A α_B K(a_AB,b_AB).

No factor of two or Gaussian-scale correction is missing. For complex
coefficients the first coefficient would be conjugated. This review
checks the analytic kernel; it does not certify a separately computed
list of planes or their arithmetic principal angles.

## Laguerre energy and exact moment balance

The root's further positive-energy expansion also checks. The generating
function `Σ_n L_n(R)s^n=(1−s)^(-1)exp(−Rs/(1−s))` inserted into the same
joint Laplace formula gives

    E[L_n(R_A)L_m(R_B)]=δ_nm q_n(a,b).

Each L_n(R_A) lies in pure Gaussian polynomial chaos of degree 2n. An
elementary verification avoids assuming this terminology: it is a degree
2n polynomial and is orthogonal to every lower-degree Gaussian polynomial.
After integrating the orthogonal complement of A, average the remaining
polynomial over the circle in A. This gives a polynomial in R_A of degree
less than n, which is orthogonal to L_n under the Gamma(1,1) density.

The complete Laguerre expansion `log R=−γ−Σ_(n≥1)L_n(R)/n` holds in L2.
For Σα_A=0, the radial part and constant cancel, giving

    ||W||²=(1/64)Σ_(n≥1) ||Σ_A α_A L_n(R_A)||²/n².

If W has no angular components below degree 32, its Gaussian extension
is orthogonal to every polynomial of total degree below 32: decompose
such a polynomial into its spherical harmonic components and integrate
the independent radius. Therefore each term with n<16 vanishes as an
L2 Gaussian polynomial, hence identically. Taking its highest homogeneous
part proves

    Σ_A α_A ||P_A v||^(2n)=0,    n=0,...,15,

where n=0 is the given zero total coefficient. No induction is needed
for the highest-part argument. This establishes exact signed moment
balance but does not show that n=16 is the first nonzero energy term.

Finally `||L_n(R_A)||₂=1` gives a positive-series tail bound
`(Σ|α_A|)²/(64N)` after n=N. For the probability commutator source,
`Σ|α_A|≤8`, so this is at most 1/N.
