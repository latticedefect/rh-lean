# An exact scalar energy kernel for the signed subdimension source

2026-10-29. This derives a scalar size for V112's source potential directly
from the angles between its supporting planes. It uses Gaussian integration,
Laguerre orthogonality and the previously proved low-angular annihilation.
The integral statements are paper proofs, independently reviewed in
`clock/REVIEW-source-kernel.md`. The finite algebra certificate is
`source_kernel.py/json`; no numerical integration or height mesh is used.

## 1. A two-plane covariance kernel

For a real two-dimensional plane A in R8, let P_A be its orthogonal
projector and put U_A(y)=||P_A y||² on probability S7. Given two planes
A,B, let a,b∈[0,1] be their two squared principal cosines, the eigenvalues
of the 2×2 cross-frame Gram matrix. Define

    q_n(a,b)=Σ_(k=0)^n [(1/2)_k/k!][(1/2)_(n−k)/(n−k)!] a^k b^(n−k),
    K(a,b)=Σ_(n≥1) q_n(a,b)/n².                            (1)

Then the exact scalar covariance is

    Cov(log U_A,log U_B)=K(a,b)−ψ₁(4),
    ψ₁(4)=π²/6−49/36.                                    (2)

Here ψ₁ is the logarithmic second derivative of Gamma. The displayed
value also follows from its positive series Σ_(k≥4)1/k².

Proof: let G be a real Gaussian in R8 with coordinate variance1/2.
T=||G||² has Gamma(4,1) law and is independent of Y=G/||G||. Each
R_A=||P_A G||² has Gamma(1,1), or unit exponential, law. Principal-angle
coordinates give

    E exp(−sR_A−tR_B)
      =[((1+s)(1+t)−ast)((1+s)(1+t)−bst)]^(−1/2).        (3)

Frullani's formula for logarithms turns their covariance into the double
integral of this expression minus(1+s)^−1(1+t)^−1, divided by st.
To justify it, truncate the Frullani integrals; their absolute values are
bounded by |log R| and converge in L2. The covariance integrand is
nonnegative, so monotone convergence then removes the truncations.
With u=s/(1+s),v=t/(1+t), the integral becomes

    ∫₀¹∫₀¹ {[(1−auv)(1−buv)]^(−1/2)−1} du dv/(uv).

Expand its nonnegative power series and integrate term by term. This gives
K. Finally log R_A=log T+log U_A, with T independent of the pair of U's.
Subtract Var(log T)=ψ₁(4) to prove(2).

There is a compact equivalent formula:

    q_n(a,b)=E_θ(a cos²θ+b sin²θ)^n,
    K(a,b)=E_θ Li₂(a cos²θ+b sin²θ),                     (4)

with θ uniform on[0,2π] and Li₂(x)=Σ_(n≥1)x^n/n². In particular
K(a,a)=Li₂(a), K(0,0)=0 and K(1,1)=π²/6. Since0≤q_n≤1,
the truncation after N terms has error at most1/N. Convexity also gives

    Li₂((a+b)/2) ≤ K(a,b) ≤ (Li₂(a)+Li₂(b))/2.

These are exact identities and bounds, not a fitted geometric model.

## 2. The source potential has an exact scalar norm

Collect the distinct normal two-planes of the rotated S5 sources into A,
with signed coefficients α_A. For the prime commutator C=[P_p,P_q],

    D=CΣ_jν_j=Σ_A α_A ν_(A⊥),    Σ_Aα_A=0,
    W=Cφ=−(1/8)Σ_Aα_A log U_A.                           (5)

Each probability-shell ordering transports four unit-mass S5 measures,
so Σ|α_A|≤8. All means and the radial term in(2) cancel. Therefore

    ||W||₂²=(1/64)Σ_(A,B)α_Aα_B K(a_AB,b_AB).            (6)

This is the squared norm of the actual signed-source potential, not the
energy of an unrelated test state. The plane data are algebraic when the
rotations come from octavian lifts. Formula(6) can consequently be bounded
with certified finite sums once the source components are identified.
No enumeration of the full D_23 support is claimed in this run.

The logarithmic potential has finite L2 norm even though its Dirichlet
energy is infinite. This kernel measures the former; it does not remove
the singularity by relabeling an infinite energy as a finite one.

## 3. A positive decomposition and fifteen exact plane-moment balances

The signed double sum in(6) admits a positive term-by-term decomposition.
Let L_n be the ordinary Laguerre polynomial, orthonormal for e^(−r)dr.
Its generating function and(3) give

    E[L_n(R_A)L_m(R_B)]=1_(n=m) q_n(a,b).                 (7)

Indeed the double generating function is exactly
[(1−azw)(1−bzw)]^−1/2. Also, in L2 of the exponential law,

    log R=−γ−Σ_(n≥1)L_n(R)/n.                            (8)

The coefficient follows by differentiating ∫r^s e^−r L_n(r)dr at s=0.
Completeness of Laguerre polynomials supplies the L2 expansion. Applying
this to the finite sum(5), whose radial logarithms cancel, yields

    ||W||₂²=(1/64)Σ_(n≥1) E|Σ_Aα_A L_n(R_A)|²/n².       (9)

Each summand is nonnegative. Its tail after N is at most1/N, because
Σ|α_A|≤8 and ||L_n(R_A)||₂=1. This positivity is a norm decomposition,
not positivity of the signed measure D or of a scalar prime sum.

There is an exact link to the first interacting angular degree. Each
L_n(R_A) belongs to Gaussian Hermite degree2n. An elementary proof avoids
any classification: it is a polynomial of degree2n; to pair it with a
lower-degree polynomial, integrate the orthogonal Gaussian complement
and average over the circle in A. The remaining polynomial in R_A has
degree<n, so its integral against L_n vanishes.

V110 proves W is orthogonal to every spherical polynomial of degree<32.
Its degree-zero homogeneous Gaussian extension is therefore orthogonal
to every Gaussian polynomial of degree<32, by radial integration. Its
orthogonal components of degrees2n<32 in(8) must vanish. Consequently

    Σ_Aα_A L_n(||P_A v||²)=0,      1≤n≤15,
    Σ_Aα_A ||P_A v||^(2n)=0,      0≤n≤15,                (10)

as polynomial identities for all v∈R8. The second follows by taking the
top homogeneous part; n=0 is the zero-mass relation.

Thus the nonzero signed source balances fifteen powers of its normal-plane
projections exactly, and its positive scalar energy series begins no earlier
than n=16. We have not located the first nonzero term of this source.
The angular cutoff has become an explicit tensor-moment identity among
the supporting subdimensions.

## 4. An explicit elementary energy for an energy-free lift

Consider the genuine energy-free family x=a√2+bi, with a,b real and both
nonzero, n=2a²+b², and normalized octonion left rotation O=L_x/√n.
Rational a,b give field elements; integer a,b give octavians. Let

    ψ_x(y)=φ(Oy)−φ(y).

The original Lean multiplication table gives a particularly simple exact
principal-angle pattern between the four original planes and their four
O-rotates. Among the16 pairs, eight are orthogonal, four have equal squared
principal cosines2a²/n, and four have equal squared principal cosines b²/n.
The script checks this as an identity in symbolic a,b, not just at a sample.

Apply(6) to the four positive and four negative coefficients. With
r=2a²/n and1−r=b²/n,

    ||ψ_x||₂²=[π²/6−Li₂(r)−Li₂(1−r)]/8
             =log(n/(2a²)) log(n/b²)/8 >0.                (11)

The last step follows by differentiating the elementary dilogarithm
reflection identity and checking its endpoint constant. In particular

    ||φ∘(L_(√2+i)/√3)−φ||₂² = log3·log(3/2)/8.          (12)

The natural one-step autocorrelation J_x(t)=∫e^(itψ_x)dμ therefore has

    J_x(0)=1,  J_x′(0)=0,
    J_x″(0)=−log(n/(2a²))log(n/b²)/8.                    (13)

Differentiation is justified by the finite second moments of the logarithms.
This measures genuine global phase distortion despite x being energy-free
at the identity. Energy-free multiplication is not assumed to preserve
the full clock. The identity describes an explicit scalar natural response;
it is not a bound on the desert magnetization.
