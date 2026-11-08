# The real-height clock requires angular degree proportional to height

Status: proved on paper, with exact coefficient checks and independent review
in `mellin/FRONT_REVIEW.md`. The proof concerns the actual eighth-radius
clock on the sphere of the project's octavian norm. It does not assume an
estimate for a prime sum or replace the desert gate by a spherical average.

## 1. Three independent geometric coordinates

On N_oct(w)=1 put U_j=|σ_j(w)|²/4. Under normalized spherical measure,
(U₁,U₂,U₃,U₄) is Dirichlet(1,1,1,1). Write

    Q(w)=N_K(w)/N_oct(w)^4=256 U₁U₂U₃U₄,
    g_t(w)=Q(w)^(−it/8),             ||g_t||₂=1.

The coordinate-boundary set Q=0 has measure zero. Define g_t arbitrarily
there. This does not affect any L² statement.

For one of the three pairings, let

    X=U₁+U₂,   V=U₁/(U₁+U₂),   W=U₃/(U₃+U₄).

The simplex change of variables has Jacobian X(1−X). Consequently
X,V,W are independent, with X distributed as Beta(2,2) and V,W uniform
on [0,1]. The exact subdimension factorization is

    Q=[4X(1−X)]² [4V(1−V)] [4W(1−W)].                (1)

Thus the clock is a product of three separate geometric branch clocks,
with exponents −it/4, −it/8, −it/8. This independence is with respect to
continuous spherical measure. No independence of arithmetic lifts or prime
clocks is asserted.

## 2. Exact coefficients of the branch clocks

Let τ=t/8>0 and a_m=(1/2)_m/m!. For a uniform coordinate V, the normalized
Legendre basis is sqrt(2j+1) P_j(2V−1). Odd coefficients vanish. For
Re s>−1, the even integral is

    I_m(s)=∫₀¹[4v(1−v)]^s P_{2m}(2v−1)dv
          =M_V(s) a_m (−s)_m/(s+3/2)_m,
    M_V(s)=½ B(1/2,s+1).                             (2)

The coefficient formula follows by expanding the polynomial and applying
the beta integral (equivalently Rodrigues and integration by parts, first
where boundary terms vanish, followed by analytic continuation). Its square
at s=−iτ is

    p_m(τ)=(4m+1)|M_V(−iτ)|² a_m²
             ∏_{j=0}^{m−1}(j²+τ²)/((j+3/2)²+τ²).

In particular

    |M_V(−iτ)|²=πτ coth(πτ)/[4(τ²+1/4)].             (3)

For X~Beta(2,2), use C_j^(3/2)(2X−1). Its squared norm is

    H_j=3(j+1)(j+2)/[2(2j+3)].

Again only j=2m occurs. The analogous formula is

    I^X_m(s)=M_X(s) (3/2)_m/m! ·(−s)_m/(s+5/2)_m,
    M_X(s)=¾ B(1/2,s+2),
    |M_X(−iω)|²=(9π/16)ω(ω²+1)coth(πω)
                         /[(ω²+1/4)(ω²+9/4)].       (4)

The X clock uses ω=2τ. These exact gamma-modulus formulas apply for positive
height; negative height gives the conjugate clock and the same squared
coefficients. At height zero the clock is constant.

For completeness, both finite polynomial integrations follow from

    C_{2m}^λ(x)=(-1)^m (λ)_m/m!
                   ·₂F₁(-m,m+λ;1/2;x²).

Integrating x^(2j) against the normalized weight
(1−x²)^(s+λ−1/2) replaces it by (1/2)_j/(s+λ+1)_j. The terminating
Vandermonde sum is (s+1−m)_m/(s+λ+1)_m, and
(s+1−m)_m=(-1)^m(-s)_m. This proves (2) and (4) for all m, rather
than inferring them from the bounded coefficient checks. The X norm also
follows from C_j^(3/2)=P'_{j+1} and the integrated Legendre equation.

## 3. Uniform bounds without asymptotic interpolation

The elementary recurrence a_{m+1}/a_m=(2m+1)/(2m+2) implies

    a_m²≤1/(3m+1).                                   (5)

For the induction step, the exact polynomial margin is
(3m+1)(2m+2)²−(3m+4)(2m+1)²=m≥0. Every factor in the product in p_m
is at most1. Hence

    p_m(τ)≤(4/3)|M_V(−iτ)|²≤π coth(πτ)/(3τ).          (6)

Since (3/2)_m/m!=(2m+1)a_m, its corresponding norm quotient obeys

    ((3/2)_m/m!)²/H_{2m}≤1.

After (5), this follows from the positive margin
3(2m+2)(3m+1)−2(2m+1)(4m+3)=2m²+4m. Thus each squared normalized
X coefficient is at most

    |M_X(−i2τ)|²≤9π coth(2πτ)/(32τ).                 (7)

The exact rational identities in these bounds are included in
`FrontBounds.lean`. The orthogonal-polynomial and integral inputs remain
paper proofs; the formal file does not assert their formalization.

## 4. From branch degree to spherical angular degree

Let Π_{≤K} denote orthogonal projection onto spherical harmonics of degrees
at most the nonnegative integer K. The clock is invariant under four
independent complex-coordinate rotations. Torus averaging commutes with
Π_{≤K}, so only rotation-invariant polynomials contribute. Every such
polynomial is a polynomial in U₁,…,U₄ of total degree at most floor(K/2).

After the substitution (1), its degree separately in X,V,W is at most
floor(K/2). The low angular space is therefore a subspace of the tensor
product of these three polynomial spaces. Orthogonal projection onto a
subspace has no larger norm than projection onto the containing space.
Only even branch degrees occur, leaving m≤M=floor(K/4). Independence
then makes the tensor projection's squared norm a product of three sums
of squared coefficients. Applying (6) and (7) proves

    ||Π_{≤K}g_t||₂² ≤ min(1,
      16π³ (floor(K/4)+1)³/t³ ·coth(πt/4)coth²(πt/8)). (8)

This is uniform in K and t>0. It is an upper bound from a containing tensor
space, not an equality for the spherical projector.

In particular, if K(t)=o(t), the right side tends to zero. To retain any
fixed positive fraction ε of the actual clock's L² mass, a necessary
asymptotic condition is

    liminf K(t)/t ≥ (4ε/π³)^(1/3),                   (9)

where the retained-mass condition is assumed for all sufficiently large t.
For example retaining half the mass requires asymptotic ratio at least
(2/π³)^(1/3), about0.401. The bound is not claimed optimal.

This supplies a quantitative height-dependent dimension law. A fixed-degree
or polylogarithmic-degree truncation loses asymptotically all clock mass,
even though a degree32 component is present at every nonzero height.
The decay exponent3 in (8) comes from the three independent geometric
coordinates. The angular resolution needed for a fixed mass fraction grows
at least linearly with height, not merely with log t.

## 5. Consequence for the current discovery program

The first interacting degree32 is an exact onset, not a complete carrier
for high-height transport. The full discrete shell-clock response found in
`clock/` does not decay with height in long-window mean square. Its survival
therefore cannot be explained by retaining only finitely many spherical
degrees of the input clock. The next section supplies the finite-dimensional
evaluation bound needed to make this statement about the actual discrete
response. Point evaluation is not bounded on unrestricted L².

Equation(8) gives a concrete resolution cost for a growing-degree construction.
It does not bound G_X(t), prove cancellation between primes, or infer that
every escaping high mode is noncommuting. The successful next estimate must
accommodate angular degrees comparable to height as well as the arithmetic
product-depth and energy-resolution scales recorded in V110.

## 6. A pointwise bound for the low angular part of the actual commutator

Let P_p be the probability-normalized spherical rotation sum. Since Q is
homogeneous of degree zero, its evaluation under these operators agrees
with the unscaled path convention in `clock/NOTE.md`. Each P_p is an L²
contraction and preserves every spherical harmonic degree. Let

    F_low(t)=[P₂,P₃]Π_{≤K}g_t(y),

where the old witness y is normalized to the unit sphere. The total
dimension of harmonics up to K on S7 is

    D_K=binom(K+7,7)+binom(K+6,7).

The addition theorem, with spherical probability measure, says that point
evaluation on this space has norm sqrt(D_K). Therefore

    |F_low(t)|≤2 sqrt(D_K) ||Π_{≤K}g_t||₂
      ≤8π^(3/2) sqrt(D_K)(floor(K/4)+1)^(3/2)t^(−3/2)
                    ·sqrt(coth(πt/4)) coth(πt/8).      (10)

In particular this is O((K+1)^5/t^(3/2)), uniformly in the unit evaluation
point. If K(t)=o(t^(3/10)), including any fixed polylogarithmic cutoff,
F_low(t) tends to zero. The exponent3/10 is sufficient for this estimate;
it is not claimed to be a sharp pointwise threshold.

Define the remaining response F_high=F−F_low, with the full F from the
exact signed histogram. Let S=30739/65840947200 and H₀=9949664. That
histogram proves average_[T−H₀,T+H₀]|F|²≥S/2 for every center T.
For any fixed polylogarithmic K(t), (10) is uniformly small on such windows
as T→∞. The reverse triangle inequality in normalized window L² gives

    sqrt(average |F_high|²)
       ≥sqrt(S/2)−sup_[T−H₀,T+H₀]|F_low|.

Consequently every sufficiently high such window has

    average |F_high|²≥S/4.                           (11)

This is a precise link between the persistent arithmetic clock response
and angular degrees beyond every fixed polylogarithmic cutoff. It does
not infer that degree proportional to t is necessary for a pointwise
response: that stronger linear scale in (9) concerns retained L² mass.
Neither (10) nor (11) is a pointwise bound for the ordinary prime sum.
