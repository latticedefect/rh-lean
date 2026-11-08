# V113 — a natural return with uniform desert conditioning

2026-10-29. Continued local discovery from V112, using the original
octavian multiplication and the actual field-norm clock. No web survey
or height search was used. The results below are new within this project;
no claim of worldwide priority is made.

The main advance is an exact ordinary-clock readout whose denominator
stays bounded away from zero throughout every fixed polylogarithmic
desert. The construction also extends to prime powers, so it transports
the complete gate sum. The estimate for that signed sum remains open.

## 1. Two steps of the eighth-root clock give the ordinary prime phase

Let S_p be the complete norm-p octavian shell, r_p=240(p³+1), and

    R_x y=(x/√p)⋆y,
    B_p f=r_p^(−1/2) Σ_(x∈S_p) f∘R_x,
    Q=N_K/N_oct⁴,   g_t=Q^(−it/8) on probability S7.

The full-cone field clock is F_t(w)=N_K(w)^(−it/8). Its natural two-step
return is

    R_p(t)=(1/r_p) Σ_(x,z∈S_p) ∫ F_t(z⋆(x⋆y))/F_t(y) dμ(y).

The exact identity, at the original height t, is

    R_p(t)=p^(−it) A_p(t),    A_p(t)=||B_p g_t||₂²>0.       (1)

Norm homogeneity supplies p^(−it); inverse closure of the complete shell
makes B_p self-adjoint and supplies the squared norm. The normalization
is 1/r_p for r_p² paths. Every lift is retained.

Strict positivity at every height follows from the constant mode:

    A_p(t)≥r_p|m(t)|²,
    m(t)=6·256^(−it/8) Γ(1−it/8)^4/Γ(4−it/2)≠0.

Thus R_p/|R_p|=p^(−it) exactly, including at t=0. This uses the natural
clock, rather than a state constructed to interpolate prescribed phases.

There is now a uniform bound, not just separate fixed-prime limits.
Group the lifts by their global polynomials Q∘R_x, with multiplicities
n_α, and put L_p=Σ_α n_α²/r_p. Antipodal pairs imply L_p≥2. Then

    |A_p(t)−L_p|≤C(p^1279/|t|)^(1/421),    |t|≥1.         (2)

For every fixed a>0, A_p(t)≥1 uniformly over p≤(log|t|)^a once |t| is
sufficiently large. The proof even gives p≤c|t|^(1/1279), with absolute
unevaluated c>0. No finite numerical threshold is claimed.

The mechanism is arithmetic separation of the rotated degree-eight
polynomials. In the original rational coordinates their denominators
divide 12^8p^4. The nonzero degree-15 cross-gradient of two distinct
polynomials therefore has size at least a constant times p^(−8).
An elementary polynomial sublevel argument and integration by parts give
the bound. A cutoff avoids the logarithmic singularities; the proof
does not assume g_t belongs to H1.

Proofs: [natural readout](readout/NATURAL_READOUT.md) and
[uniform return](readout/UNIFORM_RETURN.md).

## 2. The complete gate has a fixed-normalization transport

The same construction works for every integer n≥2, with
r_n=240σ₃(n)≤300n³. Neither arithmetic separation nor the analytic proof
requires n to be prime. Define R_n,A_n,L_n accordingly. For the actual
gate weights

    w_n(X)=Λ(n)n^(−1/2)(1−log n/log X),
    H_X(t)=Re Σ_(2≤n≤X) w_n(X) R_n(t)/L_n,

one obtains

    |H_X(t)−G_X(t)|
       ≤C |t|^(−1/421) X^(1/2+1279/421) log X.            (3)

Consequently H_X(t)=G_X(t)+o(1), uniformly throughout every fixed
polylogarithmic range. This includes every prime power in G_X. L_n is
arithmetic and independent of height, so (3) does not divide by a
height-dependent measured amplitude.

The remaining concrete target is now

    H_X(t)≤(1/2)log(t/2π)+C_δ,
    X≤(log t)^(1/δ),

at each sufficiently large height. Proving it would transfer to G by
(3). The current results do not prove this inequality. Individual
positive amplitudes and bounded division costs do not control the
signed sum. See [the complete transfer](readout/GATE_TRANSFER.md).

## 3. Four exact binary subdimensions select the one-step response

A normalized left multiplication preserves Q globally exactly when its
lift lies in one of four real planes. Their intersections with the
octavian lattice have these norm forms:

| Plane in the original field coordinates | Integral norm form |
|---|---|
| span{1,i√6} | u²+6v² |
| span{√3,i} | u²+uv+v² |
| span{√6,i√3} | u²+2v² |
| span{√2,i√2} | u²+v² |

The number m_p of preserving lifts is the sum of their four representation
counts. Thus ⟨g_t,B_p g_t⟩→m_p/√r_p. For shells 1,2,3,5 the counts are
14,6,10,8 respectively. All four forms miss primes 23 modulo24; the
two-step return (1) retains those primes with positive amplitude.

This is a universal classification from the disjoint block structure of
the original multiplication table. Exact lattice conditions, primitive
intersection checks, and complete cached shell counts support it. It is
not inferred from a finite list of examples.

## 4. The signed source has a positive angle kernel and fifteen balances

V112's nonzero source has the form D=Σ_A α_A ν_(A⊥), where A are real
two-planes, Σα_A=0 and Σ|α_A|≤8. Its potential is

    W=−(1/8)Σ_A α_A log||P_A y||².

For squared principal cosines a,b of two planes, define

    K(a,b)=E_θ Li₂(a cos²θ+b sin²θ).

Then

    ||W||₂²=(1/64)Σ_(A,B) α_Aα_B K(a_AB,b_AB).           (4)

Gaussian–Laguerre expansion turns (4) into a series of nonnegative
squared polynomial norms, with tail at most 1/N after N terms.
The degree32 cutoff forces exact identities

    Σ_A α_A ||P_A v||^(2n)=0,   0≤n≤15, all v∈R8.      (5)

The nonzero source therefore balances fifteen powers of its normal-plane
projections. Its positive norm series begins no earlier than n=16;
the first nonzero term is not yet identified. This measures finite L2
size without pretending that the source's infinite Dirichlet energy is
finite. See [the source kernel proof](SOURCE_KERNEL.md).

For the energy-free family x=a√2+bi, n=2a²+b², there is an elementary
closed formula for the global clock distortion:

    ||φ∘(L_x/√n)−φ||₂²
       =(1/8)log(n/(2a²))log(n/b²)>0,   ab≠0.            (6)

At x=√2+i this is log3·log(3/2)/8. Energy-free at the identity does
not mean preserving the full angular clock.

In fact this family's overlap has an exact all-height factorization
K_x(t)=J_t(c)²≥0, where c=(b²−2a²)/(b²+2a²) and J_t is a real pair
correlation with an absolutely convergent Legendre series. Two identical
unitary 2×2 blocks in the original multiplication produce this square.
Scalar zeros are not excluded. See [the two-block identity](clock/TWO_BLOCK.md).

## 5. The interaction survives every nonzero height, but not every sector

Distinct rotated Q-polynomials have linearly independent noninteger
powers on the sphere. The proof isolates their distinct complex linear
divisors by continuation around each divisor. Applied to the actual
clock, this proves

    [P₂,P₃]g_t≠0 in L2(S7) for every real t≠0,
    lim_(|t|→∞)||[P₂,P₃]g_t||₂²≥1/6,584,094,720,000.   (7)

It also identifies the finite symmetry orbit of g_t as exactly
Ind_H^Γ 1 at every nonzero height, strengthening V112's asymptotic
sector statement. Every fixed bounded L2 scalar reader of the commutator
nevertheless tends to zero at large height. A positive quadratic detector
retains its size. See [the monodromy proof](clock/MONODROMY.md).

The first interacting degree32 has a precise symmetry split: its
five-dimensional G-invariant part is entirely commuting, for every pair
of shells. Exact rational matrices decompose it into a cubic modular
block and an explicit quadratic companion. The degree32 noncommutativity
therefore lives in other symmetry sectors. Degrees34,36,38,40 also gave
zero commutators modulo65537; these four observations remain modular
evidence, not rational vanishing theorems. See [the invariant block](invariant/INVARIANT_BLOCK.md).

## Validation and scope

Twelve scoped algebraic certificates pass Lean4.28 with standard axioms
only, no sorry or raised limits. The universal analytic statements are
separately reviewed paper proofs, not claimed to be Lean formalizations.
Exact original-table certificates verify the plane classification, binary
distortion, two-block matrix, arithmetic denominators, and invariant
matrices. Independent fresh action checks use a second prime and three
new null points. [REFEREE.md](REFEREE.md) records the scope and reviews;
[VALIDATION.json](VALIDATION.json) records hashes and check outcomes.

No prior research input was changed. The next obligation is the signed
one-height bound in section2. The new transfer supplies its natural
subdimension realization and a vanishing error; it does not supply the
remaining cancellation or prove RH.
