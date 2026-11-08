# Independent review of the bounded kernel block and moving angular front

Reviewer: norm-transfer/clock agent, 2026-10-29. These constructions were
written by the dimensions agent and root, respectively. This review did
not author them. No web source was used.

## Kernel/KERNEL.md: pass at its stated scope

The operator normalizations are consistent. For a homogeneous degree32
harmonic, multiplication by a norm-n lift contributes n^16 times an
orthogonal pullback. Therefore T_n=n^-16 A_n is a sum of r8(n) unitaries,
and ||A_n||<=n^16 r8(n). Conjugation permutes each shell and gives the
inverse normalized rotations, so T_n and A_n are self-adjoint.

The standard modular Hecke matrix H2 is correctly kept separate from A2.
Its three disjoint sign-changing root intervals give three distinct real
eigenvalues. Every eigenvector has nonzero first coefficient: if that
coordinate vanished, the first matrix row forces the second to vanish,
and the second row then forces the third to vanish. Commutativity of the
modular Hecke operators consequently gives normalized simultaneous
Hecke eigenforms. This does not imply commutativity of the octavian
coefficient operators.

The beta formula and operator formula check algebraically. From

    beta(alpha)=(-alpha²+194184alpha+34416831456)/72

and sum Omega=A1, sum alpha*Omega=A2, sum beta*Omega=A3, apply the
Lagrange polynomial for one root alpha. The other roots have sum
139656-alpha and product alpha²-139656alpha-59208339456. Substitution
produces exactly

    Omega_alpha=[-72A3+(alpha+54528)A2
        +(alpha²-139656alpha-24791508000)A1]/P'(alpha).

These are fixed self-adjoint coefficient operators, not spectral
projections. Nothing in the proof requires idempotence, orthogonality,
or even linear independence of the three A_i.

An independent exact SymPy characteristic-polynomial calculation and
Fraction endpoint computation reproduced all three rational norm bounds,
their sum, and the strict inequality M0²<219²*60. The norm estimates use
only first-three-shell rotation bounds; the denominators are lower bounds
on products of distances between disjoint root intervals. The quadratic
numerator coefficient has its vertex outside all three intervals, so the
endpoint absolute-value maxima are valid.

Deligne's standard bound is used with the correct weight36 exponent:
2p^(35/2)/(p^16 sqrt(240(p³+1))) equals
(1/sqrt60)*sqrt(p³/(p³+1)). Thus ||B_p||<219 follows. The divisor bound
for composite n similarly gives ||B_n||<(219/2)d(n). These are bounds
across lifts of one shell, not estimates across a prime sum.

The four-prime operator relation was independently multiplied by its
coefficient matrix and gives zero exactly. The normalization targets
contain respectively sqrt15,sqrt105,sqrt210,sqrt1290, distinct squarefree
radicals with nonzero rational coefficients. Their rational linear
independence justifies the stated obstruction to a single reader. The
restriction to one common linear functional is essential and stated.
The dimension5085465 was also independently checked as
binomial(39,7)-binomial(37,7).

## ANGULAR_FRONT.md: pass, including the projection inclusion

The change of variables gives independent Beta(2,2), uniform, uniform
coordinates with Q=[4X(1-X)]²[4V(1-V)][4W(1-W)]. I checked the first
nontrivial Legendre and Gegenbauer coefficients directly; their constants
agree with the stated beta/Pochhammer formulas. The gamma-modulus
identities, recurrence bound a_m²<=1/(3m+1), and the three individual
coefficient estimates have the correct normalization.

For the main inclusion, the projection of the rotation-invariant clock
onto angular degrees<=K is itself invariant under each coordinate circle.
Average a polynomial representative over these circles; each surviving
complex-coordinate monomial has matching holomorphic and antiholomorphic
powers. It is therefore a polynomial in U of total degree<=floor(K/2).
Under U1=XV,U2=X(1-V),U3=(1-X)W,U4=(1-X)(1-W), each separate variable
degree is bounded by that same number. Hence the low angular invariant
space is contained in the full tensor product of the three degree-bounded
polynomial spaces. This is an inclusion, not an identification; orthogonal
projection onto the latter gives an upper bound on squared mass.

The clock factors are even under each variable's reflection, so only
branch degrees2m contribute and m<=floor(K/4). Independence makes the
containing tensor projection norm the product of the three coefficient
sums. Multiplying their constants gives

    (9pi/(32tau))*(pi/(3tau))²
       = pi³/(32tau³)=16pi³/t³,

with the stated coth factors. Thus the bound and necessary asymptotic
resolution K/t>=(4epsilon/pi³)^(1/3) are correct. The o(t) conclusion
concerns L² mass, and the note properly avoids converting it into a
pointwise or arithmetic-prime bound. In particular point evaluation is
not a bounded L² functional.

The proofs retain standard modular-form/orthogonal-polynomial inputs as
paper dependencies. Neither these checks nor the small Lean algebra
certificates formalize those entire analytic theorems.
