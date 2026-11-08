# Uniform natural return conditioning throughout a polylogarithmic desert

2026-10-29. An elementary paper proof. No Remez theorem, fitted height
decay, or external oscillatory-integral estimate is assumed. Constants
below are absolute, finite, and unevaluated; the exponents are deliberately
conservative. The result controls the positive amplitude in the exact
natural carrier, not a prime sum.

Use the definitions of `NATURAL_READOUT.md`. The theorem is

    | ||B_p g_t||²−L_p | ≤ C (p^1279/|t|)^(1/421),
    L_p=(1/r_p)Σ_α n_α²≥2,   |t|≥1.                    (1)

Thus for every fixed a>0, uniformly over p≤(log|t|)^a, the natural return
amplitude is at least1 for sufficiently large |t|. In particular division
by that amplitude costs at most1 throughout this asymptotic range. This
is stronger than interchanging a collection of fixed-prime limits.

## 1. An elementary polynomial sublevel estimate

For each fixed n,d there is C_(n,d) such that a real polynomial P in n
variables, of degree at most d in each variable and with maximum absolute
monomial coefficient at least δ>0, satisfies

    meas{x∈[-1,1]^n:|P(x)|≤ε}
       ≤ C_(n,d) (ε/δ)^(1/(nd))                          (2)

when 0<ε≤δ. For ε>δ the same form holds after increasing the constant.

For n=1 let E be the sublevel set, of measure m>0. Greedily choose d+1
points in E at pairwise distance at least m/[2(d+1)]: after d choices,
the excluded intervals have total length less than m. Lagrange
interpolation at those points expresses every coefficient of P as a sum
of d+1 terms bounded by C_d ε m^(-d), because all nodes lie in [-1,1].
Thus δ≤C_d ε m^(-d), proving (2). For d=0 the assertion is immediate;
the proof here uses d≥1, allowing lower-degree polynomials as well.

Inductively write P(x',s)=Σ_k P_k(x')s^k and choose k for which P_k has
a coefficient of magnitude at least δ. Outside a set of x' of measure
at most C η^(1/((n−1)d)), induction gives |P_k(x')|>ηδ. For every such
x', the one-dimensional result bounds the s-sublevel measure by
C(ε/(ηδ))^(1/d). Fubini and

    η=(ε/δ)^((n−1)/n)

give (2). All constants depend only on n,d. This proof requires neither
a bound on the other coefficients nor a norm-equivalence theorem on
arbitrary measurable sets.

## 2. Arithmetic separation of distinct shell phases

For x∈S_p put Q_x(y)=N(L_x y)/p^4=Q(R_x y) on the unit sphere. Every
octavian has original rational coordinates in (1/12)Z^8, the original
multiplication table is integral, and the degree-eight field norm has
integer coefficients in that original coordinate basis. Consequently

    Q_x∈(12^8 p^4)^(-1) Z[y_1,...,y_8].                (3)

For two distinct such polynomials form, first in the original coordinates,

    F=Q_z ∇Q_x−Q_x ∇Q_z.

This nonzero homogeneous vector polynomial has degree15 and coefficients
in (12^16 p^8)^(-1)Z. It cannot be identically zero: otherwise the ratio
Q_x/Q_z is constant on an open positive region; polynomial continuation
and their equal sphere maximum1 imply Q_x=Q_z.

Pass now to orthonormal real coordinates. The change of coordinates and
its action on the finite-dimensional space of vector polynomials of
degree15 are fixed and invertible. Norm equivalence on this fixed space,
and the coefficient lower bound just proved, give

    max_(j,y∈S7)|F_j(y)| ≥ c p^(-8).                    (4)

Here and below F denotes Q_z∇Q_x−Q_x∇Q_z in orthonormal coordinates;
the fixed metric change is absorbed into c. The supremum on the sphere
is a norm on homogeneous polynomials, which explains the norm-equivalence
step. This is a finite-dimensional compactness statement independent of p.

Because Q_x,Q_z are rotations of one fixed polynomial, their coefficients
and every fixed finite collection of derivatives have uniform bounds.
The same holds for F and its first derivatives. Moreover

    y·F(y)=8Q_zQ_x−8Q_xQ_z=0,                           (5)

so F is already tangent to the sphere.

Choose a component realizing (4). Its odd homogeneity implies that its
absolute supremum occurs on each closed hemisphere. On either hemisphere
use stereographic coordinates w∈R7, |w|≤1. The component has the form

    F_j(y(w))=P(w)/(1+|w|²)^15,

where P has total degree at most30. Its maximum coefficient is at least
c' p^(-8): its supremum on the unit ball is at least the component's
hemisphere supremum, and that polynomial supremum is bounded above by a
fixed multiple of its maximum coefficient. The stereographic density is
bounded on the unit ball. Applying (2) on the enclosing cube with n=7,
d=30 therefore gives

    μ{|F|≤ε} ≤ C (p^8 ε)^(1/210).                       (6)

The factor (1+|w|²)^15 is at most2^15 and is absorbed into C. The two
hemispheres cover the sphere, up to their common null boundary. Thus no
coordinate region is left without a quantitative lower coefficient.

## 3. Integration by parts without crossing a clock singularity

Let h=φ∘R_x−φ∘R_z=−(1/8)log(Q_x/Q_z). On the common positive region,

    ∇_S h=−F/(8Q_xQ_z).

Choose a fixed smooth scalar cutoff χ that is0 below1 and1 above4, and
write χ_ε(y)=χ(|F(y)|²/ε²). On its support the tangent vector field

    V=−8 Q_xQ_z F/|F|²

satisfies V·∇h=1. The uniform polynomial derivative bounds give

    |V|≤C/ε,   |div_S V|≤C/ε²,
    |∇χ_ε|≤C/ε on its transition region,
    ||div_S(χ_ε V)||_1≤C/ε²,                            (7)

for 0<ε≤1. For the derivative of F/|F|², use the bound C|∇F|/|F|²;
the cutoff derivative has |F|≤2ε on its support. The derivative of Q_xQ_z
is uniformly bounded. These facts give precisely the ε^(-2) bound.

There is no hidden boundary-domain assumption. Every Q_x is nonnegative
on real space, so ∇Q_x vanishes at its real zero set. Therefore either
Q_x=0 or Q_z=0 implies F=0. The cutoff vanishes on a neighborhood of all
these singular sets. Hence χ_ε e^(ith) and χ_ε V e^(ith) extend smoothly
by zero, and ordinary integration by parts on the closed sphere applies.
It yields

    |∫χ_ε e^(ith)dμ|≤C/(|t|ε²).

The complementary integral has absolute value at most μ{|F|≤2ε}. Thus

    |∫e^(ith)dμ|
       ≤C[(p^8 ε)^(1/210)+1/(|t|ε²)].                  (8)

For |t|≥p^16 choose ε=p^(-8/421)|t|^(-210/421). Both terms are bounded by

    C (p^16/|t|)^(1/421).                               (9)

For 1≤|t|<p^16 the same final bound follows from the trivial integral
bound1 after increasing C. This proves (9) for all |t|≥1 and every
distinct pair of same-prime rotated Q-polynomials.

## 4. Sum the full shells and retain the positive diagonal

Expanding the actual norm gives

    ||B_p g_t||²=(1/r_p) Σ_(x,z∈S_p)
          ∫exp(it[φ(R_x y)−φ(R_z y)])dμ.

The pairs with identical polynomials contribute exactly
L_p=Σ n_α²/r_p. The remaining at most r_p² pairs satisfy (9), so

    | ||B_p g_t||²−L_p |
      ≤ C r_p (p^16/|t|)^(1/421)
      ≤ C (p^1279/|t|)^(1/421),                         (10)

using r_p≤270p³ for p≥2 and 1279=3·421+16. Since L_p≥2 by antipodal
multiplicity, the right side at most1 implies ||B_p g_t||²≥1.
For every fixed a, the error is uniformly at most

    C [ (log|t|)^(1279a)/|t| ]^(1/421)

over p≤(log|t|)^a, and this tends to zero. This proves the uniform desert
conditioning claim (1). No finite-height numerical threshold is asserted.

In fact the proof gives the stronger range p≤c|t|^(1/1279), with an
absolute sufficiently small c>0: choose c so that C c^(1279/421)≤1.
No explicit numerical value of c is claimed.

The argument supplies an explicit positive power of height, obtained
from arithmetic coefficient separation and bounded polynomial degree.
It does not estimate a signed sum of return numerators across primes.
Those numerators still carry the ordinary phases whose cancellation is
the unresolved gate. This result removes one concrete conditioning
obligation for their natural scalar readout.

`uniform_constants.py/json` independently checks the original integral
field-norm polynomial, the fixed octavian coordinate denominator, and
the exact optimization exponents. It has835 norm monomials. The analytic
proof above, rather than that finite certificate, supplies the universal
sublevel and oscillatory bounds.
