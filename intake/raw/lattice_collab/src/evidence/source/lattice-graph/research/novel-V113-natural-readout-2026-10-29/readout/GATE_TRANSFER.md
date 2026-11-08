# A linear natural-return transfer for the exact gate, including prime powers

2026-10-29. Paper corollary of `NATURAL_READOUT.md` and
`UNIFORM_RETURN.md`. This retains the actual height state and uses fixed
arithmetic normalization. It reduces the exact gate to a signed natural
return coefficient at the same height; it does not prove the remaining
upper bound for that coefficient.

## 1. The return theorem applies to every integer shell

For every integer n≥2 use the complete octavian shell S_n, and define

    r_n=|S_n|=240σ_3(n),
    R_x=L_x/√n,   B_n f=r_n^(-1/2) Σ_(x∈S_n) f∘R_x,
    A_n(t)=||B_n g_t||².

The complete-shell count is the established E8 theta coefficient. It gives

    r_n=240n³ Σ_(d|n)d^(-3)≤240ζ(3)n³≤300n³.            (1)

For the final elementary bound, sum the terms1 and1/8 and bound the tail
from k=3 onward by ∫_2^∞x^(-3)dx=1/8. Thus ζ(3)≤5/4.

Group x∈S_n by the distinct global polynomials Q_x=Q∘R_x, and let their
multiplicities be m_(n,α). Define the fixed positive rational number

    L_n=(1/r_n) Σ_α m_(n,α)²≥2.                         (2)

Every multiplicity is even because x and −x have the same polynomial.
No height enters this definition, and no enumeration of these classes
is required for the theorem.

None of the analytic proof of `UNIFORM_RETURN.md` uses primality. The
original-coordinate denominator for Q_x is12^8 n^4, the nonzero gradient
numerator has coefficient at least(12^16 n^8)^(-1), and the normalized
maps remain orthogonal. Replacing the prime-shell bound by (1) therefore
gives, with an absolute constant C,

    |A_n(t)−L_n|≤C |t|^(-1/421)n^(1279/421),  |t|≥1.    (3)

The full eighth-root return at the original height is

    R_n(t)=(1/r_n) Σ_(x,z∈S_n) ∫
          [N_K(z⋆(x⋆y))/N_K(y)]^(-it/8) dμ(y)
        =n^(-it) A_n(t).                                (4)

The equality follows because the endpoint is n R_zR_x y, its field norm
scales by n^8, and B_n is self-adjoint. Thus (4) includes every prime
power directly, without deriving it from a multiplicativity assumption
about the nonassociative shell operators.

## 2. Fixed arithmetic normalization gives the gate to a vanishing error

For X≥2 let the exact gate weights be

    w_n(X)=Λ(n)n^(-1/2)(1−log n/log X),   2≤n≤X,

where Λ is the von Mangoldt function, so prime powers retain their actual
weights. Define the linear natural-return observable

    H_X(t)=Re Σ_(2≤n≤X) w_n(X) R_n(t)/L_n.               (5)

Its normalization L_n is fixed arithmetic data, not the height-dependent
amplitude A_n(t). Comparing (4) with the exact gate

    G_X(t)=Σ_(2≤n≤X) w_n(X) cos(t log n)

and using L_n≥2 gives

    |H_X(t)−G_X(t)|
      ≤ C |t|^(-1/421) Σ_(2≤n≤X)
              w_n(X)n^(1279/421)
      ≤ C |t|^(-1/421) X^(1/2+1279/421) log X.           (6)

The second inequality is the elementary all-integer estimate
0≤w_n(X)≤(log X)n^(-1/2), followed by

    Σ_(2≤n≤X)n^(1279/421−1/2)
        ≤X^(1279/421+1/2).

The exact power of X is

    1279/421−1/2+1 = 2979/842.                           (7)

In particular, for every fixed a>0, the error in (6) tends uniformly to0
over 2≤X≤(log|t|)^a. For example it is at most

    C a |t|^(-1/421)(log|t|)^(2979a/842) log log|t|.      (8)

No averaging in t occurs. This is a comparison at each individual height.
All constants are absolute before specifying the polylogarithmic range;
no useful finite numerical threshold is asserted.

For the project's gate, take a=1/δ. An upper bound

    H_X(t)≤(1/2)log(t/(2π))+C_δ

uniformly for X≤(log t)^(1/δ) transfers to the same upper bound for G_X
with an additive constant enlarged by at most1 for sufficiently large t.
Conversely a gate bound transfers to H_X in the same way. The leading
coefficient1/2 is unchanged. Thus the remaining signed return obligation
is equivalent to the exact desert gate at this asymptotic precision.

## 3. A common actual-state operator formula

The operators

    D_n=B_n²/L_n

are fixed positive self-adjoint operators, and (3) says
<g_t,D_n g_t>=1+o(1) uniformly in every fixed polylogarithmic range.
Equation (5) has the exact common-state form

    H_X(t)=<g_t, K_X(t) g_t>,
    K_X(t)=Σ_(2≤n≤X) w_n(X) cos(t log n) D_n.            (9)

The state has norm1 and is the original field clock g_t, independent of
which n is read. The finite operator K_X(t) is self-adjoint. Formula (5)
defines the same observable directly through full field-norm ratios;
formula (9) displays its angular operator structure.

Positivity of the individual D_n does not bound this signed sum by the
archimedean speed. The cosine coefficients have both signs, and replacing
them by absolute values loses the cancellation required by the gate.
Even the uniform relation <g_t,D_n g_t>≈1 only makes (9) close to the
original gate sum; it does not produce an independent upper bound for it.

The completed transfer removes three concrete obstacles: missing prime
powers, height-dependent nonlinear normalization, and nonuniformity when
the shell parameter grows through the desert. What remains is a signed
estimate for (5) or (9) at one height. No such estimate is claimed here.

## Validation and scope

The only extra input beyond the reviewed uniform-return proof is the
established complete E8 shell count for all n. The divisor-sum bound,
normalizations, and summation exponent are proved above.
`uniform_constants.py/json` checks the exact rational exponents and
records the all-integer shell extension. No new shell enumeration,
height sample, web result, or Lean verification is used.
