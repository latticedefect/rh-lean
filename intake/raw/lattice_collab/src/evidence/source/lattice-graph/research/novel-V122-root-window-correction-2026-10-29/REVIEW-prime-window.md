# Independent review of the actual arithmetic window and sign

Reviewed on 2026-10-29 by the GeometricWindow worker. This review covers the root-authored arithmetic modules, not the reviewer's own geometric proof.

| Source | Reviewed SHA256 |
| --- | --- |
| PrimeWindow.lean | `0236d21ee81c76dee817acad40916db8f2a4e04ba49705c0940d52eec1cbc17b` |
| PrimeWindowSign.lean | `ad920e696a1676ff38e8b6c26497204a6471cb84d9e52420cff340a682c274ae` |

**Semantic result: pass.** Final source hashes must match these reviewed contents. Compilation, the central transitive axiom audit, and immutable-input validation are separate release evidence owned by root.

## Exact arithmetic window

`rootCutPairs_prime_window` starts from the original V120 pair set. Primality of p forces each factor of `p^d` to be a power of p. The two inequalities `p^u<=N<p^(u+1)` force both exponents at most u. Their sum is d, giving exactly `d-u<=j<=u` and the pair `(p^j,p^(d-j))`. In the reverse implication, the window bounds justify the natural subtraction and both original cutoffs. The outside-D factorization conditions hold because the only prime divisor is p and `p∈D`.

No rounding or continuous approximation replaces the integer window. It may be empty. No assumption that every member of D is prime is needed, and none is introduced. The condition `u<d` is explicit; the theorem does not inadvertently include the complete divisor range.

`rootCutCoefficient_prime_window` reindexes the unchanged coefficient through this exact image. Injectivity follows from injectivity of powers of the prime p, using the first coordinate. Each actual first-factor color is evaluated by V121's `rootColor_prime_power`. Thus the geometric sum is a proved expression for the existing arithmetic coefficient, not a new coefficient chosen to satisfy the sign theorem.

## Composition with the geometric sign

`rootCutCoefficient_prime_nonpos` covers every natural N with `N<p^d`, for prime `p∈D` and `d>1`. N=0 is handled directly as an empty original pair set. For N>0, the installed natural logarithm gives an integer u with the exact bounds `p^u<=N<p^(u+1)`; the product cutoff supplies `u<d`. If the interval `[d-u,u]` is nonempty, the geometric theorem applies with L=d-u and U=u: L>=1, U<d and L+U=d. Otherwise the finite sum is zero. This proves the nonpositive real part without presupposing which case occurs.

`rootCutCoefficient_outer_prime_nonpos` substitutes the original equal cut `N=M^d`. For every prime p>M, positivity of d makes `M^d<p^d`; hence the coefficient remains nonpositive at every degree d>1, including odd degrees. No upper restriction p<=M² is required: frequencies beyond actual support may have zero coefficients.

`positive_prime_coefficient_requires_full_cut` is the exact contrapositive: a positive real coefficient implies `p^d<=N`. This is a necessary condition. The theorem does not state an analytic bound or claim that admitting more divisors controls the height-dependent sum.

## Mixture and original-target scope

`nonnegative_root_mixture_outer_prime_nonpos` uses real nonnegative weights. It does not require their sum to be one, since a nonnegative linear combination preserves a nonpositive real part. It correctly makes no claim for signed or arbitrary complex weights. Each degree retains its own cut `M^(d i)` with one common M and the same prime p>M.

These results strengthen the earlier singleton-band obstruction: increasing root degree while retaining these equal cuts cannot by itself make an outer prime's actual coefficient positive. They do not give the sign of the coefficient times `cos(t log p)`, a bound for the full finite correlation, control of composite or prime-power corrections, an identity for a logarithmic derivative, the original Mangoldt/taper inequality, or an implication to RH. Any such further conclusion needs its own explicit theorem and quantitative input.
