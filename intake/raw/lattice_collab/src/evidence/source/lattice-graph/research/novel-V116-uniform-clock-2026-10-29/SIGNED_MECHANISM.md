# Signed mechanism check: what the subdimensions still have to supply

2026-10-29. This bounded branch audited the actual RH target and tested the
next signed implication against the existing subdimension objects. It
did not discover or prove a new signed upper bound. The new completed
Lean result is the scoped fixed-kernel theorem in `FixedHeightDefect.lean`;
the existing actual-zeta endpoint was independently compiled unchanged.

## The useful concrete operator is already connected to the gate

V115 proves, for the complete norm-n shell and its physical k/12 lifts,

    fullNormRatioReturn(n,t) = exp(-it log n) A_n(t),
    A_n(t) = ||B_n g_t||² ≥ 0.

Here g_t is the actual eighth-level field-norm clock, and B_n uses every
lift with normalization r_n^(-1/2). The collision normalization L_n is
defined independently by equality of the actual rotated norm profiles;
L_n≥2 is proved. Consequently the actual Mangoldt-weighted return is

    H(X,t) = sum_n w_n(X) [A_n(t)/L_n] cos(t log n).

The current formal error bound is

    |H(X,t)-G(X,t)| ≤ (1/2) sum_n w_n(X)|A_n(t)-L_n|.   (1)

The finite sums and weights here are the actual ones, including prime
powers. A uniform oscillatory proof controlling the right side would
make H a faithful geometric realization of G in the desert. It would not
bound H, hence would not yet prove the signed gate. This is a useful
transfer step precisely because it keeps the missing estimate visible.

## The source and covariance do not supply the missing upper bound

The V114 paper source construction locates a nonzero degree32 signed
normal-plane tensor, with every lower tensor balanced. Its analytic
first-degree theorem is not yet fully formalized, and its small Lean
Jacobi certificate must not be used as if it formalized the source.
The construction establishes an interaction channel and a positive source
energy. A lower bound for the energy of one commutator is not an upper
bound for a signed sum over the complete arithmetic cutoff.

The V114 paper word-state model supplies a more direct test. In its coset
representation the collision-normalized return operators satisfy

    D_n delta = delta + u_n,
    <u_n,delta>=0,
    ||sum_n c_n D_n delta||²
       = (sum_n c_n)² + ||sum_n c_n u_n||².              (2)

For the actual coefficients c_n=w_n(X)cos(t log n), the first term is
exactly G(X,t)². Thus positivity, a lower bound for the covariance, or a
lower bound for the norm on the left proves no signed upper bound. An
upper estimate for that same left side would be useful, but the estimate
must be proved without using G or an equally difficult signed scalar
component as an input. The state is also explicitly nontracial, so
cyclic word rearrangement cannot manufacture a trace estimate.

The prospective covariance/commutator mechanism therefore fails its
present decisive check: it has no independent upper estimate for (2).
This does not rule out a new upper estimate based on arithmetic path
structure; it prevents claiming one from the positive identities alone.
No extra generic identity has been counted as a new cancellation theorem.

## The next RH-facing proof choice is explicit

There are two different possible interfaces, and their quantifiers must
be retained throughout the next proof.

1. Keep the growing-height desert gate. Prove its signed upper bound for
   each fixed polylogarithmic exponent A, then separately prove a valid
   actual-zeta implication to RH with exactly those hypotheses. The local
   `[DERIV]` assertion is not that proof. In particular, a fixed-zero
   contribution cannot simply be asserted to violate the gate at
   arbitrarily large heights: the new kernel theorem shows the displayed
   fixed contribution tends uniformly to zero in precisely this range.

2. Use the freshly verified Mellin endpoint. At one fixed t, prove for
   every ε>0 the **compensated, untapered, two-sided** bound
   `psum(symTwist(vonM-1,t)) = O(x^ε)` as x tends to infinity. This implies
   Mathlib's RH directly, with no additional zero-isolation bridge.
   Current large-t oscillatory estimates with error growing polynomially
   in n do not supply it: at fixed t they deteriorate as the cutoff grows.

The second interface is clearer logically, not known to be easier.
Compensation removes zeta's actual pole; it is essential, as the freshly
compiled `false_of_twisted_bound_vonMangoldt` theorem confirms. Merely
rewriting this fixed-height sum using the zero-height shell-return
calibration would reproduce the same arithmetic sum and is not a new
mechanism.

The concrete next signed obligation is therefore an upper estimate that
uses both the original arithmetic coefficients and the actual height
relation, not only subdimension energy, finite-group symmetry, or a
positive norm. None is supplied in this branch. The audit prevents the
uniform-clock formalization from being mistaken for either that estimate
or the missing RH implication.
