# Independent review: finite cross-level cancellation test

Root reviewed `discovery/cross_level_projection.py` and its JSON certificate.
The input is the unchanged V120 `prime_power_projection.json`, whose actual
cut-coefficient enumeration and formal convolution recurrence were reviewed
in that release. This entire finite calculation remains **exact_external**.

At M=8 and degrees 2,4,8,16,24, the witness uses the composite frequencies
10,12,14,15,20. Root independently reconstructed each matrix entry from
V120's symbolic prime-log coefficients in Q[x]/(Phi_48), computed the
determinant using Sympy's matrix determinant rather than the worker's
elimination routine, and checked the saved polynomial Bezout identity

    u(x) det(x) + v(x) Phi_48(x) = 1.

All checks passed. Root also reran the full worker script and reproduced
its saved JSON byte-for-byte. Thus the matrix is nonsingular at any primitive 48th
root, including the intended complex root. These are five equations in
five arbitrary complex level weights, not extra equations obtained by
assuming those weights rational. Nonzero logarithm, square-root and taper
factors at these interior frequencies do not change the kernel. No
independence assumption about logarithms of primes is used.

The recurrence computes the **negative** logarithmic derivative -C'/C.
If ell(k) is the coefficient of the formal logarithm, its corresponding
coefficient is log(k)*ell(k). The symbolic logarithms here are formal
bookkeeping; neither evaluation of an analytic quotient on the critical
line nor a zero-free denominator is established.

Scope: at this cutoff, exact cancellation of these five composite
coefficients forces every fixed level weight to vanish, so it cannot also
preserve a nonzero original prime-power normalization. This is a finite
exact-cancellation obstruction. It proves no universal impossibility,
estimate, sign of the complete sum, prime-band density, or RH implication.
In particular it does not exclude bounded corrections or combinations
depending on frequency, height or nonlinear data.

The universal actual-object upper-prime-band theorem, if released, has its
own Lean source, audit and separate independent review. This calculation
must not inherit that theorem's evidence status.
