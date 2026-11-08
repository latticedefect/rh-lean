# Independent review: actual phase and localization

Reviewer: root; author: desert_norm_transfer. Reviewed PolynomialDifferential,
PhaseDifferential, PhaseCutoff and EscapeOscillation. Semantic review passes;
final build and axiom evidence are recorded separately.

Polynomial induction proves the analytic differential of the actual polynomial
evaluation using Euclidean coordinate projections. The overlap conjugates its
first clock, so the phase is (log q_k-log q_l)/8 and its differential is
+F/(8q_kq_l). The integrand equality is pointwise, including total Real.log
values at zero. Differential statements explicitly require nonzero profiles.

Actual complete-shell profiles are globally nonnegative. Fermat's theorem at
their zero minima proves vanishing derivatives; either profile zero forces
F=0. The proof does not assume the logarithm is smooth at zero.

The scalar bump complement is zero on |u|<=1 and one on |u|>=4. Thus the
actual cutoff is zero on ||F||<=epsilon and one on ||F||>=2epsilon. Its quotient
by u is globally smooth by local vanishing. The escape field equals
8q_kq_l*chi*F/||F||^2 on its valid domain, with the correct positive sign, a
smooth total extension and Dphase(V)=chi. Its radial inner product is zero.

The localized oscillation and escape coefficients times the exponential are
globally smooth because they vanish on neighborhoods of profile zeros. The
coefficients (x_i V_j-x_j V_i)/2 match the full ordered-pair frame factor2.
The complex derivative has the amplitude term plus i*t*a*Dphase. Both
coefficient and oscillatory derivatives vanish at profile zeros.

No uniform derivative-size bound, pair decay, signed bound or RH conclusion
follows from these modules alone. No custom smoothness or IBP premise is used.
