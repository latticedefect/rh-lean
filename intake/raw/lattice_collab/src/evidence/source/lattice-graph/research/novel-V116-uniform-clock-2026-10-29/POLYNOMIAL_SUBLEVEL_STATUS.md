# Polynomial sublevel proof scope

This checkpoint proves a coefficient-uniform polynomial sublevel estimate in every finite dimension, including the seven-variable, degree-thirty case needed after rational stereographic substitution. It does not yet prove the stereographic coefficient bridge, sphere measure comparison, or oscillatory integral estimate.

For every n≥0 and d>0, the checked theorem `multivariate_sublevel_measure_le` gives

    volume {x ∈ [-1,1]^n : |P(x)| ≤ ε}
      ≤ K(d,n) (ε/δ)^(1/(2^n d)),

provided the total degree of the real multivariate polynomial P is at most d, ε>0, δ>0, and some coefficient has absolute value at least δ. The measure is ordinary Lebesgue measure on the finite real coordinate space. No sublevel bound, nonvanishing-fiber premise, asymptotic premise, or regularity premise is supplied by the caller.

The concrete theorem `seven_variable_degree_thirty_sublevel` has exponent 1/3840. This deliberately nonoptimal exponent is positive and degree/dimension uniform. It does not recover the sharper informal exponent 1/210. A later oscillatory argument may use the weaker exponent; no such argument is asserted by these files.

## Proof chain

`PolynomialSublevel.lean` proves the full one-variable estimate for ε≥0:

    length {x ∈ [-1,1] : |P(x)| ≤ ε} ≤ (C_d ε/δ)^(1/d).

The finite positive constant C_d is explicitly defined from coefficients of the fixed integer-grid Lagrange basis. The proof bounds coefficients by grid evaluations, selects d+1 quantitatively separated points from any set of sufficiently large length, and interpolates at those points. The polynomial-power form |coeff_k(P)|·length^d ≤ C_d ε is also checked.

`PolynomialSublevelFibers.lean` proves a genuine Fubini split for a measurable family of degree-bounded one-variable polynomials over an arbitrary finite measure μ. For any η>0 and a chosen coefficient, the product-measure sublevel set is bounded by

    2 μ{|coefficient|<η} + μ(univ) (C_d ε/η)^(1/d).

The first term is an actual coefficient sublevel set, not an assumption that it is small. The generic measurability premises are discharged for multivariate polynomials in the next module.

`MultivariatePolynomialSublevel.lean` defines the product of Lebesgue measures restricted to [-1,1], proves its mass is 2^n, identifies its sublevel measure with the polynomial-fiber product measure, proves total-degree inheritance, and passes a coefficient lower bound exactly into one coefficient polynomial. Its `cube_sublevel_split` is the displayed inequality for an actual polynomial in n+1 variables, with base mass 2^n and no caller-supplied measurability hypotheses.

`PolynomialSublevelInduction.lean` completes the dimension induction with η=δ·sqrt(ε/δ). An explicit envelope E(d,n,r) is proved first. It then proves

    E(d,n,r) ≤ K(d,n) r^(1/(2^n d))   for 0<r≤1,

with K(d,0)=1 and

    K(d,n+1)=2 K(d,n) + 2^n C_d^(1/d).

Both positivity and K(d,n)≥2^n are checked. The latter handles ε>δ by the box's total mass. The module proves that the product box measure is exactly ordinary Lebesgue measure restricted to [-1,1]^n, then states the final ordinary-volume theorem. The positive-threshold condition ε>0 is explicit; no ε=0 multidimensional endpoint is claimed here.

## Build and trust boundary

Build with the version-local helper in order:

    sh check.sh PolynomialSublevel PolynomialSublevelFibers MultivariatePolynomialSublevel PolynomialSublevelInduction

Only Mathlib and the preceding listed modules are imported. The final log is `polynomial_sublevel_induction_check.log`; the combined fresh source check is `polynomial_sublevel_all_check.log`. Default Lean limits are used. Audited endpoints print only `propext`, `Classical.choice`, and `Quot.sound`. There are no extra axioms, admissions, or native-evaluation shortcuts in these modules.

Remaining analytic dependencies for the original clock problem are the rational stereographic coefficient-separation bridge, sphere measure comparison, and uniform integration-by-parts/cutoff estimate. The completed algebraic coefficient separation in other V116 files is an input to those future geometric bridges, not silently identified with the coefficient bound of a chart polynomial. The signed desert inequality and RH are not consequences asserted here.
