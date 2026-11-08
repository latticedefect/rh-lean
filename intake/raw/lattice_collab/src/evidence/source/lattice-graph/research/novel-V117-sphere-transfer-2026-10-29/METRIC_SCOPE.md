# V117 metric bridge: exact scope

`MetricPolynomialSeparation.lean` compiles under `sh check.sh
MetricPolynomialSeparation` with the unchanged default Lean limits. The saved
`metric_check.log` is empty and the command exited 0. Root owns the separate
fresh-build manifest and axiom audit; this note does not replace that evidence.
No previous validated source was changed.

The metric is the existing one: original coordinates have weights
`D = (1,2,3,6,1,2,3,6)`, and orthonormal coordinates map back by
`a_i = 1/sqrt(D_i)`. The module proves all of the following, without assuming a
sphere estimate or a pair-overlap bound:

- `diagonalPolynomialScale_coeff`: substitution `X_i ↦ a_i X_i` multiplies
  coefficient `m` by `∏ a_i^(m_i)`.
- `diagonalPolynomialScale_pderiv`: its exact polynomial chain rule is
  `∂_i(P(aY)) = a_i (∂_i P)(aY)`.
- `orthonormalClockPolynomial_eval_physical` and
  `orthonormalClockPolynomial_eval_sphereProfile`: the resulting profile is
  the actual physical `k/12` left rotation and the existing probability-sphere
  profile, respectively. This is not a replacement polynomial.
- `orthonormalClockCrossGradient_covector`: the cross-gradient of these
  orthonormal profiles is `a_i F_i(aY)` in component `i`, with `F` the V116
  original-coordinate cross-gradient.
- `orthonormalClockCrossGradient_homogeneous` and its total-degree corollary:
  every component is homogeneous of degree 15, including the zero polynomial.
- `orthonormal_clock_noncollision_coefficient_separation`: for every `n≥1`
  and every noncolliding pair from the actual complete shell, some component
  and coefficient satisfy

      |coeff_m Forth_i| ≥ (6^16 12^16)^(-1) n^(-8).

  This uses the already proved V116 integer separation. The deliberately
  coarse fixed loss `6^16` comes from fifteen monomial factors and one covector
  factor, each at least `1/6`. The original homogeneous coefficient must have
  degree 15; this is proved before applying the bound.
- `orthonormalClockCrossGradient_inner_radial`: the evaluated Euclidean
  vector satisfies `⟨v,Forth(v)⟩=0` for every Euclidean vector `v`. It follows
  from the transformed polynomial Euler identity and the actual Euclidean
  inner-product formula.

The polynomial chain rule and Euclidean radial orthogonality are complete.
This module does **not** identify a logarithmic phase's Fréchet derivative
with a sphere gradient, establish a sphere supremum lower bound, transfer
coefficients to stereographic numerators, compare chart and sphere measures,
or prove a small-gradient, oscillatory, uniform-return, signed-gate, or RH
estimate. Those links remain distinct obligations.
