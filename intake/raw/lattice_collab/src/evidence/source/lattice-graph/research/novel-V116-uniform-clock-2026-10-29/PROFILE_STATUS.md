# Actual clock-profile separation: Lean status

2026-10-29. Completed modules: `ProfilePolynomials.lean` and
`CrossGradientRigidity.lean`. Final validation is
`profile_cross_final.log`: both compile at default Lean limits, and the
printed endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
No sampled polynomial values, supplied separation assumption, new axiom,
admitted result, or native decision shortcut is used.

For an original scaled integral vector \(k\), define the integer polynomial

\[
 P_k(Y)=N\bigl(k\star Y\bigr)\in\mathbb Z[Y_0,\ldots,Y_7],
 \qquad D_n=12^8n^4,\qquad Q_{n,k}=P_k/D_n.
\]

Here `star` and `fieldNormPoly` are the actual original coordinate formulas
imported from the audited V115 algebra. The vector \(k\) represents the
physical octavian \(k/12\). The polynomial definitions call those formulas
over the polynomial coefficient ring; they do not replace them with fitted
or enumerated data.

The following statements are proved.

- `rawClockPolynomial_eval`: evaluating \(P_k\) over the reals gives
  `fieldNormPoly (star (castZ k) y)` exactly.
- `normalizedClockPolynomial_eval_physical`: for every \(n\ge1\) and
  \(k\in\texttt{shell }n\), evaluating \(Q_{n,k}\) gives
  `fieldNormPoly (leftRotate (physicalVec k) y)` exactly, for every original
  real coordinate vector \(y\).
- The raw and normalized profiles are homogeneous of degree eight and
  have total degree at most eight. Every normalized coefficient is an
  integer divided by \(D_n\).
- For
  \[
  F_i=Q_{n,l}\,\partial_iQ_{n,k}
      -Q_{n,k}\,\partial_iQ_{n,l},
  \]
  `clockCrossGradient_integer_form` proves that the entire polynomial is
  an integer polynomial divided by \(D_n^2=12^{16}n^8\). Each component is
  homogeneous of degree fifteen and has total degree at most fifteen.
- `normalizedClockPolynomial_eq_iff_collision` identifies polynomial
  equality with the actual collision relation used in the complete-shell
  normalization.
- `clockCrossGradient_zero_iff_collision` proves, for two actual members
  of the same positive shell, that all eight components \(F_i\) vanish
  exactly when their clock profiles collide.
- Consequently `clock_noncollision_coefficient_separation` proves the
  unconditional arithmetic separation theorem
  \[
  n\ge1,\quad k,l\in\texttt{shell }n,\quad
  \neg\texttt{clockCollision}(k,l)
  \quad\Longrightarrow\quad
  \exists i,\alpha:\quad
  |[Y^\alpha]F_i|\ge(12^{16}n^8)^{-1}.
  \]

The nonvanishing converse is algebraic. Restriction to every affine line
gives univariate polynomials with zero Wronskian. Dividing out their gcd
reduces them to coprime polynomials whose derivatives vanish, hence to
constants. This proves a global cross-value identity without dividing by
polynomial values at possible zeros. `ClockMaximum.lean` then supplies the
actual normalized profiles' common attained maximum one, forcing the
proportionality scalar to equal one.

`clockCrossGradient_radial_zero` also proves
\(\sum_iY_iF_i=0\). In the original coordinates this says that the
differential covector annihilates the radial vector. Identifying its
entries with a gradient vector for the weighted octavian metric still
requires the inverse-metric/orthonormal-coordinate bridge.

This completes the arithmetic noncollision/separation input. It does not
prove an oscillatory integral bound, a sphere-gradient lower bound, or
signed cancellation in the original
Mangoldt gate. In particular the coordinate change, sphere-chart
separation and Jacobian bounds, and integration-by-parts argument remain
separate obligations.

Checkpoint update: the separate `PolynomialSublevelInduction.lean` now
proves the seven-variable degree30 Lebesgue-box rate1/3840. Its independent
review is in `REVIEW-mathematics.md`. Applying it to the actual sphere-chart
coefficients remains an obligation of the oscillatory argument.
