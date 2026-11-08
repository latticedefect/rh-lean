# Independent mathematical review of V116

Reviewer: `desert_dimensions`, 2026-10-29. This review covers the stable source statements and their mathematical/model meaning, not unfinished probes. I did not author or modify the reviewed proof modules. The review found no blocking mathematical or model mismatch in the endpoints below.

## Evidence and scope

Reviewed `ClockMaximum.lean`, `OscillatoryPairs.lean`, `ProfilePolynomials.lean`, `CrossGradientRigidity.lean`, `PolynomialSublevel.lean`, the completed dimension-reduction statements in `PolynomialSublevelFibers.lean` and `MultivariatePolynomialSublevel.lean`, and the final `PolynomialSublevelInduction.lean`. The proof chain was checked against the actual V115 `clockProfile`, physical coordinate scaling, shell rotations, and collision definitions.

The inspected successful logs are `clock_maximum_check.log`, `oscillatory_pairs_check.log`, `profile_cross_final.log`, `polynomial_sublevel_check.log`, `multivariate_polynomial_sublevel_check.log`, and `polynomial_sublevel_induction_check.log`. Their printed endpoint declarations report only `propext`, `Classical.choice`, and `Quot.sound`. The earlier profile linter warning is absent from the final combined profile/cross-gradient log. The standalone fiber log was empty when inspected; the successful multivariate log is the downstream evidence for its imported fiber dependency. The root's fresh prerequisite rebuild is the reproducibility check; this review does not represent a second independent compilation of every dependency. A direct source scan found no `sorry`, `sorryAx`, `native_decide`, custom `axiom`, or raised heartbeat/recursion limit in the reviewed modules.

## Actual maximum and scalar rigidity: pass

`ClockMaximum.lean:16` uses all four sign choices of the two real embeddings and proves their squared-modulus sum is exactly `4 * normSq u`. Together with the actual field-norm factorization and the four-term arithmetic/geometric mean inequality, line 32 proves

\[
F(u)\le N(u)^4.
\]

The coordinate unit has both norms exactly one. Consequently every rotated sphere profile is at most one and attains one at the inverse-rotated coordinate unit (`:70`). This is an attained maximum statement for the actual profile, not an assumed normalization.

The scalar-rigidity theorem (`:80`) correctly handles an arbitrary real scalar, including initially negative or zero scalars. Evaluating at the two maximum points and using profile nonnegativity forces the scalar to be one. It is therefore valid to remove scalar proportionality in the later algebraic separation proof.

## Complete-shell pair decomposition: pass

`OscillatoryPairs.lean:11` uses the actual `ShellIndex n`, actual normalized left rotations, the actual sphere clock at the same height `t`, and the V115 probability measure. Its orientation is conjugate of the first rotated clock times the second. On the positive-profile locus the phase is thus

\[
\exp\!\left(\frac{it}{8}(\log P_i-\log P_j)\right).
\]

This agrees with the orientation `P_j dP_i - P_i dP_j` in the polynomial modules; the sign is not reversed.

The amplitude is normalized by the square root of the shell cardinality before squaring. Its double-sum formula therefore has the factor `1/r_n`, not `1/r_n²` (`:24`). The collision count is the full number of ordered pairs. The subtype-to-finset conversion at line 51 does not discard representatives or antipodal pairs.

Collision implies that each corresponding overlap is exactly one (`:32`). This does not require deleting the zero set: the globally equal profiles give globally equal totalized clocks, whose norm is one. The converse is not claimed and would fail at height zero.

The exact result at line 77 is

\[
A_n(t)-L_n=\frac1{r_n}\sum_{i,j:\,P_i\ne P_j}\langle g_{i,t},g_{j,t}\rangle.
\]

The complex equality is an exact representation of the real difference. The triangle-inequality estimate at line 101 correctly gives `r_n E` from at most `r_n²` summands and the `1/r_n` prefactor. Line 135 applies the already-proved complete-shell bound `r_n ≤ 25^8 n^4` without importing a sampled shell count.

**Scope:** this proves the summation/reduction step. The bound on each actual noncolliding pair is still the explicit hypothesis `hpair` at lines 103–104 and 137–138. No unconditional decay in height or uniform polylogarithmic transfer follows from this module alone.

## Arithmetic separation of actual profiles: pass

The raw polynomial in `ProfilePolynomials.lean:17` is built from the imported actual multiplication and field-norm polynomial; its evaluation theorem connects it to those definitions. The scale is correct:

\[
P_{n,k}(y)=\frac{F(k\star y)}{12^8n^4}
          =F\bigl(L_{k/12}/\sqrt n\;(y)\bigr).
\]

The physical identity is proved at line 149, using membership in the complete shell. The denominator also agrees with `(144n)^4`; no additional factor of 12 or 144 is missing. Homogeneity is degree 8 for profiles and degree 15 for the cross-gradient. The exact integer form (`:168`) squares the denominator, so a nonzero integer coefficient yields

\[
|c|\ge (12^{16}n^8)^{-1}.
\]

The coefficient lower bound is uniform over the actual shell; it is not inferred from numerical nonzero samples.

`CrossGradientRigidity.lean:11` proves the univariate zero-Wronskian implication after dividing out a polynomial gcd. This avoids division by pointwise polynomial values. Restriction to every affine line has the proved chain rule (`:57`), so zero cross derivatives imply the global cross-value identity (`:105`), including at zeros. No connectedness assertion about a complement of divisors is needed.

At line 135, a maximum-one point of the second actual profile supplies a nonzero reference value. The cross-value identity gives global scalar proportionality on the sphere, and `ClockMaximum` removes the scalar. Therefore all cross-gradient components vanish **if and only if** the actual shell profiles collide. The final theorem at line 161 now genuinely proves that every noncolliding pair in every positive complete shell has a degree-15 cross-gradient coefficient of magnitude at least `(12^16 n^8)^−1`.

**Actionable terminology/next-proof caution:** `ProfilePolynomials.lean:255` proves `Σ y_i C_i(y)=0`. Precisely, the differential covector annihilates the radial vector. The coordinate entries `C_i` should not yet be identified with the tangent gradient vector for the weighted octavian metric. For metric matrix `W`, the associated vector is `W⁻¹C`, which is tangent to the weighted sphere; the Euclidean version requires the `weigh/unweigh` coordinate change. The current theorem is correct. The informal comment “tangent to radial dilations” should be interpreted as radial annihilation, and the metric/analytic bridge must be proved before applying a sphere gradient estimate.

## Polynomial small-value estimates: pass at the stated domains

`PolynomialSublevel.lean` proves, rather than assumes, the one-variable sublevel theorem. The separated-point construction is justified by interval length; Lagrange interpolation bounds values at the fixed integer interpolation nodes; the latter bounds every coefficient. The explicit constant depends only on the degree bound. The positive-degree restriction and coefficient lower bound correctly exclude a nonzero conclusion for the zero polynomial.

At line 199 the exact inequality is

\[
|a_k|\,\bigl|\{x\in[-1,1]:|P(x)|\le\varepsilon\}\bigr|^d
 \le C_d\varepsilon,
\]

and line 242 gives the expected `1/d` power bound from `|a_k| ≥ δ > 0`. All sets are bounded, so the real-valued measure cannot silently turn infinite measure into zero. The zero-measure and zero-tolerance cases are covered.

The fiber module correctly separates small-coefficient fibers from the others, charging the former at most the full interval length two. `MultivariatePolynomialSublevel.lean:87` then proves the exact cube inequality under the genuine product of restricted Lebesgue measures. The factors `2` and `2^n` are the interval and base-cube volumes, respectively, not probability-normalized volumes. Line 115 transports a chosen large coefficient exactly into a coefficient slice. These two facts establish a valid dimension-reduction step with no sampled generic-fiber assumption.

### Completed dimension induction and ordinary-volume endpoint: pass

`PolynomialSublevelInduction.lean:34` closes the dimension induction with the explicit threshold

\[
\eta=\delta\sqrt{\varepsilon/\delta}.
\]

Both ratios `η/δ` and `ε/η` are exactly `√(ε/δ)`, and the same coefficient lower bound passes into the chosen coefficient polynomial. The zero-dimensional base case is the one-point product space and is handled explicitly, rather than assuming the one-dimensional estimate there.

The envelope-to-power conversion (`:117`) correctly halves the exponent at each dimension. For `0 < r ≤ 1`, the smaller exponent gives the larger power, which is the required direction for bounding the fiber term. The resulting exponent is `1/(2^n d)` and the constant depends only on `n,d`. The large-threshold branch at line 187 correctly uses the total mass `2^n`, the proved inequality `dimensionConstant d n ≥ 2^n`, and positivity of the exponent.

The measure identity at line 208 identifies the product of restricted one-dimensional Lebesgue measures with ordinary Lebesgue measure restricted to `[-1,1]^n`; no probability normalization or Jacobian factor is omitted. The endpoint at line 226 therefore proves, for every `n`, every positive degree bound `d`, and all `ε,δ > 0`,

\[
\operatorname{vol}\{y\in[-1,1]^n:|P(y)|\le\varepsilon\}
 \le K_{d,n}(\varepsilon/\delta)^{1/(2^n d)},
\]

provided the total degree is at most `d` and at least one coefficient has absolute value at least `δ`. Line 236 specializes this to seven variables and degree at most 30, with exponent exactly `1/3840`. This is a completed all-dimensional box estimate, not merely a proposed induction. Its stated tolerance hypothesis is strictly positive; no zero-tolerance endpoint is claimed here.

**Scope:** the ordinary-volume box theorem is complete. Its specialization does not itself prove that the actual clock's sphere-chart polynomial has degree at most 30 or has the required coefficient lower bound. Those coordinate and measure bridges, followed by the oscillatory-integral estimate, remain to be formalized.

## Remaining mathematical links for the uniform return theorem

These are explicit unfinished steps, not defects in the proved statements:

1. Transport the polynomial/covector control to the actual weighted sphere or a finite collection of quantitatively controlled sphere charts. Homogeneity and radial annihilation are useful inputs; they do not by themselves provide the required integration theorem. The general box estimate is now proved and available for this step.
2. Prove the analytic derivative identity for the actual logarithmic pair phase on the positive-profile locus, and control neighborhoods of its profile divisors quantitatively. The existing null-set theorem permits almost-everywhere identities, but alone supplies no uniform rate for shrinking neighborhoods.
3. Derive an unconditional bound for the actual `pairOverlap`, uniform over all noncolliding shell pairs, with explicit polynomial dependence on `n` and decay in `t`. Then the already-proved quartic summation theorem applies.
4. Keep the resulting same-height/polylogarithmic return transfer distinct from the separate signed prime cancellation and actual-ζ RH hypotheses audited in `HEIGHT_SOURCE_MAP.md` and `RH_TARGET_AUDIT.md`.

The positive checkpoint is substantial and exact: all actual noncolliding shell profiles are quantitatively separated by a bounded-degree integer polynomial construction, and the complete-shell return error is exactly the sum of the corresponding oscillatory overlaps. The reviewed files do not yet assert that those overlaps have the decay needed to finish uniform transfer or RH.
