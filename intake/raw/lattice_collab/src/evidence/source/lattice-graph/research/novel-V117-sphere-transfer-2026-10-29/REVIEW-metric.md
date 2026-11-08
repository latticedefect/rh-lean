# Independent review of the V117 metric polynomial bridge

Reviewer: the stereographic worker, 2026-10-29. Read the complete final `MetricPolynomialSeparation.lean`, its scope note, and the clean saved compile log. **Pass at its stated scope.** Root's fresh build and axiom audit remain separate evidence.

The diagonal substitution is the correct direction: the existing `unweigh` map sends Euclidean coordinate `Y_i` to `Y_i/sqrt(D_i)`, for `D=(1,2,3,6,1,2,3,6)`. The evaluation identity explicitly matches that map. The polynomial partial-derivative chain rule contributes one additional factor `a_i=1/sqrt(D_i)` to component i; `orthonormalClockCrossGradient_covector` retains that factor. Merely substituting the old cross-gradient without it would be wrong, but this source does not make that mistake.

The physical profile equality uses the existing complete-shell scaling `k/12` and normalized left rotation. `orthonormalClockPolynomial_eval_sphereProfile` identifies the evaluated polynomial with the established sphere profile, so this is not a substitute model. The new cross-gradient definition differentiates those exact polynomials.

The coefficient formula is exact because a diagonal substitution does not merge distinct monomials. At a nonzero old coefficient, homogeneity proves its degree is exactly 15. All scaling factors are positive and at least 1/6; fifteen monomial factors plus the covector factor give the deliberately coarse lower factor `6⁻¹⁶`. Combining it with the V116 actual-shell separation gives

    |coefficient| ≥ (6^16 12^16)^(-1) n^(-8).

The result is quantified over `n≥1` and two actual shell members with `¬clockCollision k l`. It does not assume that the cross-gradient is nonzero as an additional unproved hypothesis; that input is supplied by the previously verified actual noncollision theorem. The constant is absolute and no prime-only restriction loses prime powers.

The final transformed Euler identity and `orthonormalClockCrossGradient_inner_radial` also have the correct semantics: the latter uses the actual Euclidean inner product and proves `⟨v,F(v)⟩=0` for every Euclidean vector. It is stronger than merely retaining the original weighted-coordinate covector identity.

The scope note correctly leaves the logarithmic phase's Fréchet derivative/sphere-gradient identification unproved. Polynomial partial differentiation and radial orthogonality do not themselves give a manifold differential theorem or the required analytic integration-by-parts bound. The same note correctly leaves chart coefficient control, sphere measure, sublevel decay, uniform return, signed gate and RH outside the completed claim. No mathematical correction to the module was needed.
