# Independent review of the actual-clock monodromy argument

Readout agent, 2026-10-29. Reviewed `../clock/MONODROMY.md` independently.
**Pass at the stated analytic scope.** No numerical height experiment is
needed for this proof.

The complexified coordinate factors are isotropic linear forms. On the
affine quadric Σx_i²=1 their divisors are smooth and irreducible: after
choosing coordinates they are C times the six-variable quadric of level1.
The rank argument excludes a factorization of that latter quadratic.
The stated linear-span argument also correctly shows that different
linear factors give different divisors on the affine quadric.

Real analytic vanishing on a real open part of the sphere gives a local
holomorphic identity, since that part is a maximal totally real slice.
The stereographic-chart argument gives access paths to generic meridians
without assuming that the global complement has an abelian fundamental
group. A complex affine line between two points outside every divisor
meets each prohibited polynomial zero set only finitely often, because
the restriction is nonzero at its endpoints. Detours therefore supply
the required paths.

At each simple divisor the monodromy multipliers are exactly1 and
exp(2πis). For noninteger s they differ. Taking products of the two
spectral selectors isolates every distinct divisor-incidence pattern.
Their diagonal action on the listed germs is compatible with every
putative relation by analytic continuation; independence is not being
assumed in order to define those actions. This proves the noninteger
power independence theorem as stated. For s=−it/8 its multiplier is
exp(πt/4), so every nonzero real height is covered.

The application to C_23 has nonzero grouped coefficients by the existing
source or fourth-moment witness. Its norm limit is the sum of their
squares by spatial phase orthogonality. Independent antipodal signs give
the denominator M=r_2r_3/4=3,628,800; a nonzero integer coefficient list
of zero sum has squared sum at least2, giving the stated lower bound.
The small-height expansion uses φ∈L2 and a dominated difference quotient,
and the global qualitative lower bound follows from nonvanishing,
continuity, the nonzero derivative at zero, and the positive tail limit.

The fixed bounded-reader decay is also valid: each fixed L2 reader is
L1 on probability S7, and weighted phase pushforwards have integrable
densities. This does not apply to the singular source measure without
additional regularization; the note correctly keeps that distinction.

In the natural-return application, independence likewise proves
B_p g_t≠0 for every t≠0 after grouping identical Q-polynomials. At t=0
B_p1=√r_p. The stronger elementary constant-mode lower bound in
`NATURAL_READOUT.md` also proves this positivity and gives an explicit
all-height conditioning bound. Neither argument alone yields the
uniform-in-p constant lower bound; that requires `UNIFORM_RETURN.md`.

No claim of pointwise nonvanishing at every spatial evaluation, a useful
numerical global constant, or a bound for the ordinary prime sum is
needed or inferred.
