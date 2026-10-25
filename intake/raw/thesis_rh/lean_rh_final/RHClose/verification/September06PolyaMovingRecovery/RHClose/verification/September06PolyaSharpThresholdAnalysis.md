# Sharp-threshold analysis during the moving-weight swing

This note records a driver derivation, not a Lean theorem or proof of RH.
It accompanies the concrete moving-weight formalization.

## What the PNT estimate can supply

For one fixed compact C1 F, the accepted Abel bound and the proposed exact
logarithmic substitutions give a normalized weighted prime-sum error at most
C_F/(w-R)^2. This tends to zero and can give finite-rate lower estimates
1/8-epsilon after choosing an actual Pólya cutoff. No sign for the error is
supplied. In particular, a limit at 1/8 does not give an eventual lower bound
of 1/8. The rate is also different from the energy, whose integrand retains
(f(w)-f(v))^2.

Changing finitely many prime coefficients preserves the two asymptotic PNT
statements: the cumulative counting function changes by a bounded constant,
which is o(x) and O(x/log(x)^2). Such changes can change the energy of a
fixed test function. Thus PNT estimates alone cannot identify the exact full
quadratic form. A model with changed coefficients would no longer obey the
specific zeta/Weil identities; this observation is not a counterexample to RH
or to the full set of accepted hypotheses.

## The threshold difficulty in an exterior/interior split

An exterior estimate approaching 1/8 from below, even if upgraded from a
rate estimate to an energy estimate, leaves a negative error at the exact
threshold. An abstract operator can have eigenvalues below a limiting
threshold, so a limit alone cannot exclude them. Applying the existing finite
Schur certificate requires proved lower bounds on the complementary form and
proved cross-term estimates in the chosen norms. A finite Ritz minimum is an
upper bound on the unrestricted infimum, not the required lower bound.

The small Pólya mass far from the origin does not by itself remove this
obligation: admissible compact windows can have arbitrarily large amplitude
there, and their normalized variance can be concentrated there. The exact
window domain must be retained throughout.

## A possible derivative-intertwining shortcut needs another idea

Consider one prime shift L=log n>0, folded to a>=0 for even functions. When
0<a<L with a≠L/2, a reflected destination is L-a. Its Markov-generator term has shape
r(a)*(f(L-a)-f(a)), where r(a)>0 for a prime-power coefficient. For a smooth
f, direct differentiation gives

r'(a)*(f(L-a)-f(a)) - r(a)*f'(L-a) - r(a)*f'(a).

The off-diagonal derivative value f'(L-a) has negative coefficient. This is
an obstruction to simply treating the differentiated expression as a
positive jump generator. One would need a different intertwining, or a
proved cancellation in the full operator. Smooth archimedean integral terms
cannot cancel an isolated negative point-evaluation coefficient merely by
pointwise kernel positivity. Domain and full-series differentiation have
not been justified here, so this is a local algebra diagnostic, not an
infinite-operator theorem.

The exploratory saturation by Phi''/Phi does not establish a lowest-mode
or nodal theorem. Its noncompact domain and proposed eigenfunction identity
must themselves be proved before a spectral argument uses them.

## Consequence for the next attack

Finish the actual compact moving-weight limit because it is a needed,
noncircular arithmetic supplier. Then aim at an exact path/form comparison
or a uniformly certified threshold complement. Do not replace either with
PNT asymptotics, a stationary density, normal contraction, an entropy analogy,
or an assumed identification with a packing Hessian.
