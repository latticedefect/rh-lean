# Independent review of the noninteger-power continuation argument

Dimensions/invariant branch, 2026-10-29. Reviewed `../clock/MONODROMY.md`
independently. **Pass at its stated L2-function scope.** No conclusion
about pointwise nonvanishing at every spatial point is used.

For an orthonormal real pair a,b, the complex factors of the rank-two
quadratic are ell_±=a.x±i b.x, with isotropic normals. On the complex
quadric N(x)=1, the divisor of x1+i x2 is a product of a free complex line
and the smooth six-variable affine quadric of norm1. It is irreducible
because a factorization of its defining degree-two polynomial would force
its rank-six quadratic part to have rank at most two. A nonzero isotropic
linear function has a simple zero on this divisor. Distinct linear
functions up to scale give distinct divisors, as the free-coordinate and
coordinate-unit-vector check in the note shows.

Thus different normalized rotated Q polynomials have different finite
divisor-incidence sets. Equal sets would give scalar proportionality by
polynomial unique factorization; the equal real-sphere maximum1 fixes
the scalar. A generic point of each divisor avoids all the others.

The real-to-complex step is valid. The real sphere is a maximal totally
real submanifold of the complex quadric near every real point. A local
real-compatible holomorphic chart permits successive one-variable
identity theorems, so a relation on a real open set becomes a relation
of holomorphic germs. An almost-everywhere relation becomes pointwise
on that real open set by continuity before this step.

The divisor complement is path connected: the connected smooth complex
quadric remains path connected after deleting finitely many complex
divisors. One may perturb smooth paths away from their real codimension-two
strata, or use the dense stereographic chart and detours around the
finitely many zeros on generic complex lines. Hence each generic local
meridian can be conjugated by an access path to a loop at the common
base point.

On every listed power germ, that meridian acts by1 or zeta=exp(2pi i s)
according as its divisor is absent or present. The access path and its
reverse cancel their extra winding. Even if the topological loops do
not commute, these actions are diagonal on the named germs and commute
on their generated continuation representation. This does not assume
their independence: applying continuation to a putative relation remains
legitimate. Products of (M−I)/(zeta−1) and their complements isolate each
distinct divisor-incidence pattern when s is not an integer. The resulting
one-term relation forces its coefficient to vanish. This proves the
claimed independence.

At s=−it/8 with real nonzero t, zeta=exp(pi t/4) differs from1. The
previous nonzero phase source proves that the globally grouped polynomial
coefficient list for the prime commutator is nonzero. Independence then
proves nonvanishing in L2 at every such height. The same analytic
pushforward argument used in V112 gives spatial asymptotic orthogonality
of distinct phases and therefore norm-squared limit sum(c_alpha²)>0.

The antipodal denominator arithmetic is correct: the four independent
sign choices of two nonzero shell elements form a free four-element
orbit and produce the same global Q polynomial. With r2=2160 and r3=6720,
the denominator reduces to M=r2 r3/4=3628800. A nonzero integer list of
sum zero has squared sum at least2, so the limiting squared norm is at
least2/M²=1/6584094720000.

The remaining deductions also pass. The phase is L2, so dominated
difference quotients yield Cg_t=it Cphi+o_L2(t). This supplies the
small-height norm asymptotic. Nonvanishing, continuity, and the positive
large-height limit yield a qualitative global lower bound proportional
to min(|t|,1), without an explicit constant. Every fixed L2 reader has
vanishing large-height response because it is L1 on probability sphere
and the weighted phase pushforward is absolutely continuous. The
singular source measure is correctly excluded from that bounded-reader
argument unless a separate pairing is defined.

These are real positive interaction statements and exact analytic
identities. They do not bound the scalar prime sum or construct its
needed height-dependent reader.
