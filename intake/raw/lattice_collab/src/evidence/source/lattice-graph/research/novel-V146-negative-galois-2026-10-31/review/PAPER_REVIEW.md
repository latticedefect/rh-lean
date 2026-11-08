# Independent paper and external assessment

Reviewer `/root/v146_review` did not author the V146 sources or discovery.
The frozen discovery is correct at its stated paper/exact_external scope.
The independent `paper_check.py` parses the original polynomial tables without
importing the discovery implementation, matches both tables to the preserved
Lean tables, and checks the alpha inverse on both sides, its full eight-coordinate
product scaling, actual balanced outer identity, all four operator matrices,
both constant-rational row-certificate directions and all twelve strata.
The raw certificate was also regenerated to a new reviewer-owned path and
compared byte for byte. These are exact external checks, not Lean premises.

The table of full products is sufficient for admission. In each interior
three-plane, the nonscalar equation is `xy=0`; over Q either coordinate is
zero, giving exactly the two stated conics, with all endpoints retained.
For each nonempty boundary the displayed alpha witness has the complete
product `c0² e0=2U e0`. Empty kernels admit no unit since U is nonzero.
The change back to a has denominator only `2U`, so it preserves rationality
and all individual outer-zero strata. The distinction between an existence
criterion and universal admission is correctly maintained.

For the B5 paper consequence, put
`e1=pr+3xy`, `e2=px+2ry`, `e3=py+rx`. The identity
`p e2−2r e3=x(p²−2r²)` is checked independently. If p is nonzero, then
`p²−2r²` cannot vanish over Q: after primitive denominator clearing,
`P²=2R²` would force P even and then R even. Consequently x=0, and e3=0
gives y=0, followed by e1=0 giving r=0. If p=0, the equations say
`xy=ry=rx=0`, so at most one of r,x,y is nonzero. Conversely, one-axis
support makes all three cross equations zero. The scalar equation then gives
exactly the four binary conics with coefficients 1,2,3,6. This rational
one-axis reduction is **paper_argument**, although its polynomial suppliers
and the full cross equations are Lean proved in this bundle.

For the u/w-axis paper exclusion, balance with one axis zero gives U=c²
with c nonzero. Neither s nor t can be zero, by the same nonsquareness of2.
An interior conic would yield, after common-denominator clearing and dividing
the joint gcd, primitive integers satisfying `Z²+3dX²=2C²`, d=1 or2.
Modulo3 forces Z and C divisible by3. Substituting `Z=3Z1,C=3C1` gives
`3Z1²+dX²=6C1²`; since d is invertible modulo3, X is also divisible by3.
This contradicts primitiveness. The reviewer independently checks all
modulo9 triples for each d as a finite arithmetic cross-check. No finite
check alone is being used for the unbounded rational conclusion. The same
nonsquareness argument shows a nonzero s/t boundary cannot have u=0 or w=0.
These implications remain **paper_argument**, not claimed Lean corollaries.

The source-certified diagnostic `(s,u,t,w)=(1,1,3,2)` with
`alpha=e3+2e4` has normalized symmetric scalar `2/5`, checked directly.
Thus the retained scalar cannot generally be replaced by zero. All three
diagnostics and six boundary witnesses satisfy every field-unit coordinate.

Nothing in this review supplies actual ordered octavian factors, a complete
original-lattice return law, the full-profile converse, original-weight
coverage or any of the three RH obligations. The proposed next target is
prospective and no successor was launched.
