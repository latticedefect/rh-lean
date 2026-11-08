# Independent review: coefficient transport and chart sublevel

Reviewer: root, independent of the formalization worker. Read the complete
frozen `ChartCoefficientControl.lean` and `ChartSublevel.lean` source and their
actual-object dependencies. The statements pass at the scope described below;
the final fresh build/axiom manifest remains separate validation evidence.

The chart map is injective on degree15 homogeneous polynomials by a proved
argument: numerator zero implies zero on one chart, oddness gives the opposite
chart, V117's actual hemisphere coverage gives zero on the full sphere, and
homogeneity extends this to every Euclidean vector (including zero separately).
There is no assumed sphere norm inequality in this chain.

The linear left inverse is obtained from this injectivity over the real field.
It is allowed to be noncomputable; no numerical value is asserted for it. The
proof bounds its action on the finite set of monomials whose seven exponents
are each at most30. Although the left inverse is defined on all polynomials,
only this fixed finite set occurs in the coefficient estimate. The sum of the
absolute coefficient masses of those fixed images is a finite real number,
independent of n and the polynomial. Adding1 makes the denominator positive
and supplies a strict contradiction if every chart coefficient were too small.

The actual endpoint uses V117's proven noncollision coefficient gap; it does
not assume the component is nonzero separately. It retains every complete
shell n>=1, the physical profiles and the factor n^(-8). The signed chart
convention flips all coordinates, so degree15 oddness gives the *same*
coefficient's absolute lower bound for both s=1 and s=-1.

`ChartSublevel.lean` applies this to the actual Euclidean cross-gradient.
Each component is bounded by the vector norm. The chart denominator is at
most8 on the seven-cube; the deliberately coarse factor8^15 is valid even
outside the inverse chart's unit ball. The numerator degree bound<=30 is
V117's proved theorem. The imported V116 box estimate uses the derived
positive coefficient threshold, with no assumed polynomial separation.

The comparison using real-valued volumes establishes finiteness of the
containing polynomial sublevel set before applying monotonicity; it does not
silently treat an infinite ENNReal measure as a real zero. The final algebra
retains precisely the factor `(n^8*epsilon)^(1/3840)` and a fixed positive
constant. Both positive epsilon and n>=1 are used. No sampling, sphere measure
comparison, oscillatory bound or signed upper estimate is smuggled into these
two modules. The actual sphere comparison is supplied separately by root's
module and independently reviewed by the other worker.

## Full probability-sphere assembly

Root also read the complete frozen `SphereSublevel.lean`. Its event is defined
using the actual orthonormal cross-gradient vector on `ClockSphere`; continuity
and measurability follow from the actual polynomial evaluations. The two chart
preimages are proved equal to `chartGradientSublevel`, including identical cube
constraints and signs. The measure comparison is imported as a proved theorem,
not retained as a hypothesis. Both chart volumes are finite before converting
the ENNReal comparison to real measures. A single positive constant absorbs
both chart estimates and is chosen before n,k,l,epsilon. The final theorem
retains n>=1, complete-shell membership, actual noncollision, and every positive
epsilon; no upper restriction epsilon<=1 is needed. No logarithmic derivative,
height, oscillatory overlap or arithmetic upper estimate enters its premises.
The former sphere sublevel target is therefore fully discharged at this stated
polynomial cross-gradient scope. The next logarithmic phase identification and
integration-by-parts chain still need proof.
