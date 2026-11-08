# V141: complete rational generic return arithmetic

Status: Independently verified Lean release; clean pinned builds, full axiom audit and source-preserving review passed.

For every rational balanced outer `b=(s,u,0,0,t,w,0,0)` with `s*t≠0`, and
**arbitrary** rational multiplier satisfying the actual scalar-adjoint kernel
and full field-unit equations, the proof derives the multiplier parameters,
primitive rational content and complete original-octB/12 return lattice.
No primitive normalization, constructed-multiplier or rational-return premise
is hidden in the final statement. All nonzero **real** represented pairs are
covered, with literal nested multiplication order and both signs retained.

Write `U=u²+w²`. The actual multiplier is `fullMultiplier u w x y`, with
`U(6x²+3y²)=1`. Rational normalization supplies a signed nonzero content `g`
and integers `S,B,C,D` with

    s=gS, t=gB, 3Uy=gC, U(2x+y)=gD,
    p(2S)+qB+rC+v(2D)=1 for some integers p,q,r,v.

The eight original lattice tests imply that both real parameters, multiplied
by g, are integers. Their remaining parity obstruction vanishes because
unit balance forces the first and fourth doubled content coordinates even.
Consequently the complete return mesh is

    l=m/g, k=n/g,       m,n in Z.

This is derived for the full generic component, independently of the two
boundary mesh formulas. The positive integer coefficient has two exact forms:

    H = 2U/g² = S²+B² = (C-D)²+2D².

Every returned pair is exactly

    i = fullIn(s,u,t,w,x,y,m/g,n/g),
    j = fullOut(s,u,t,w,x,y,m/g,n/g),
    normSq(i) = normSq(j) = H(m²+n²).

The ordered pair determines its signed labels uniquely. Taking `(m,n)=(1,0)`
attains H; every nonzero return has norm at least H. The theorem uses the
existing `IsReturnMinimum` predicate over the **complete** original-lattice
return set. Its existing uniqueness theorem makes H intrinsic to the operator,
without claiming canonical signed labels or axes.

The exact corollaries `generic34_minimum` and `generic17_minimum` are also
Lean proofs. V138's outer `(3,1,5,4)` with `(x,y)=(1/51,7/51)` has minimum34;
the earlier norm306 witness is nonminimal. The outer `(1,5/2,4,3/2)` with
`(x,y)=(1/51,10/51)` has minimum17. Thus the generic minimum can be even or odd.

## Evidence and scope

Mathematical sources are the six files in `formalization/`, ending in
`GenericReturn.lean::DesertOctavian.V141.generic_actual_return_law`.
`AUTHOR_VALIDATION.json`, `AUTHOR_FREEZE.json`, `ENVIRONMENT_INVENTORY.json`
and the independent `review/REVIEW_VALIDATION.json` record reproducible pinned
Lean4.28 builds, complete named public/private/generated axiom audits and exact
preserved imported sources/objects. `verify.py` records the immutable release
only after those checks pass. The incremental check preserves prior research
and Prime sources and accounts for every new Lean path.

The separate discovery report and exact CPU replay live in `analysis/discovery/`.
Their additional C-odd/mod8, four-minimizer, explicit-basis and direct signed-
rescaling statements remain paper at their stated scope; they are not silently
promoted by the core Lean release. Numerical statistics are not proof inputs.
The two attained example minima themselves are covered by Lean corollaries.

V138, V139, V140 and V141 together supply generic and both boundary return
arithmetic within this specified balanced c_K component. Full-profile converse,
other Galois components, complete source coverage and original arithmetic
weights remain separate. Physical return norm is not field-norm J or an
identified G index; coordinate t is not analytic height. Uniform transfer,
independent signed every-height control and the exact moving-height implication
to Mathlib RH remain open.

The saved [next target](NEXT_TARGET.md) is a bounded exact transport screen for
the remaining noncircular Galois branch. It has not been started.
