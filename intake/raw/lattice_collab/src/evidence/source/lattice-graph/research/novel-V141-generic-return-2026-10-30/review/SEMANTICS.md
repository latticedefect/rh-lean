# V141 independent semantic review

Reviewer `/root/v141_review` authored none of the V141 mathematics or author
validation. The coordinator's GO and saved packet authorize this frozen review,
not mathematical edits. No proof source was changed.

The endpoint `GenericReturn.lean::generic_actual_return_law` quantifies rational
`s,u,t,w`, arbitrary rational eight-vector `a`, balance
`s²+t²=2(u²+w²)`, `s≠0`, `t≠0`, actual `ScalarSymmetric` and full `FieldUnit`.
It does not require the outer vector to lie in the lattice. Thus it includes
half-integral lattice outers and all other rational balanced generic outers.
The theorem returns rational parameters/content and integer coordinates, then
quantifies all real `i,j` with `i≠0`. It is not restricted to rational pairs.

`GenericActual.generic_actual_multiplier` derives `U≠0` from balance and s≠0,
then uses the preserved actual scalar-kernel equivalence and generic kernel
converse over the rationals. The extracted `x,y` satisfy the complete field-unit
equation, not merely a scalar norm equation. Its operator cast is definitionally
the real `fullOperator`. The preserved operator is exactly
`-(normSq b)⁻¹ • fieldMul a (fieldConj (outer b v))`, where
`outer b v = star b (star h (star (octConj b) v))`. Factor parentheses and
conjugations are unchanged. There is no full-profile converse premise here.

`GenericNormalization` builds four-coordinate rational primitive content by
three uses of the unchanged rational primitive-pair theorem, retaining signed
nonzero content. The displayed integer Bezout identity implies simultaneous
integrality for every real scalar. Positivity of g is unnecessary for the Lean
mesh and norm; the separate paper chooses the positive generator.

`GenericLattice.generic_pair_integer_tests` starts with V138's actual eight
original-lattice tests. Twice a mixed test minus the corresponding doubled
s-coordinate supplies the missing fourth content coordinate. Conversely the
four coordinate tests plus the two mixed tests reconstruct the eight tests.
This is paired input/output lattice membership, not input-only membership.
`InOriginalLattice` is still `∃c, physicalVec (latticeVec c)=v` with
`physicalVec=k/12` and the original `Generations.octB` matrix. No orthonormal
or enlarged replacement lattice occurs.

`GenericArithmetic` derives
`A²+4B²=4C²−4CE+3E²` from balance and the field-unit equation before using
primitivity. The preserved integer square-mod-four theorem forces A and E even.
Setting A=2S, E=2D makes both mixed tests automatic; there is no surviving
parity-glued branch at this generic scope. The theorem derives the complete
all-real mesh `l=m/g,k=n/g`, the Bezout condition on `(2S,B,C,2D)`, both integer
forms `H=S²+B²=(C−D)²+2D²`, strict positivity and `H=2U/g²`.
It divides only by established nonzero g; extraction does not require u,w,x,y
or 2x+y nonzero.

`GenericMesh.generic_lattice_return_iff` uses V138's exhaustive represented-pair
theorem in both directions, with literal normalized `star j (star i v)`.
The final actual-input theorem supplies every mesh premise. Both physical
norms are `H(m²+n²)` for all integer labels, including zero. The minimum proof
constructs labels `(1,0)`, establishes nonzero input from its positive norm,
then applies the complete all-real return equivalence for the lower bound.
No assumed extremizer, finite scan or sample provides minimality.
The unchanged V139 `IsReturnMinimum` quantifies the complete nonzero original
lattice return set, and `return_minimum_unique` makes this coefficient intrinsic.
`generic_mesh_labels_unique` recovers m and n from the respective scalar
coordinates of the ordered input/output using s≠0 and g≠0. It is a separate
Lean theorem; canonical signs or axes are not claimed.

`generic34_minimum` and `generic17_minimum` discharge balance, unit, content,
mesh and minimum explicitly. They apply to the stated actual operators. The
prior V138 norm306 pair corresponds to `(3,0)` with H34 and is nonminimal.
The H17 example uses half-integral u,w. The generic minimum is consequently
neither always odd nor always even.

The discovery report's C-odd/mod8 refinement, explicit P/Q basis, exactly four
minimizers and direct signed rational rescaling are sound at paper scope.
The finite checks were replayed; a separate exact check reconstructs the
original octB/12 coordinates and actual multiplication on all eight basis
vectors for the two fixed examples. This finite check is external evidence;
it is not used to promote any universal paper extras.

The root report accurately states these scopes. Only its Status line may
change without renewed review. NEXT_TARGET names a separate unstarted Galois
branch screen and retains the V134 table as paper/external evidence. Neither
V141 nor that proposed screen provides full-profile converse, complete source
coverage, original arithmetic weight accounting, a signed estimate, uniform
actual-height transfer or an exact moving-height implication to Mathlib RH.
Physical H is not field-norm J or a proved gate index; coordinate t is not
analytic height. The prior actual-height connection is preserved.
