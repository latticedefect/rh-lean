# Independent V143 semantics review

Reviewer `/root/v143_review` authored no V143 mathematics or author validation. The assigned packet, `AUTHOR_FREEZE.json` and `AUTHOR_VALIDATION.json` matched the supplied hashes before work. Frozen author sources, discovery and prior releases were not modified. This review uses exact declarations and imported suppliers, not the author's summary as proof.

## Actual objects and generic necessity

`CircularKernel.rawIdentityOperator` is literally `-fieldMul a (outer b v)`. `outer` is the existing `star b (star h (star (octConj b) v))`, and `identityOperator` divides by actual physical `normSq b`. There is no field conjugation in this branch. `quaternion s u t w` has coordinates `(s,u,0,0,t,w,0,0)`; `circle x y` has only coordinates 0 and 4. The imported `weightedInner` uses weights `(1,2,3,6,1,2,3,6)` and its self-value equals physical norm squared. `ScalarSymmetric` means an existential scalar c satisfying the adjoint-sum equality for every pair of vectors; it is not assumed skewness.

The proof establishes the full raw operator matrix from actual `star/fieldMul` coordinate tables. The eight `matrix_sym` row proofs exhaust all 64 weighted entries; the bilinear double-sum formula then applies to every vector pair. Nine basis evaluations force c=0 and recover every one of the eight `identityF` equations. Conversely every matrix entry vanishes when those equations hold. No sampled rank or selected block stands in for sufficiency.

The raw criterion is all-balanced over characteristic-zero fields. The normalized field criterion explicitly requires `U=u²+w²≠0`; balance gives `normSq b=4U`. The generic elimination uses only nonzero s, t and U, with three two-variable systems. It divides by neither u nor w nor either circle coordinate. Therefore `u=0`, `w=0`, `a₀=0` or `a₄=0` remain included when compatible with the stated premises. In the intended real theorem balance and s≠0 derive U>0, so no missing nonvanishing premise is hidden. Rational data are included via the field criterion with its explicit U premise, or by their real embedding.

`identity_scalar_iff_circle` quantifies arbitrary eight-coordinate a and proves equality to `circle(a₀,a₄)` in both directions. This is the new completeness beyond V135/V136's known circle family. `fieldUnit_circle_iff` proves the complete eight-coordinate vector equation `fieldMul a (fieldConj a)=e₀`; it does not replace this with a single physical norm check. Thus `identity_admissible_iff` precisely says arbitrary actual scalar-adjoint full field units are the unit circle. No substantive supplier remains assumed inside this classification; the scalar and unit conditions define the input class. All compatible operators are skew-adjoint by the proved constraint/skew laws.

## Both negative labels and complete pairs

V134 `normalizedOuter` uses positive field multiplication. `identity_circle_apply` proves the required global sign bridge at both labels: `identityOperator b (circle x y) = normalizedOuter b (-x) (-y)`. It holds without balance. `identity_pair_iff` begins with arbitrary real i≠0 and j, all balanced generic real outer parameters, and an arbitrary admissible a. Its left side retains every v and literal ordered `star j (star i v) / normSq i`.

Necessity first derives the circle from the actual kernel theorem, derives the unit circle equation from full FieldUnit, and uses the proved `normalized_representation_output` to force j. It then uses V135 `represented_iff_inFactor`, which is complete for the full four-coordinate balanced outer family, and `forced_output_swap` to obtain both factors. Sufficiency uses `swap_operator`. This is not merely a construction or a w=0 result. In both directions the parameters l,k and both signed labels `(-a₀,-a₄)` stay explicit. `identity_pair_norm` proves equality of the physical norms using the same complete pair representation. It does not assert a field-norm J identity or a new minimum.

## Original lattice arithmetic scope

`InOriginalLattice` is exactly existence of original integer coefficients c with `physicalVec(latticeVec c)=v`, i.e. original octB at physical scale 1/12. V135 `quaternion_lattice_iff` proves its full quaternion criterion: s,t,2u,u+w integral. Therefore integer s,t,A,B with u=A/2,w=B−A/2 describes the entire original quaternion-lattice outer family, including half-integral coordinates and original parity. It does not describe all rational nonlattice outers.

`identity_lattice_mesh_iff` retains s,t≠0, exact integer balance, nonzero integer D, arbitrary admissible a with a₀=P/D and a₄=Q/D, and nonzero real input i. It is an iff between representation plus both original lattice memberships and the simultaneous factor formulas with signed integers m,n. Both factors use −P/D and −Q/D. The content is exactly V136 `returnContent s t A B (-P) (-Q) D`, the gcd of D*s,D*t and the two original-lattice numerator forms. `balanced_content_ne_zero` derives G≠0 from balance, D≠0 and the nonzero actual outer; it is not an extra assumption. V136's Bezout proof establishes the full mesh l=(D/G)m,k=(D/G)n. D is not required positive or reduced, and neither P nor Q must be nonzero.

`identity_integer_circle` separately derives P²+Q²=D² from the actual full unit condition. `identity_mesh_norm` has this equation as an explicit premise and proves the input norm `(s²+t²)(D/G)²(m²+n²)`; the derived circle equation supplies that premise for actual admissible data, and `identity_pair_norm` supplies the output norm. The combined prose claim is justified by these declarations. No positivity, integrality or intrinsic minimum theorem for that coefficient is newly asserted. The supplied i≠0 excludes the zero mesh pair; no loss of nonzero signed pairs occurs.

## Unconjugated Galois transport

`circularTauOperator` uses literal `tauH(outer b v)` with no field conjugation. `tauH` is the existing (+,−,+) field action, distinct from coordinate h multiplication and octavian star. `clockField a` is fieldMul h a. The universal commutative-ring identity is

    tauH(outer b v) − Δ clockField(v+star h v)
      = −clockField(outer Rb v),
    Δ=s²+t²−2(u²+w²), Rb=(-t,u,0,0,s,w,0,0).

The proof conjugates the preserved V142 identity and tracks the conjugation/clock minus sign. Independent symbolic expansion also confirms the sign and all coordinates. On balance the exact normalized operator is `identityOperator Rb (-clockField a)`. The explicit inverse uses outer `(t,u,0,0,-s,w,0,0)` and multiplier `clockField a`. V142's norm and original quaternion-lattice rotation theorems apply unchanged. The full field product, not just one scalar, is preserved by −clockField; `circularTau_admissible_iff` consequently transports the generic full unit circle in both directions.

Transport holds on all balanced boundaries and even at zero normalization under Lean's total inverse convention. Completeness and the new mesh endpoints are only generic. The lattice-return transport retains precisely the same i,j, membership predicates and ordered operation. `circularTau_minimum_transport` is an iff for the existing positive, attained, complete-return-set minimum predicate at supplied M. Equality of operators justifies it; it proves neither new existence nor a new numeric minimum.

## Evidence levels and exclusions

The discovery certificate is reviewed separately as exact external symbolic evidence. The reviewer reconstructs source polynomials independently, replays the saved deterministic certificate, checks every matrix entry and elimination, and adds direct unconjugated transport, inverse and field-product checks. This is not a Lean premise. Lean's fresh build and exact module inventory establish the universal formal claims.

The frozen report and next target accurately preserve the exclusions: complete identity boundary units/pairs, arbitrary rational nonlattice outer arithmetic normalization, new intrinsic minima, other Galois components, full-profile converse and complete original-weight source coverage are not supplied. No original Mangoldt weight, all-prime-power cutoff or every-height estimate is proved here. Uniform actual-height transfer, independent signed control and exact moving-height gate-to-RH implication remain distinct open obligations. The pre-existing actual-height and sign/ascent connections are unaffected.
