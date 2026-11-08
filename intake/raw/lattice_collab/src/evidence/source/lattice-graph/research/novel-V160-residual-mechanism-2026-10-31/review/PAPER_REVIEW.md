# V160 independent paper-scope review

Reviewer: `/root/v160_review`, 31 October 2026. No mathematical source edits.

**PASS as a paper mechanism with explicitly unformalized suppliers.** This
does not certify a Lean dimension, count, residual, or RH theorem. The frozen
`DISCOVERY.md` SHA-256 is
`2a6f9c29fd77ec09527b0226b971988b798388f0e8100338ce96d59d8fab34e6`.
The four discovery artifacts match `DISCOVERY_STATUS.json`. Current canonical
recovery independently passes 46 manifests / 3,537 unchanged files.

## Intended objects and exceptional cases

The fixed compact envelope uses all real ordered pairs `(u,v)` with
`q(u)=q(v)=1` and `L_v L_u A_b=M_a tau` for a full real FieldUnit and one of
all eight Galois labels. Since `tau(e0)=e0`, its multiplier is uniquely
`L_v L_u A_b e0`; eliminating it gives closed polynomial conditions on the
compact pair sphere. No rational classification of arbitrary normalized real
pairs is asserted.

The rational representation supplier is used before division by `sqrt(n)`.
V151's `actual_collision_rational_admission` explicitly requires rational
`b,i,j`, nonzero `b`, positive equal factor norms and preservation of
`fieldNormPoly` on every real input. Its conclusion supplies the same fixed
rational unit and Galois labels on all real inputs. The paper correctly leaves
the V158/V159 sphere-to-PB polynomial wrapper and stored-outer/12 connection
unproved in Lean. Subject to that wrapper, the actual physical vectors are
`i=k/12,j=l/12`, and normalization sends the original integer pair to
`12 sqrt(n) Y_b`. It does not reapply rationality after normalization.

For a represented fiber, `B=M_a tau A_b^-1=L_v L_u` is a q-isometry.
Every scalar possibility is therefore `+I` or `-I`. Full-unit multiplication
and Galois substitution preserve Q; Q is even. Either scalar would force
`Q composed with A_b=Q`, so nonpreservation excludes every scalar represented
fiber, regardless of outer coordinate strata. No generic-outer assumption is
substituted for this argument.

For a nonscalar represented pair `(u0,v0)`, the V133 factorization theorem is
used with `(a,b,c)=(v0,conj(u0),conj(u))`. Its positive two-vector Gram
premise follows from independence, since dependence would make B scalar.
Conjugating its exact kernel plane gives `u in span(u0,conj(v0))`, and
`v=B conj(u)` is forced. The unit-norm slice is one-dimensional. The plane is
allowed to vary with the multiplier; the paper never replaces their union by
a fixed finite set of planes. The dimension step requires the stated
semialgebraic finite-fiber/dimension theorem, still unformalized here.

## Admission, dimensions and original-coordinate counting

The proposed admission obstruction and full four-circle description give
dimension at most three for `U intersect K(F)`: a nonzero linear functional
has a nonzero coefficient pair on at least one circle, whose coordinate is
fixed after choosing the other three circles, with at most two remaining
points. This argument includes empty fibers, endpoints and all zero
intersections. Its real coordinate transformation is not an arithmetic
height bound or an integer projection. The external rank-64 certificate is
guidance, not a Lean premise; its full linear identity will be assessed only
after the author freeze.

The stated cylindrical-cell supplier is sufficient at paper scope. Each cell
is injective under projection to its free **original ambient coordinates**;
sections are reconstructed recursively, while sectors contribute a recorded
coordinate. Dilation preserves this same injectivity and the same finite
number of cells. For actual lattice points, `R=Nat.sqrt(144*n)` bounds every
raw coordinate. At most four recorded integer coordinates thus give
`N_b (2R+1)^4 <= N_b 25^4 n^2` for every `n>=1`. A graph parameterization in
multiplier/factor coordinates alone would not establish this count. The paper
explicitly identifies the needed ambient-coordinate theorem as substantial
unproved Lean infrastructure.

The embedding uses underlying stored vectors injectively and retains factor
order, antipodes, all lattice restrictions and source multiplicities. It is
an upper bound by a larger grid set, with no primitive or label quotient.
The properness theorem alone supplies none of the geometry, grid count or
V159 normalization wrapper. The proposed inverse-n residual estimate further
needs a separate actual cubic shell lower bound; the preserved V115 upper
bound does not supply it. Original weights, height remainder, independent
signed control, uniform transfer and the exact RH implication remain open.

Read dependencies: V133 `DefectKernel.lean` and `OperatorLaw.lean`, V151
`CollisionExtraction.lean`, V159 `ProfileBaseline.lean`, the discovery freeze,
and the current proof map. No external literature search, shell scan or new
proof route was used. This review records bounded mathematical assessment,
not whole-corpus novelty or a completed external certificate replay.
