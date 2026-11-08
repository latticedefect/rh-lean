# V169: a quadratic bound for the complete ordered shell-pair count

Release status is recorded in VALIDATION.json and the independent review.
For every positive outer shell m and every fixed b:ShellIndex m which does not
preserve the whole profile, the theorem is

  exists C>=0, for every n>=1,
    V158.outerCount n hn m hm b <= C * n^2.

The constant is chosen before every return shell n. The count is the existing
complete double indicator sum over ALL ordered pairs (i,j):ShellIndex n² with
V158.outerProfileMatch. No representatives, quotient classes, generic strata,
changed predicates, asymptotic averages or sampled counts replace it.

The proof has three exact steps. First, the V168 finite cover for the real
outer physicalVec b.1 is fixed before the scale 12*sqrt(n). Every matching raw
pair belongs to that dilated envelope by V164. Positive outer norm supplies
nonzero and V162.preservingProfile_iff_pb supplies actual nonpreservation.
Second, original raw integer coordinates have absolute value <=12*sqrt(n),
using V164's exact dilation and weighted-unit coordinate bounds. Projection
onto at most four original axes is injective on each cover piece. If
M=ceil(12*sqrt(n)), the integer interval [-M,M] has 2*M+1<=27*sqrt(n) elements
as a real bound, so each piece has at most 27^4*n^2 matching pairs. The argument
includes zero selected axes and empty pair types.
Finally, forgetting the piece index is surjective from the finite family of
piece memberships onto all matching pairs. This gives a finite upper sum and
allows overlaps. With N pieces, C=N*27^4. Literal raw-pair injection and an
exact cardinality identity connect this bound to V158.outerCount itself.

All coordinates remain the original input/output coordinates. physicalVec
retains its 1/12 factor, while raw castZ pairs use 12*sqrt(n). Ordered indices
and multiplicities are retained. The theorem covers every positive integer
return shell, not only primes. The constant may depend on the outer; no
computable constant or bound uniform over arbitrary varying outers is asserted.

This is an upper count before normalization. It does not prove a lower bound
for shellCard n * collisionNormalization n, decay of V159.e_n, a signed reader
bound, a height remainder, transfer, or RH. The actual-height connection,
complete signed source, V159 exact baseline/residual split, and the three
separate RH duties remain intact. See NEXT_TARGET.md.
