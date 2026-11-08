# Independent paper/external assessment

PASS at paper_argument / exact_external scope. Reviewer `/root/v147_review`
authored none of the candidate discovery or Lean mathematics. One redirected
replay is byte-identical. The separate `paper_check.py` parses the immutable
Lean expressions independently, without importing discovery implementation,
matches both actual ClockAlgebra and preserved original tables, checks the
normalization from raw operators, and audits the recorded symbolic identities.

The raw operator is `2P` modulo balance; physical `N=2Q`, so the normalized
operator is `P/Q`. All four signed conic products use the literal order
`L_j L_i`, and the field and octavian products remain distinct. Conic norms
are Q; the Gram formulas are positive for s,t nonzero, including c=0 or z=0.
V144 `scaled_product_pair_iff` requires a nonzero scalar, positive Gram and
nonzero input. Here these follow from Q>0, the displayed Gram formulas and
the stated input premise. Its plane is `span(conj(j0),i0)`, with unique output
`B(conj(i))`. Norm preservation follows from the full scaled product identity,
not merely the scalar coordinate of a field-unit equation.

For W/B4, full field-unit equations give determinant zero in the displayed
2-by-2 matrix and nonzero norm excludes the zero matrix. Choosing any nonzero
entry as pivot gives a column times a scaled row over the original field;
the fourth entry follows from the determinant. This covers zero rows/columns.
The factors have orthogonal supports, positive norm product c0² and positive
Gram, so V144 gives precisely the reported real plane and forced output.
For example choosing `i=conj(p)` gives a nonzero rational input and rational
output with equal positive norm. Thus the paper existence conclusion does
not require adjoining square roots to equalize the two initial factors.

For B5, the three cross equations imply
`p*(px+2ry)-2r*(py+rx)=x*(p²-2r²)`. If p is nonzero and rational, p²=2r² is
impossible: a reduced nonzero rational square root of 2 would force both
numerator and denominator even. Hence x=0, then y=0 and r=0. If p=0,
the equations give xy=ry=rx=0, so at most one of r,x,y is nonzero.
This one-axis exhaustion is rational-specific. On each nonzero axis the
displayed scaled product has positive Gram `Daa²*d*v²`, yields its exact
coordinate plane by V144, and preserves physical norm by the full isometry
identity. When all axis labels vanish, z²=c0² and B=±I; every input direction
solves the factor system, with unique output ±conj(i). The same scalar
degenerations in the four conics occur exactly at their stated boundary/zero
axis conditions, never in the interior.

V146's complete twelve-stratum admission supplies exhaustive entry to these
families. Signed labels and overlapping scalar endpoints are retained, with
no counting or cancellation inference. The report correctly excludes Q=0,
does not claim real B5 exhaustion, and keeps all boundary completeness at
paper/external level. No physical-lattice return, prescribed shell, full-profile
converse, weighted coefficient law, quantitative estimate or RH implication
is obtained.
