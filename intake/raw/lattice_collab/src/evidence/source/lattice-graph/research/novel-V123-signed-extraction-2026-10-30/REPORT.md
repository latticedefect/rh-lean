# V123: an arithmetic filter for the signed-source reader

Status: complete intended-object Lean proof; clean fresh Lean4.28 build,40 named
permitted-axiom audits and independent semantic review passed.
See [validation](VALIDATION.json) and [review](REVIEW-proof.md).

The selected off-diagonal reader uses the actual field clock and the ordered
norm-2/norm-3 commutator. Its calibration against norm-n double returns is a
signed profile-intersection count. Nonzero source energy alone does not
supply that count or a bound on the original weighted gate.

This step isolates a concrete arithmetic restriction on those intersections.
Let x=1+i, z=sqrt(2)+i, and y0=(1+i*sqrt(3))/2 in the project's physical
octavian lattice. Their octavian norms are2,3,1. For each positive odd n,
Lean proves that neither of the sphere functions

    y ↦ N_field(R_z(R_x(y)))
    y ↦ N_field(R_x(R_z(y)))

can equal a function y ↦ N_field(R_b(R_a(y))) for any two members a,b of
the complete norm-n shell. R is the actual normalized left multiplication,
with the original nonassociative multiplication order retained.

The arithmetic input is universal:9*N_field(u) is an integer for every
physical lattice element u. The proof factors it through four integral
quadratic forms and the exact original lattice multiplication table.
At y0 the two scaled source profiles are1/144 and121/16. Every norm-n
double target has scaled value A/n^8 for some integer A. Odd n excludes
both equalities. This covers every odd prime power without a sampled range.

The exact Python check selected the candidate and supplied algebraic data.
It is not proof evidence for the universal claim; the Lean bundle proves
integrality, lattice closure, physical rotations, membership and witnesses.
Full polynomial primitivity is neither needed nor claimed as a Lean result.

This excludes two specified path profiles. Their net coefficients in the
complete signed source have not been determined: other paths may enter the
same classes with opposite signs. The full calibration, independent signed
upper bound, uniform octavian transfer and exact RH implication remain open.
The pointwise distinction at y0 is a profile statement, not a claim of
unequal phase values at every height or a formal oscillatory limit.

Next: determine the net signed source mass on these exact profile classes
after grouping both complete path orders, including all class multiplicities
and probability/sqrt-shell/collision normalizations. Either class may cancel.
Then characterize the remaining source classes that can meet odd-shell returns. Require an independent arithmetic estimate before claiming a
signed bound; preserve all prime powers, original taper, height and cuts.
