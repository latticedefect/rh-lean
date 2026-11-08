# V134 preliminary independent semantic review

Reviewer `/root/v134_reviewer` authored none of the candidate proof modules.
The `lean-proof-review` skill, project instructions, current map and exact
upstream declarations were read. Recovery passes 20 manifests / 907 unchanged
files. This is not the final review verdict: full author freeze and fresh build
are pending.

The actual metric is q(v)=v0²+2v1²+3v2²+6v3²+v4²+2v5²+3v6²+6v7².
Products and conjugation come from preserved V115 ClockAlgebra, with original
integer tables connected by rfl/cast bridges. V133's continuation theorem uses
T(v)=a⋆(bar(b)⋆v), so V134 correctly supplies `(r,bar(z),bar(i))` and conjugates
the resulting plane. No order reversal or unweighted metric was substituted.

The detection theorem classifies the scalar anticommutator with M_h for
nonzero real b. It does not classify the whole exceptional rank locus across
all Galois labels. The sufficiency proof is a ring identity; necessity uses
positive real norm to force a nonzero (b0,b4) pair. The origin is explicitly
outside the equivalence statement although it is balanced.

The decomposition is generic over every commutative ring, including all
parameter degeneracies. Representation uses balanced nonzero real b, unit
circle (x,y), and nonzero real input i. Orthogonality and positivity give the
required positive Gram2, making the plane exhaustive for that specified
operator. The output j is forced and has the same actual q as i. No original
lattice membership or prescribed shell is inferred from real coefficients.

The direct profile construction uses A_b²=-I and unit-circle preservation
of the explicit degree-eight fieldNormPoly. It is independent of the unproved
general profile-preserver converse. There are no arithmetic weights, heights,
cutoffs, counts or RH estimates in these algebraic endpoints.

The separate discovery report is consistent at its rational three-coordinate
scope. Rationality excludes s=0 or t=0 on the nonzero balanced cone; it does
not exclude those real axes. The modular descent excludes the two extra
rational unit-conic families without asserting their real emptiness. The
complete profile converse remains dependent on V114/V133 paper descent.
Independent `paper_check.py` reconstructs the original multiplication and
field tables, checks all eight complete multiplier systems and their uniform
exclusion rows, four representations, the nonidentity polynomial, real axes,
the modular step, and all four actual-lattice pairs. It passes without running
author discovery code and remains exact external evidence.

The source regex inventory may omit elaborator-generated constants. The
formalizer was asked to add module-based environment enumeration and axiom
audits; independent exact coverage will be checked after full freeze.
