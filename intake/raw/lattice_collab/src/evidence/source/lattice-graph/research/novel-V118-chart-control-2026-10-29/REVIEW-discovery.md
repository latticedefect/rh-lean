# Independent review: finite companion mixture

Reviewer: root. Read the recorded V118 finite algebra, exact replay script,
JSON output and discovery report. Reran the integer/Fraction script successfully
as `discovery/companion_mixture_root_check.log`. The finite identity and its
explicit limitations pass review; the actual-shell interpretation remains open
in Lean. The final fresh integrated build is separate evidence.

The tested operator is the degree32 carrier normalization
`T_n=A_n/(240*n^16)`, not the gate's collision-normalized return D_n. The
recurrence test therefore cannot be silently applied to D_n or G. The source
matrix factors separate the two- and three-dimensional sectors. The exact
matrix replay checks rank2 for the p=2 defect, zero on the cubic sector, and
the stated affine expression on the companion. The scalar Lean defect has
the compatible normalization: before dividing by 2^32 the recurrence constant
is 2^35. The additional p=3,5,7 tests are exact external finite tests, not an
all-prime proof.

The interpolation formula is a universal finite algebra identity. Lagrange
weights match the explicit spectral-weight formula under the stated first
two Vieta identities. Distinctness discharges the denominator divisions. The
three moment identities yield the companion formula for every real coefficient
triple a,b,c. The weights thus do not depend on a tested prime or on n. Separate
Lean interval inequalities establish their positivity when the spectral
parameters belong to the displayed intervals.

The algebra does not assert that these intervals contain the actual operator
eigenvalues, nor prove the complete-shell/all-n coefficient formula. The
exact replay establishes root sign changes and exhausts the roots by degree
outside Lean; the original source identification is inherited from V113.
Consequently, the universal finite-algebra statement with its explicit root
data may be recorded as checked, while the positive compression of the
actual shell family remains a paper/external interpretation. An unconditional
actual-shell compression theorem must not be claimed from this certificate.

The variance identity correctly explains the sign of the mixture recurrence
defect when the three input channels satisfy their own recurrences. It does
not prove those recurrences for every prime. The signed-sum identity keeps
arbitrary real coefficients, but a resulting upper bound still needs separate
upper bounds for its three channels. Those weighted harmonic channels are not
the original scalar gate. The growing angular range of the actual height
clock is also not covered by a fixed degree32 block.

This branch provides an exact, testable new candidate structure relative to
the local duplicate search, and rejects the uncorrected recurrence in the
recorded block. It supplies no signed same-height bound or RH conclusion.
No claim of literature-wide novelty, statistical proof or full octavian
provenance is warranted or used.
