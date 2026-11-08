# V121 discovery: fixed-level cancellation and necessary root depth

The new actual-object Lean result is an upper prime-band theorem: if a prime
p belongs to D and p^m≤N<p^(m+1), then the actual degree2m cutoff coefficient
is -1, for m>0. It follows that normalized combinations of levels sharing
that band cannot change this coefficient. A further Lean theorem gives a
necessary root-depth inequality for changing it above a fixed fraction of the
full frequency cutoff. These are structural constraints on a proposed
correction mechanism, not the signed bound or RH.

`UpperPrimeBand.lean` compiled cleanly at default limits with no warnings.
The release's fresh full build, named axiom audit and independent reviews
supply final verification evidence. The distinct five-level matrix experiment
below remains `exact_external`; its coefficient-table identification has not
been promoted to a Lean proof.

## Reuse and duplication search

Restored WORKFLOW/CURRENT, the minimal RH map, sign proof map and V120's frozen
report, exact source statements, scripts and results. Recovery passed seven
manifests and224 unchanged files. Scoped local searches of the ledgers and
recent Lean/Python/reports for cross-level combination, composite cancellation,
boundary correction and root projection found the V120 single-level leakage
test and the older `Shells.lattice_pinning` prime-plus-composite estimate, but
no copy of the present cross-level certificate or exact prime-band Lean theorem.
V120 already records paper calculations of the degree2/4 and degree8 prime
bands. The new module formalizes and generalizes that cutoff obstruction; it
does not rediscover the project's subdimensional sign algebra.
This is a local reuse check, not an assertion of global mathematical novelty.
V120's coefficient reality, exponent restoration and formal recovery of
Mangoldt coefficients below the cutoff are reused, not counted as discoveries.

The main V121 shifted-correlation identification is authored/reviewed
separately. It supplies the actual family link; the discovery module imports
the unchanged V120 `CutCoefficients` objects.

## Universal actual prime-band theorem

`DesertRoot.upperPrimeBand_pairs` proves, on the existing finite arithmetic set,

    rootCutPairs D (2*m) N p = {(p^m,p^m)}

assuming p is prime, p∈D, and p^m≤N<p^(m+1). The set identity itself also
holds at m=0. Every divisor of p^(2m) is p^e; the two cuts force both exponents
at most m, and their sum is2m, so both are m. Membership outside D is checked
on the actual prime factorization. No surrogate array or asymptotic cutoff
enters this proof.

For m>0, `rootOf_even_half` evaluates the central root color, and
`upperPrimeBand_coefficient` proves

    rootCutCoefficient D (2*m) N p = -1.

`upperPrimeBand_combination` allows any finite collection of positive depths
m_i, **level-specific** integer cuts N_i, arbitrary complex weights c_i with
sum c_i=1, and the band inequalities at every level. Its exact conclusion is

    Σ_i c_i rootCutCoefficient D (2*m_i) N_i p = -1.

The weights may depend on the cutoff or height; the algebraic conclusion
holds whenever their sum and the displayed band hypotheses hold. This does
not mean every height-dependent combination is otherwise controlled.

One common raw N generally cannot satisfy widely separated depth bands. The
natural comparison is N_i=M^(2*m_i). For levels2,4,8,16,24, their common band
can be expressed on paper as

    M^(24/13)<p≤M²,  p prime and p∈D.

The Lean theorems retain the exact natural power inequalities. This report
does not claim primes exist in that interval or prove a density statement.

## Necessary depth to leave the shared band

`upperPrimeBand_escape` proves that if p^m≤N but the actual coefficient is
not -1, then N≥p^(m+1). Thus the next off-central prime-power pair must at
least be permitted by the cut. This is a necessary condition, not sufficient
for obtaining any desired coefficient or bound.

`upperPrimeBand_depth_constraint` specializes N=M^(2m). Suppose M>0, m>0,
p is prime in D, c>0, c*M²≤(p:ℝ), p^m≤M^(2m), and the coefficient differs
from -1. It proves

    2 log M ≤ (m+1) log(1/c).                                (1)

All premises, including actual coefficient inequality, are explicit. The
theorem is a necessary-condition implication, not a theorem asserting the
coefficient changes. It follows using monotonicity of log from the exact
natural power threshold, not by statistics.

For a fixed lower fraction 0<c<1, (1) forces degree d=2m to satisfy
d≥4 log M/log(1/c)-2. At the example cutoff X=M²=(log t)^a, this says
d≥2a log(log t)/log(1/c)-2. These divided/reparameterized forms are paper
consequences of (1), not separately formalized endpoints. The lower-fraction
inequality permits a whole prime interval as M varies; no exact-ratio prime
family or prime-existence statement is assumed or constructed. They concern
changing this prime coefficient in this mechanism; they are not necessary
conditions for every possible RH proof or every possible signed inequality.

## Five-level exact cancellation test

For M=8 fix D to contain every prime≤64 and let
C_d(s)=Σ_{k≤64}a_d(k)k^(-s) be the actual cutoff correlation at N=8^d.
The V120 per-k implementation uses D=support(k), which yields the same
coefficient as this one fixed D. Define formal Dirichlet coefficients ell_d(k)
by log C_d. Then the
**negative logarithmic derivative** -C_d'/C_d has coefficient
b_d(k)=log(k)*ell_d(k). The minus sign is essential: the ordinary derivative
of k^(-s) has coefficient -log(k). Neither a formal log nor a formal inverse
is asserted to converge or be bounded on the critical line.

`cross_level_projection.py` reads the unchanged V120 exact symbolic
coefficients. It verifies315 instances of the factorization b_d(k)=log(k)ell_d(k),
then constructs the actual algebraic matrix with columns d=2,4,8,16,24 and
rows k=10,12,14,15,20. No independence assumption about prime logarithms is
used. The row entries are ell_d(k), not separate rational-basis components.
Thus nonsingularity applies to arbitrary complex, and hence arbitrary real,
unknown level weights.

All entries are represented in Q[z]/(z^16-z^8+1), with z=ζ_48; ζ_d maps to
z^(48/d). The script verifies every displayed entry is fixed by conjugation.
It finds rank5 for these five composite rows. The determinant has low-to-high
coefficient vector

    [40,-32,40,-56,48,-56,40,-32,0,-8,-8,16,-24,40,-32,40].

The saved JSON gives exact rational polynomials A,B satisfying

    A(z)*det(z)+B(z)*(z^16-z^8+1)=1.

Therefore the displayed determinant is nonzero at the actual root ζ_48, with
no approximate determinant or root-selection ambiguity. Root independently
reconstructed the matrix from V120 data, recomputed its determinant using a
different Sympy matrix method, and checked the Bezout identity. This remains
exact external evidence of the actual finite table and a paper obstruction;
the polynomial certificate alone is not a Lean identification of that table.

Consequently, within this experiment, a fixed nonzero combination of the five
formal negative logarithmic derivatives cannot remove all composite terms.
Matching the prime2 coefficient requires sum c_d=1, while removing these five
composite coefficients forces all c_d=0. The augmented matching system has
rank6 against coefficient rank5.

The original taper does not erase these witnesses. At X=64 all five k, and
the normalization prime2, lie strictly between1 and X. Multiplying each row
by log(k)/sqrt(k)*(1-log(k)/log X) is multiplication by a nonzero real scalar,
so exact coefficient matching remains impossible. The endpoint k=X, whose
taper vanishes, is excluded. The actual height factors remain cos(t log k);
no height average or sampled height was substituted.

Reproduce from the V121 directory:

    python3 discovery/cross_level_projection.py

Its source, exact JSON and immutable V120 inputs are the evidence. The Lean
module does not assert this finite rank result.

## Original-weight error that remains

For a normalized combination with inner radius M and full cutoff X=M²,
the formal negative-logarithmic-derivative coefficient at a prime in the
shared upper band is -log p, while the original Mangoldt coefficient is
+log p. Thus that band's contribution to the difference from the original
tapered readout is exactly, at paper level,

    -2 Σ_{p in band∩D} (log p)/sqrt(p)
          * (1-log p/log X) * cos(t log p).                   (2)

This is a coefficient mismatch. It is **not** a claim that (2) has a fixed
pointwise sign. Every prime power and composite correction outside this band
must also be retained; removing them would invalidate the target. In
particular the finite matrix result does not rule out a bounded correction,
an approximate inequality, a nonlinear mechanism, variable-frequency weights,
or interactions between different physical cutoffs.

The concrete surviving direction is to admit growing root depth or different
cut coupling so that the necessary threshold in (1) can be met, and then
control the complete correction at the same height. Increasing depth alone
does not supply that control and can increase composite coefficients.

To make a correction route sufficient, one would need independently proved
estimates for the actual combined readout and for its complete error relative
to G, including (2), all other prime powers/composites and taper. If using an
analytic quotient, its existence/nonvanishing and coefficient-projection
error also need proof. Merely defining an error whose bound is equivalent to
the original G bound is circular. No such independent upper estimate is
provided here. The uniform octavian transfer and exact growing-height
gate-to-RH implication remain distinct open obligations.
