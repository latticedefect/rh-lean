# V172 next substantive target

Complete the labelled odd-level four-square construction in
`analysis/quaternion/ARGUMENT.md`; do not repeat the new Hurwitz arithmetic.
The target is still every positive odd m: m≤R4(m), counting **all ordered
signed integer** four-tuples of norm m. No asymptotic/count formula is assumed.

1. First prove for every positive odd m the existence of A,B in Z/m with
   A²+B²=−1. Saved suppliers: pinned `ZMod.sq_add_sq` for each odd prime;
   lift a nonzero coordinate by A↦A+p^k*d, then assemble prime powers by
   CRT. Preserve repeated factors and m=1. Read supplier-query.log and the
   saved paper proof before searching or testing again.
2. Build the explicit matrix residue map on **actual H**, prove multiplication
   and determinant=N mod m. Define I_t by both columns lying in span(1,t);
   establish actual right-ideal closure and nonzero scalar m membership.
3. Construct the integral residue lift alpha_t with matrix [[1,0],[t,0]] and
   tr(alpha_t)≡1 mod m. Apply V172 normLift and integral generator, proving
   m|N(generator), N(generator)|m² and N(generator)|N(corrected lift).
   V172 saturation then gives norm exactly m.
4. Recover t from that first column to prove injectivity of the selected
   integer generators. Formalize finite cardinality and the odd-split
   eight-square count; feed the verified V171 actual-shell injection.

These steps are **open**, not formal consequences without suppliers. No
residue count alone replaces exact norm-level realization or distinctness.
The auxiliary associative product has only the common four-square norm in
use; no octavian multiplication intertwining is claimed. All signs, orderings,
zero coordinates and prime powers remain.

After useful actual denominator growth, separately prove residual decay with
V170's exact normalization and V115 collisionNormalization≥2, original-weight
summation, baseline/height reader control and the three distinct RH duties.
Calculations may guide discovery; completed claims require intended-object
Lean, default-limit builds, transitive axiom audits and nonauthor review.
