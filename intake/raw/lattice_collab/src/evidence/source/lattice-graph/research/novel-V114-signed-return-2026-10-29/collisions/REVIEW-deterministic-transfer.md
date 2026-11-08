# Independent scope review of DeterministicTransfer.lean

2026-10-29. Reviewed the complete statements and proof structure.

The finite estimate uses nonnegative weights, L≥2, an explicit amplitude
error hypothesis, and |cos|≤1. Its factor1/2 is correct. The gate weight
uses the full von Mangoldt function on all integers2≤n≤floorX, so prime
powers are retained and no phase is changed. The positivity proof uses
X≥2 and n≤X exactly as needed. The separate polylogarithmic envelope
lemma is a standard real-analysis limit, with positive denominator
power made explicit.

The eventual-upper equivalence assumes a uniform admissible-X error
that tends to zero, then loses only an additive constant. It does not
prove the octavian amplitude estimate or a signed upper bound. Those
are visibly hypotheses in the theorem statements, and the file header
accurately states that scope. No hidden cancellation or formalization
claim is introduced. The analytic octavian-to-gate instantiation remains
separate from this kernel-checkable deterministic transfer.
