# V165: admitted energy commutes with actual transport

This bundle proves a universal necessary law for the entire real admission
submodule, not just its full-unit locus. For every nonzero real outer b, all
eight Galois labels and every admitted multiplier a, write

    F = tau composed with A_b inverse,
    E_a(x) = fieldMul (fieldMul a (fieldConj a)) x.

Then Lean proves

    F(E_a(x)) = E_a(F(x))  for every real x.

No FieldUnit, nonpreservation, generic-coordinate or represented-pair premise
is required. The exact F is V160.inverseOuterGalois and membership is in the
existing V160.admissionSubmodule. Release and independent review status are
recorded separately in VALIDATION.json and review/REVIEW.md.

At each actual complex place p, E_a acts by the real scalar

    E_p(a) = placeModulus p a = (placeReal p a)^2 + (placeImag p a)^2.

Commutation gives both scalar coordinate equations of

    (E_p(a) - E_q(a)) F_pq = 0.

Here the block is defined through the existing actual placeLift, placeReal and
placeImag maps. If any real input to that block has a nonzero output, then
E_p(a)=E_q(a) for EVERY a in the admission submodule. Conversely, a single
admitted a with unequal energies rules out the whole block. This necessary
condition is not claimed sufficient for admission or mixing. On full units
all four energies already equal one; the useful new scope is every admitted
real multiplier, including nonunits and zero.

The proof reuses the actual weighted field-adjoint identity from V152 and
V150/V161 place multiplication/reconstruction. For a q-isometry F with a right
inverse G, the weighted adjoint of B=M_a F is D=G M_fieldConj(a). Admission says
B+D=cI, so B and D commute. Their product identities yield E_a=G E_a F, hence
F E_a=E_a F. The actual outer inverse and physical isometry, and all eight
Galois labels, discharge those hypotheses explicitly. All operations use the
original PB field table, weighted form and literal operator order.

Discovery began with the missing original-coordinate projection certificate.
A bounded exact screen of 69 rational outers and all eight labels found no
counterexample to an admission-dimension bound of four; it is external evidence,
not a premise of any Lean theorem. The saved algebra report proposes a universal
four-place graph proof from the commutation law. The independent geometry
investigation proposes a derivative-kernel and inverse-function route from that
rank bound to local ORIGINAL-axis projections, then compactness and dilation.
These are paper plans only. Neither rank, derivative, finite-cover nor counting
claims are promoted by this bundle.

The next formal obligation is the actual admission rank bound, including its
two-plus-one-plus-one block case; see NEXT_TARGET.md. The original-coordinate
cover, integer-pair count, any required shell lower bound, residual control and
all three RH obligations remain open. Actual-height ascent, complete signs and
V159 baseline/residual remain preserved. No numerical or statistical assumption
is used in the new proofs.
