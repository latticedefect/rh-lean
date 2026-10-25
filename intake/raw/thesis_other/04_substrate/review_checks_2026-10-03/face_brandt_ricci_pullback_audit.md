# Pull the sourced Brandt Ricci flow back to the eight triangular faces (2026-10-03)

**Status: exact finite operator composition, conditional on the specific rank-six face-to-Brandt witness of receipt 187.** This tests an existing source path rather than inserting the engineered projected-\(D_4\) photon Ricci tensor. The [checker](face_brandt_ricci_pullback_check.py) verifies the receipt-187 source hash, rebuilds the eight cuboctahedron triangular faces and their antipode \(A\), and uses the same level-167 Brandt metric \(G\), Fricke involution \(W\), Ricci adjacency tangent \(\dot B_R\), and golden-mode edge-load tangent \(\dot B_g\) as the [source gravity calculation](../../12_cosmology_gravity/review_checks_2026-10-02/involution_ricci_matter_source_audit.md). Its \(15\times8\) map \(I\) obeys \(WI=IA\) and sends the constant face function to the Brandt constant mode.

The raw weighted-adjacency pullback \(I^{\mathsf T}G\dot B_RI\) is symmetric and face-antipode equivariant, but **does not kill the constant face function**. Its rank and inertia are \(6\) and \((3^+,3^-,2^0)\). The contemporaneous degree correction
\[
\dot L_R=\operatorname{diag}(\dot B_R\mathbf1)-\dot B_R,\qquad
\dot L_R\mathbf1=0
\]
is required for a graph Ward zero. Its face pullback \(M_R=I^{\mathsf T}G\dot L_RI\) has rank \(5\), inertia \((2^+,3^-,3^0)\), and exact even/odd ranks \(3+2\). The [JSON receipt](face_brandt_ricci_pullback.json) records these checks and the characteristic polynomials.

The [rational dynamical-rank audit](../review_checks_2026-10-02/face_brandt_dynamical_rank_audit.md) says only a three-dimensional subimage of this witness is \(B_2(167)\)-invariant: the uniform photon **label** plus the two golden \(W\)-odd modes. Projecting the face map to that core before the Ricci pullback leaves exactly two nonzero modes. The constant stays null, and the two Ricci eigenvalues are negative in this witness normalization:
\[
\det(xI-M_R^{\rm core})
=x^6\left(x^2+\frac{83}{60}x+\frac{137}{1200}\right).
\]
The golden-mode **squared edge-load** source gives another rank-two core form. Its commutator with \(M_R^{\rm core}\) has rank two, so it changes the two-mode response beyond multiplying the Ricci flow rate. This is an exact finite connection between the involution-compatible matter source and geometry on the same Brandt/face data.

There is an essential normalization control. Scaling the face-odd inputs by two commutes with the antipode, preserves \(WI=IA\), and fixes the uniform face function. It nevertheless multiplies the core quadratic form by four. Thus the displayed eigenvalue coefficients, including the occurrence of \(137\), **depend on receipt 187's chosen odd quotient normalization**; they are not an electromagnetic prediction.

The result does **not** identify the two golden face modes with Maxwell transverse polarizations. These are scalar triangular-face functions, while a photon gauge field is a link one-form with a face curl and its own Hodge weights. There **is** a separate, conditional [cube-normal label bijection and FCC cochain insertion](../../09_strong_yangmills_qed_precision/review_checks_2026-10-02/brandt_fcc_face_ricci_hodge_weld_audit.md), built from receipt 188's **different \([111]\)-selected odd witness**. The [degree-tracking check on that selected FCC map](../../09_strong_yangmills_qed_precision/review_checks_2026-10-03/brandt_fcc_degree_ricci_hodge_audit.md) must be used for its photon-face coefficients; the receipt-187 numbers above cannot be transferred to it. Neither label map derives an incidence isomorphism or the 24 mixed-time face weights. The Brandt source is at level 167, while the conditional charged electron projector is at level 197, and the [moving in-plane triangular-cell mirror](../review_checks_2026-10-02/inplane_involution_phase_one_loop_audit.md) is another distinct involution. A common action still needs those type/inter-level maps and a physical clock/accepted-window continuum law before a gravitational \(g-2\) claim.

**Reproduction:** Run the linked checker with Sage Python; it replays the source Ricci calculation and checks every pullback over exact number fields.
