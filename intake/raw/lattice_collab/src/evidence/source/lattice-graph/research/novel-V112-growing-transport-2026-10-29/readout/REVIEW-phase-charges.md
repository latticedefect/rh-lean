# Independent review of the phase flow and distributional charges

Reviewer: readout agent, 2026-10-29. Reviewed spectrum/SPECTRUM.md sections2
and6 independently of their author. **Pass at the stated scope.**

For U_j=|z_j|² on unit S7, the gradient Gram matrix is
4(U_i delta_ij-U_i U_j). Contracting it against phi_j=-1/(8U_j)
gives dU_i/du=2U_i-1/2 exactly. Its solution and first boundary time are
correct. At fixed octonion norm1, the three nonconstant field-modulus
coefficients are linear in U-(1/4,...,1/4), so their e^(2u) scaling,
the e^(4u) quarter-loss scaling, and e^(6u) signed-junction scaling follow.
This is a phase-gradient flow parameter u, not the original clock height.

For one summand phi_j=-log U_j/8, the given Laplacian formula gives
Delta log U_j=-12 away from U_j=0, hence Delta phi_j=3/2. Near its smooth
zero stratum Z_j=S5, the tubular metric is

    dr²/(1-r²)+r²dtheta²+(1-r²)g_S5.

Thus boundary area is r(1-r²)^(5/2)dtheta dVol_S5 and the normal pointing
out of the complement of the tube is -sqrt(1-r²) partial_r. The flux of
phi_j through that boundary is positive, with angular integral
(pi/2)(1-r²)^3 dVol_S5. Green's formula subtracts this flux in the
distributional Laplacian, producing the negative singular coefficient.
The companion boundary term is O(r|log r|) and vanishes.

The single-summand formula is therefore

    Delta phi_j=(3/2)dVol_S7-(pi/2)dVol_Zj.

Summing these four distributional identities is valid globally because
the logarithmic singularities are locally integrable. It does not remove
intersecting tubes simultaneously, so it does not assume corner regularity.
Each summand has only its own smooth-stratum charge; linearity supplies no
new intersection term. Finally Vol(S5)/Vol(S7)=3/pi, giving

    Delta phi=6 mu-(3/2) sum_j nu_j

in probability normalization. Total mass zero is a useful independent
normalization check. No claim that the lower-dimensional intersections
carry new atoms is made, and no arithmetic prime-sum consequence is inferred.

This review covers the phase flow and distributional identity, not a new
independent proof of every spectral convergence or endpoint statement in
the broader spectrum note.
