# A real diagram family from the in-plane involution's bond action (2026-10-02)

The user's internal involution is the **moving mirror inside each fixed triangular Kerr-cell frame**, not automatically the global Fricke sheet permutation. [Receipt 203](../sage/203_inplane_involution_checkerboard.md) constructs a noncentral two-dimensional reflection $M_i(\theta_i)^2=I$, a checkerboard of opposite channel frames and specified neighbour transporters. Under those stated choices its exact bond energy is

\[
E[\theta]=2\kappa\sum_{\langle ij\rangle}
\sin^2(\theta_j-\theta_i)
=\kappa\sum_e[1-\cos(2d_e\cdot\theta)],
\]

where $d_e=e_j-e_i$ is an oriented incidence row. This is a **field-dependent action** with genuine Feynman vertices, conditional on the constrained transporters and a positive stiffness $\kappa$.

Differentiating the same cosine gives the entire even-valence family:

\[
V^{(2n)}_{i_1\ldots i_{2n}}
=\kappa(-1)^{n+1}2^{2n}
\sum_e\prod_{a=1}^{2n}d_{e,i_a},
\qquad V^{(2n+1)}=0.
\]

The quadratic Hessian is $4\kappa L$ and the quartic tensor begins with coefficient $-16\kappa$. The [checker](inplane_involution_phase_one_loop_check.py) verifies the vertex derivative coefficients through **24 external phase legs**. External valence is not loop order. Since every incidence row kills the constant vector, every vertex respects the uniform-phase shift symmetry; this is the phase sector's Ward zero, not QED's photon Ward identity.

There is also a fully evaluated **one-loop diagram** in the specified finite, static Gaussian model. The periodic triangular-face dual has 72 cells and 108 bonds, with connected Laplacian $L$ and one zero mode. Remove only that global zero coordinate and use the covariance $C=(4\kappa L)^+$ on its orthogonal complement. The exact pseudoinverse gives the same effective resistance $d_e^{\mathsf T}L^+d_e=71/108$ on all 108 bonds, so

\[
\langle(d_e\cdot\eta)^2\rangle_0
=\frac{71}{432\kappa}.
\]

Contracting two legs of the quartic vertex, equivalently differentiating $\frac12\log\det'(4\kappa L)$ around a background phase, yields the one-loop two-point correction

\[
\Sigma_{\rm phase}^{(1)}
=-8\kappa\sum_e
\langle(d_e\cdot\eta)^2\rangle_0\,d_ed_e^{\mathsf T}
=-\frac{71}{54}L.
\]

Thus the finite static effective Hessian begins
$4\kappa L-\hbar(71/54)L+\cdots$ in an explicit loop-counting convention. The uniform mode remains exactly null at this order. The [machine receipt](inplane_involution_phase_one_loop.json) records the graph, resistance, variance and vertex coefficients. This calculation is an exact rational **finite one-loop correction**; it is not a continuum dispersion relation, a physical clock rate or a renormalized electromagnetic amplitude.

This addresses an actual missing branch of the diagram programme. The in-plane mirror's rate can carry kinetic energy under receipt 203's additional $\rho\dot\theta^2/2$ law, and its constrained bonds have interactions and loops. Neither the involution algebra nor the static loop fixes $\rho,\kappa$, the physical transporter, or how its phase stress changes the Chapter 4 Ollivier–Ricci edge weights. The [Fricke/Ricci edge-source audit](../../12_cosmology_gravity/review_checks_2026-10-02/involution_ricci_matter_source_audit.md) is a **different finite operator construction**; identifying these two involutions requires an intertwiner between the triangular-cell phase field and the Brandt module. The projected $D_4$ Dirac/photon action is a third comparison action. A common Kerr-cell/metric/fermion action must weld them before their diagrams can be summed as one physical theory.

**Reproduction:** run sage -python inplane_involution_phase_one_loop_check.py.
