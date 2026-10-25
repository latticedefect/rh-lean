# A three-site exact Voronoi corrector increases the scalar root-graph energy correction (2026-10-03)

The earlier [two-site Dirichlet witness](../review_checks_2026-10-02/elser_window_corrector_energy_audit.md) relaxed the origin and \(r_0=(1,1,0,0,0,0,0,0)\) while fixing their other root neighbors at an affine projected coordinate. The [new third-site Voronoi certificate](elser_voronoi_third_vertex_shell_drift_audit.md) makes it possible to include \(u=(2,1,1,0,0,0,0,0)\) using the **actual** accepted window instead of extending the ball control. The [new exact checker](elser_voronoi_three_site_dirichlet_corrector_check.py) replays all 480 earlier and 241 newer primal/dual window decisions, then builds one undirected unit-conductance root graph around the three free vertices.

Their accepted degrees are \((120,58,51)\). The only edges among the free vertices are \(0\leftrightarrow r_0\leftrightarrow u\), each verified in both accepted-neighbor lists. With all other neighbors held at \(f_x(v)=x\cdot Rv\), the three value corrections \(\chi\) have exact Hessian and source
\[
L=\begin{pmatrix}120&-1&0\\-1&58&-1\\0&-1&51\end{pmatrix},
\quad\det L=354789,
\quad D=\begin{pmatrix}
0&0&0&0\\
4\sqrt5-7&(27-11\sqrt5)/2&(19\sqrt5-41)/2&0\\
11\sqrt5-25&4-2\sqrt5&3\sqrt5-7&0
\end{pmatrix}.
\]
For an arbitrary physical covector \(x\), \(\chi=L^{-1}Dx\), and the reduction from affine energy is \(x^TGx\), \(G=\tfrac12D^TL^{-1}D\). Exact Sylvester minors make \(L\) positive definite; \(G\) is positive semidefinite of rank two, with zero fourth row and column for this patch.

Adding \(u\) strictly extends the earlier witness. If \(L_2\) and \(D_2\) denote the origin/\(r_0\) blocks, the exact Schur complement is \(s=354789/6959>0\), and
\[
G-G_2=\frac{1}{2s}
\bigl(d_u+(0,1)L_2^{-1}D_2\bigr)^T
\bigl(d_u+(0,1)L_2^{-1}D_2\bigr).
\]
This extra tensor has rank one. For the first projected coordinate, the original gain is \(60(4\sqrt5-7)^2/6959=0.0325925557696\ldots\); the three-site gain is \(0.0339331751908\ldots\), an exact extra \(0.00134061942115\ldots\). The [JSON receipt](elser_voronoi_three_site_dirichlet_corrector.json) stores the complete exact \(4\times4\) gain tensor and all source rows.

This is a **reciprocal finite-graph corrector** for unit root-edge conductances on the mathematical Voronoi model set. It strengthens the evidence that the affine/full-star coefficient is not the minimizing local **scalar** gradient energy. The Maxwell face action and Wilson spinor have separate operators and require their own correctors. This result does not prove a stationary infinite-volume corrector, identify unit weights as physical, or yield a QED photon propagator or Feynman coefficient. The earlier [positive-density two-site construction](../review_checks_2026-10-02/elser_voronoi_positive_density_corrector_audit.md) remains the established global variational gap; this new three-site gain has not been propagated to a uniform patch frequency.

The replay also caught one **prose transcription error** in the old [local-moment audit](../review_checks_2026-10-02/elser_window_local_moment_audit.md): its first \(r_0\) drift component was printed as \(41-17\sqrt5\), while its exact checker and the later Voronoi receipt both give \(4\sqrt5-7\). That line is corrected in the canonical audit; the saved two-site energy calculation already used the correct value.

**Reproduction:** run `sage -python elser_voronoi_three_site_dirichlet_corrector_check.py`.
