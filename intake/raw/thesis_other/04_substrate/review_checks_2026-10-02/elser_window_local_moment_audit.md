# A symmetric acceptance window need not preserve local four-plane moments (2026-10-02)

Chapter 4's [receipt 196](../sage/196_elser_sloane_projected_moment_bridge.sage) proves isotropic second and fourth moments for the **complete** 240 projected root directions under its two-shell map \(R:\mathbb R^8\to\mathbb R^4\). The [Chapter 4-to-parent weld](../../10_sm_lagrangian/review_checks_2026-10-02/e8_spacetime_stencil_parent_audit.md) uses exactly that complete multiset in the four-dimensional scalar parent. A physical cut-and-project set instead needs an acceptance window and uses the neighbor steps that remain inside it. Chapter 4 explicitly leaves that window and neighbor rule unselected. The following compact, symmetric **control window** shows why full-set isotropy cannot be transferred without a local test.

Use the current receipt's perpendicular map \(P=R_\perp\) and the closed ball \(W=\{u\in\mathbb R^4:\|u\|^2\le3\}\). The cut-and-project vertices are lattice vectors \(v\in E_8\) with \(Pv\in W\), and a root step \(r\) is a local neighbor at \(v\) when \(P(v+r)\in W\). No candidate in the two tested root-neighbor sets lands exactly on \(\partial W\), so the closed/open convention does not affect the result. Both \(v=0\) and \(v=r_0=(1,1,0,0,0,0,0,0)\) are accepted, since \(\|Pr_0\|^2=6-2\sqrt5<3\). Let \(S_v\) be the accepted root steps and \(y_r=Rr\).

At the center, \(|S_0|=120\), \(\sum_{S_0}y_r=0\), and \(\sum_{S_0}y_ry_r^T=(180+60\sqrt5)I_4\). Its tested fourth moment is isotropic. At the accepted off-center vertex \(r_0\), the **same window** gives only \(58\) root neighbors and
\[
\sum_{S_{r_0}}y_r
=\left(4\sqrt5-7,\;\frac{27-11\sqrt5}{2},\;
\frac{19\sqrt5-41}{2},\;0\right)\ne0.
\]
The second tensor is not isotropic: its \((0,0)\) and \((1,1)\) entries are \(87+28\sqrt5\) and \((161+45\sqrt5)/2\), and its \((0,1)\) entry is \((13+11\sqrt5)/2\ne0\). The fourth-order isotropy relation also fails:
\[
\sum_{S_{r_0}}y_{r,0}^4
-3\sum_{S_{r_0}}y_{r,0}^2y_{r,1}^2
=\frac{139+69\sqrt5}{2}\ne0.
\]
The [exact check](elser_window_local_moment_check.py) enumerates all 240 roots over \(\mathbb Q(\sqrt5)\) and applies the ball test through an exact real-algebraic embedding.

For a local windowed stencil with the complete-set normalization, Taylor expansion begins
\[
H_{a,W}f(v)=-\frac{1}{30ca}\,m_1(v)\cdot\nabla f
-\frac{1}{60c}\,M_2(v):\nabla^2f+O(a),
\quad c=5+\sqrt5,
\]
where \(m_1(v)=\sum_{S_v}y_r\) and \(M_2(v)=\sum_{S_v}y_ry_r^T\). At the origin this window already changes the Laplacian coefficient from the full-set value; at \(r_0\), the nonzero first moment gives a local \(a^{-1}\) drift and the second moment is anisotropic. The accepted-neighbor graph is still undirected globally—every accepted edge has a reverse at its other endpoint—but that does **not** make each vertex's step set antipodal.

This ball is a **counterexample window**, not an asserted Elser–Sloane or thesis physical window. It neither rules out a specially weighted/windowed homogenized isotropic continuum nor proves that a local drift survives homogenization. It identifies the necessary next computation: specify the physical window, site measure and neighbor/conductance rule; determine its local or homogenized first, second and fourth tensors; and only then transfer Chapter 4's complete-set scalar-square normalization, the Chapter 10 parent and a Lorentzian CT boundary to that physical quasicrystal.

The later [source-defined Voronoi-window certificate](elser_voronoi_window_certificate_audit.md) finds that the **mathematical Elser–Sloane Voronoi-projection window** accepts exactly the same root-step sets as this ball at the **two tested vertices**. Exact primal/dual certificates, not floating tolerance, verify all 480 decisions. Thus the displayed local moment defects also occur at those vertices for that specified source-defined window. The ball and Voronoi window are not claimed globally equal, and the physical thesis window/conductance remains unselected.

The [positive-weight follow-up](elser_window_weight_repair_audit.md) tests rather than assumes that escape route. A single two-shell weight ratio cancels the off-center drift but leaves anisotropy. An exact 58-weight certificate can restore all local first/second/fourth moment targets with strictly positive conductances at this vertex; the reciprocal, all-vertex and physical-selection problems remain.

The [radial-window average](elser_window_averaged_moments_audit.md) supplies a different scoped positive result: because overlap probability is constant within each complete 120-root shell, averaging accepted-step indicators over a centered ball restores isotropic second and fourth tensors and zero mean drift. The normalization depends on window radius, and the average is not an operator homogenization theorem for the locally anisotropic graph.

**Reproduction:** [elser_window_local_moment_check.py](elser_window_local_moment_check.py) verifies the two local neighbor sets and exact moment defects for the stated compact centered ball.
