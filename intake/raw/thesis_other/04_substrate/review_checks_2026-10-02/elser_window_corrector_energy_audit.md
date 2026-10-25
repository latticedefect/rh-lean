# The window-average tensor misses an exact local corrector energy (2026-10-02)

The [radial-window average](elser_window_averaged_moments_audit.md) proves isotropy of the **averaged** second and fourth tensors for a centered ball, but it explicitly does not identify the effective graph operator. The [local ball-window test](elser_window_local_moment_audit.md) gives an accepted off-center vertex \(r_0=(1,1,0,0,0,0,0,0)\) with 58 root neighbors and projected first moment \(m_1(r_0)\ne0\), while the origin has 120 neighbors and zero first moment. A finite Dirichlet calculation can show, on these actual accepted edges, that the naive affine four-plane coordinate is not even an energy stationary point.

Use the same compact perpendicular ball \(W=\{u:\|u\|^2<3\}\), and hold all accepted neighbors of the origin and \(r_0\) at their affine value \(u_{\rm aff}(v)=(Rv)_0\), except allow corrections \(x_0,x_1\) at the two marked vertices. Include every accepted root edge incident to either marked vertex, counting their common edge once, with unit symmetric conductance. Their degrees are \(120\) and \(58\). The origin's projected drift vanishes; the off-center drift in the first parallel coordinate is \(d=4\sqrt5-7>0\). The **exact difference** from the affine Dirichlet energy is
\[
\Delta E(x_0,x_1)
=60x_0^2-x_0x_1+29x_1^2-dx_1.
\]
Its Hessian is the positive pinned graph Laplacian \(L_{II}=\left(\begin{smallmatrix}120&-1\\-1&58\end{smallmatrix}\right)\), with determinant \(6959\). The unique corrector is \((x_0,x_1)=d(1,120)/6959\), reducing the energy by
\[
E_{\rm affine}-E_{\rm corrected}
=\frac{60(4\sqrt5-7)^2}{6959}>0
\quad(\simeq0.0325926\text{ in these finite-patch units}).
\]
The [exact check](elser_window_corrector_energy_check.py) enumerates the accepted edges, builds the quadratic directly and verifies the algebra over \(\mathbb Q(\sqrt5)\).

This is a **finite patch and fixed-boundary control**, not the infinite cut-and-project homogenized tensor. It proves that even though the radial-window **average** first moment is zero, the affine coordinate fails the local Dirichlet principle at an actual accepted vertex; a corrector changes the energy. The physical continuum calculation still needs a specified window, reciprocal conductances, site-frequency measure, boundary conditions and a convergent corrector/homogenization limit. The exact reduction must be computed before inserting the resulting operator into Chapter 10's interacting scalar parent or identifying a physical energy scale.

The [Voronoi-window certificate](elser_voronoi_window_certificate_audit.md) proves that **all incident root edges at both interior vertices** used above coincide with those of the source-defined Voronoi-projection window. Since the boundary-vertex values are fixed, the energy **difference** and its positive reduction depend only on those incident edges. The same two-vertex corrector witness therefore holds for that mathematical Elser–Sloane window. This does not extend the result to a complete global corrector or physical 3+1 action.

The later [positive-density extension](elser_voronoi_positive_density_corrector_audit.md) uses the certificate's strict margins to prove that this exact pair pattern occurs on an open internal-offset set and hence with positive frequency in the regular mathematical model set. Disjoint copies yield a strict **global variational energy-density gap** for unit root-edge weights. It still does not compute the homogenized tensor or select the physical action.

The further [three-site Voronoi calculation](../review_checks_2026-10-03/elser_voronoi_three_site_dirichlet_corrector_audit.md) adds the exactly certified accepted point \(u=(2,1,1,0,0,0,0,0)\). Its 51-neighbor unit-conductance Dirichlet system gives an exact positive rank-one increment to this pair's energy-gain tensor. The first-coordinate gain rises from \(0.0325925557696\ldots\) to \(0.0339331751908\ldots\) in the same finite units. The established positive-density statement above still uses the pair; no global frequency bound for the triple is claimed.

**Reproduction:** [elser_window_corrector_energy_check.py](elser_window_corrector_energy_check.py) verifies the two-vertex finite Dirichlet calculation on the stated window graph.
