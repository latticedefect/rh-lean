# The Voronoi-projection window has a certified local moment defect (2026-10-02)

The previous [centered-ball control](elser_window_local_moment_audit.md) used a valid **example** acceptance window and explicitly did not claim it was the historical Elser–Sloane window. The source record is sharper. [Corradetti and coauthors, §6.4](https://arxiv.org/pdf/2303.12219) describe the Elser–Sloane model set with a 720-vertex acceptance window following [Elser and Sloane](https://doi.org/10.1088/0305-4470/20/18/016). The [E8 Voronoi/Gosset duality study](https://www.mathnet.ru/links/4e79610624f01dc3bdef242e880f846b/im9169_eng.pdf) supports the equivalent Voronoi formulation. In the root normalization \(r^2=2\), use the specified window \(W_{\rm Vor}=R_\perp(\operatorname{Vor}(E_8))\), with
\[
\operatorname{Vor}(E_8)
=\{x\in\mathbb R^8:r\cdot x\le1
\text{ for all }r\in\Phi(E_8)\}.
\]
This audit tests that **particular source-defined Voronoi-projection window in Chapter 4's displayed \(R_\parallel,R_\perp\) coordinates**, not every possible physical window or the later three-dimensional slice.

For a lattice vector \(v\), membership of \(R_\perp v\) in this window is the feasibility of \(R_\perp x=R_\perp v\) with the 240 root inequalities. Numerical LP was used **once** to discover active root-index supports, retained in the [finite support file](elser_voronoi_window_supports.json). The [exact replay](elser_voronoi_window_certificate.py) checks its root-order hash and uses **no numerical LP solver**. For every positive margin it reconstructs a feasible \((x,\varepsilon)\in\mathbb Q(\sqrt5)^9\) and verifies all 240 inequalities. For every negative margin it reconstructs nonnegative exact dual multipliers that upper-bound \(\varepsilon\) below zero. Every verified sign is separated from zero by more than \(1/20\). Thus the 480 root-step decisions at \(v=0\) and \(v=r_0=(1,1,0,0,0,0,0,0)\), as well as acceptance of both vertices, are certified independently of floating LP tolerance or solver version.

The canonical Voronoi window gives **120** accepted root neighbors at the origin and **58** at \(r_0\). For these two finite sets, every accepted/rejected decision agrees exactly with the earlier radius-squared-three ball control; this is **not** a claim that the ball and the 720-vertex window coincide globally. Consequently the previously derived off-center moment defects now apply to this specified Voronoi window too:
\[
\sum_{r\in S_{r_0}}R_\parallel r
=\left(4\sqrt5-7,\frac{27-11\sqrt5}{2},
\frac{19\sqrt5-41}{2},0\right)\ne0,
\]
\[
(M_2)_{01}=\frac{13+11\sqrt5}{2}\ne0,
\qquad (M_4)_{0000}-3(M_4)_{0011}
=\frac{139+69\sqrt5}{2}\ne0.
\]
The symmetric window and globally undirected root edges therefore do **not** provide pointwise drift cancellation or isotropic second/fourth tensors on all accepted vertices. A local use of Chapter 4's complete-240 stencil as the physical continuum operator would need conductance corrections or a homogenization proof. The [positive local-weight certificate](elser_window_weight_repair_audit.md) shows that local tensor repair is algebraically feasible at this vertex; it has not supplied a reciprocal all-vertex rule.

The exact equality of the two tested neighbor sets also transfers the [finite two-vertex corrector-energy witness](elser_window_corrector_energy_audit.md) to this Voronoi window: with fixed values on all other incident neighbors, its affine four-plane coordinate is not Dirichlet stationary and a local correction lowers the energy by \(60(4\sqrt5-7)^2/6959\). This is stronger than an averaged-moment warning, while still far short of an infinite-volume homogenization result.

The later [positive-density corrector argument](elser_voronoi_positive_density_corrector_audit.md) quantifies the strict margins: every internal offset of sup norm below $1/100$ preserves all 482 decisions. The defective pair therefore has positive patch frequency, and separated local corrections give a strict variational energy-density gap for unit conductances. This remains short of computing the homogenized operator.

The literature specifies a mathematical Elser–Sloane window, correcting any impression that the original cut-and-project construction lacked one. The thesis still has to **choose and physically justify** its projected lattice, possible three-dimensional slice, neighbor/conductance and site-measure laws, then connect their homogenized operator to the four-dimensional scalar parent, Lorentzian time, the Brandt Hamiltonian and CT boundary. This audit does not make that physical selection or establish a global continuum limit.

**Reproduction:** [elser_voronoi_window_certificate.py](elser_voronoi_window_certificate.py) reads the [saved support indices](elser_voronoi_window_supports.json), then exact-checks every primal/dual certificate and the local moment defects over \(\mathbb Q(\sqrt5)\).
