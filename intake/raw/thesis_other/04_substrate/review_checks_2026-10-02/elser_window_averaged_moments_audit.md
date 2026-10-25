# Radial-window averaged moments recover isotropy, not a continuum dynamics (2026-10-02)

The [centered-ball local control](elser_window_local_moment_audit.md) found that a symmetric acceptance window can have zero drift and isotropic tensors at its center while an accepted off-center vertex has a nonzero local first moment and anisotropic second/fourth moments. The [positive local-weight certificate](elser_window_weight_repair_audit.md) shows that engineered edge weights can repair one vertex. There is a second, more geometric calculation: average the **unweighted** accepted-neighbor indicators over internal positions in a radial window. This does not alter any one vertex; it tests what the window symmetry guarantees in aggregate.

Let \(W_R=\{u\in V_\perp:\|u\|\le R\}\) and choose an internal offset \(w\) uniformly in \(W_R\). A root step \(r\) is accepted when \(w+Pr\in W_R\), so its average indicator is exactly
\[
p_r=\frac{\operatorname{vol}_4[W_R\cap(W_R-Pr)]}
{\operatorname{vol}_4(W_R)}.
\]
For a ball this overlap depends only on \(\|Pr\|\). Under Chapter 4's explicit two-shell \(R_\parallel,R_\perp\), the 120 projected parallel vectors of squared norm \(4\) all have perpendicular squared norm \(4\); the other 120 of squared norm \(4\varphi^2\) all have perpendicular squared norm \(6-2\sqrt5\). Denote their overlap probabilities by \(p_{\rm in}(R),p_{\rm out}(R)\). At the previous control radius \(R^2=3\), both are positive but different. No particular radial ball is claimed as the thesis's physical acceptance window.

Each complete 120-root shell is antipodal and separately isotropic through fourth order, as [receipt 196](../sage/196_elser_sloane_projected_moment_bridge.sage) proves. Therefore the **window-averaged** first moment is zero and
\[
\overline{M}_2
=120\big[p_{\rm in}+\varphi^2p_{\rm out}\big]I_4,
\]
\[
\overline{M}_{4,ijkl}
=80\big[p_{\rm in}+\varphi^4p_{\rm out}\big]
(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}
+\delta_{il}\delta_{jk}).
\]
The [exact check](elser_window_averaged_moments_check.py) verifies both shell lengths and every fourth-tensor component. To obtain \(-\Delta_4\) from a **formally averaged** stencil, its denominator must be \(\kappa_R a^2\) with \(\kappa_R=60[p_{\rm in}+\varphi^2p_{\rm out}]\); only the complete-set case \(p_{\rm in}=p_{\rm out}=1\) returns Chapter 4's \(30(5+\sqrt5)\) normalization. The averaged fourth-order finite-spacing term is isotropic but also window-dependent.

This is an exact overlap-volume and root-shell identity, **not** an effective diffusion or quantum Ward theorem for the cut-and-project graph. An average of local tensors does not generally equal the homogenized operator: the off-center drift and corrector fields, reciprocal edge conductances, site frequency measure and boundary conditions still matter. It shows why a radial window might support an isotropic *statistical* continuum after a separate homogenization proof, while the complete-240 local action cannot be transferred pointwise by moment matching alone. It also does not select a physical time coordinate, a positive root state or the microscopic CT source.

The later [finite corrector-energy control](elser_window_corrector_energy_audit.md) makes that warning concrete on accepted edges of this same ball window. Holding the local boundary at an affine four-plane coordinate, a two-vertex relaxation lowers its exact Dirichlet energy by \(60(4\sqrt5-7)^2/6959>0\). The averaged tensor is therefore not by itself a stationary coordinate construction even on that finite patch; an infinite-volume corrector theorem remains open.

**Reproduction:** [elser_window_averaged_moments_check.py](elser_window_averaged_moments_check.py) verifies the exact shell moment formulas; the overlap-volume identity follows by translating the integration variable \(w\) in the displayed indicator average.
