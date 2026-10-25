# A third accepted Voronoi site defeats the reciprocal two-shell drift repair (2026-10-03)

Chapter 4's [58-root local moment certificate](../review_checks_2026-10-02/elser_window_weight_repair_audit.md) found a positive ratio \(w_{\rm in}/w_{\rm out}=(1+37\sqrt5)/58\) that cancels first drift at \(r_0=(1,1,0,0,0,0,0,0)\). A conductance based only on the projected root-shell length would be reciprocal on every undirected edge, making that ratio an attractive candidate for the global Wilson/Maxwell action. The [new exact checker](elser_voronoi_third_vertex_shell_drift_check.py) tests it at the next explicit accepted lattice point
\[
u=(2,1,1,0,0,0,0,0)
=(1,1,0,0,0,0,0,0)+(1,0,1,0,0,0,0,0).
\]

Membership is in the **source-defined projected \(E_8\) Voronoi window**, not inferred from a ball. For \(u\) and all 240 root-step candidates, numerical linear programming only discovers active facet indices; exact primal feasible points and nonnegative dual upper bounds over \(\mathbb Q(\sqrt5)\) then prove each maximum-margin value. Every one of the 241 signed margins has absolute value greater than \(1/20\), so no boundary convention affects the result. The center's exact margin is \(9-4\sqrt5>0\). Exactly **51** root steps are accepted, split into 17 inner and 34 outer projected-length directions. The prior ball-window control would accept 63, with **12 different membership decisions** at this site. Its agreement with the Voronoi window at the earlier origin and \(r_0\) therefore does not extend here.

For the actual 51 Voronoi steps, the projected drift sums of the **two shells are identical and nonzero**:
\[
d_{\rm in}=d_{\rm out}
=\left(\frac{11\sqrt5-25}{2},\ 2-\sqrt5,\
\frac{3\sqrt5-7}{2},\ 0\right)\ne0.
\]
Consequently **any strictly positive shell-constant** conductances \(a,b\) yield \(a d_{\rm in}+b d_{\rm out}=(a+b)d_{\rm in}\ne0\). This includes the earlier positive ratio: its exact residual is recorded in the [JSON receipt](elser_voronoi_third_vertex_shell_drift.json). The shell rule is reciprocal, but it cannot remove the pointwise first-moment drift at every accepted site. This is a stronger and more physically relevant failure than applying the earlier ball test to a new vertex.

The result does **not** rule out direction-dependent reciprocal weights, a stationary measure with a global corrector, a spinor connection, or a homogenized nondegenerate Dirac operator. Those require a common all-site action and an effective tensor calculation. It identifies why the convenient two-shell moment repair cannot by itself transfer the complete projected-root/QED continuum coefficients through the Elser–Sloane window. The [nine-hop \(D_4\) obstruction](../../10_sm_lagrangian/review_checks_2026-10-03/window_d4_positive_weight_drift_obstruction_audit.md) concerns a different, smaller selected hop set; the current calculation uses **all accepted \(E_8\) root steps** at \(u\).

**Reproduction:** run `sage -python elser_voronoi_third_vertex_shell_drift_check.py`.
