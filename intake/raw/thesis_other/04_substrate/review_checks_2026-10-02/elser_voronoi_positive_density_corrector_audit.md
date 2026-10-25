# The Elser–Sloane window's corrector cost occurs at positive density (2026-10-02)

The [exact Voronoi-window certificate](elser_voronoi_window_certificate_audit.md) and [two-vertex Dirichlet calculation](elser_window_corrector_energy_audit.md) gave a strict local energy reduction at the origin and $r_0=(1,1,0,0,0,0,0,0)$. This note propagates **that same local pattern**, with no new conductance or window choice, across the mathematical cut-and-project set. It proves a strict variational gap for the unit-conductance scalar graph along one affine four-plane coordinate. It does not construct the full homogenized tensor, spinor corrector or physical photon.

Let $R=R_\parallel$, $P=R_\perp$ be Chapter 4's displayed golden projection, and let $W=P(\operatorname{Vor}(E_8))$. The [new exact checker](elser_voronoi_positive_density_corrector_check.py) verifies $RP^T=0$, $\operatorname{rank}(R;P)=8$, and that each of $R$ and $P$ has **zero rational kernel** on the eight rational lattice coordinates. Since $E_8$ and its dual lie in a rational ambient vector space, $R$ is injective on $E_8$. Moreover, if a continuous character were trivial on $P(E_8)$, its pullback $P^Ty$ would be a rational dual-lattice vector in $\ker R$; hence it would vanish. Thus $P(E_8)$ is dense in internal four-space. The projected Voronoi polytope is compact with nonempty interior and measure-zero boundary, so this is a regular mathematical model set. Standard regular-model-set results give uniform patch frequencies; see [Moody's uniform-distribution result](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/uniform-distribution-in-model-sets/2304DD08EC0AD970DEF94D7C180C4752) and the [regular-pattern-frequency statement](https://link.springer.com/article/10.1007/s00041-020-09742-w).

The earlier primal/dual certificates have absolute membership margins exceeding $1/20$ for **both vertex decisions and all 480 incident root-step decisions**. Put $T=P^T(PP^T)^{-1}$, so $PT=I_4$ and $RT=0$. The checker finds the exact certified bounds

$$\max_{r\in\Phi(E_8)}\|rT\|_1<2,
\qquad\max_{\rm rejected\ records}\|\lambda_{\rm dual}\|_1<2.$$

For every internal offset $h$ with $\|h\|_\infty<1/100$, an accepted witness $x$ can be replaced by $x+Th$; each root inequality changes by less than $1/50$. Every rejected dual upper bound changes by less than $1/50$. All 482 decisions therefore retain their sign with margin greater than $3/100$. In particular the same 120/58-neighbor pair pattern occurs around every base site $v$ with $Pv$ in this **open four-cube**. The checker also verifies that the $E_8$ simple-root covolume is 1 and $|\det(R;P)|=400$. The cube has internal volume $(1/50)^4=1/6{,}250{,}000$, so regular-model-set uniform distribution gives the explicit base-site density

$$\rho_U=\frac{1}{400\cdot6{,}250{,}000}
=\frac1{2{,}500{,}000{,}000}$$

per unit four-volume in the displayed $R$ coordinates. The total frequency of the pair pattern may be larger because it can occur at offsets outside this certified cube. The [JSON receipt](elser_voronoi_positive_density_corrector.json) records the exact rank, margin and covolume controls.

On each such pair, keep every other incident vertex at the affine value $f(v)=(Rv)_0$ and vary only the two central values. The translated local quadratic is the already checked one, with exact improvement

$$\delta E
=\frac{60(4\sqrt5-7)^2}{6959}
=0.0325925557696\ldots>0.$$

The root graph has degree at most 240. A pair has two variable vertices, and at most $2\cdot2\cdot241=964$ candidate base sites have a variable vertex equal or adjacent to one of them. A greedy choice therefore retains at least one out of every 965 positive-density candidate pairs with **no edge between distinct variable pairs**. Their local corrections can be applied simultaneously and their energy improvements add. For large physical regions with affine boundary values, boundary-layer losses are negligible, giving the strict variational upper bound

$$\limsup_{L\to\infty}\frac{E_{\min}(L)}{|B_L|}
\le E_{\rm affine,density}
-\frac{\rho_U}{965}\,\delta E
<E_{\rm affine,density}.$$

The certified gap lower bound in these unnormalized coordinates is $\rho_U\delta E/965=1.35098676765\times10^{-14}$. It is deliberately conservative: the small cube and conflict count were chosen for a clean proof, not to estimate the actual effective coefficient.

This is a **global positive-density consequence** of the exact finite witness for the source-defined mathematical Voronoi window and unit symmetric root-edge conductances. It proves that an affine or averaged-moment energy is not already the minimizing continuum energy in that specified graph. It does not prove the existence or value of the full homogenized operator, and it does not select these unit weights as the thesis's physical conductances. The accepted-window Maxwell, Wilson–Dirac and Lorentzian/QED limits still need their own reciprocal action and correctors; the [current diagram preflight](../../09_strong_yangmills_qed_precision/review_checks_2026-10-02/continuum_preflight_qed_map_audit.md) keeps those distinctions explicit.

The later [exact spatial-symmetry check](elser_voronoi_spatial_symmetry_audit.md) constrains this same unit-weight variational energy to a three-space scalar coefficient and a separate selected-axis coefficient on every symmetric finite region. The corrector changes a coefficient, while the specified Voronoi graph's icosahedral subgroup protects its spatial tensor shape. Neither result identifies that scalar energy with the physical photon or spinor action.

**Reproduction:** `sage -python elser_voronoi_positive_density_corrector_check.py` replays the exact 482 decisions, checks the open-offset bounds and writes the [JSON receipt](elser_voronoi_positive_density_corrector.json).
