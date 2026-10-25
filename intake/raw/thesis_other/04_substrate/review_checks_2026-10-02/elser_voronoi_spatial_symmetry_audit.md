# The Voronoi window keeps exact three-space isotropy of its variational tensor (2026-10-02)

**Continuation, 2026-10-04.** The subgroup calculation below is extended
by an explicit folded pair of root reflections in
[the full H4 calculation](../review_checks_2026-10-04/H4_VARIATIONAL_METRIC_AND_SPINOR_CARRIER.md).
That additional symmetry preserves the same two-shell projection and
window, mixes the fourth coordinate with space, and enlarges the group
to order 14,400. For an action, domain and boundary prescription preserving
this full group, the scalar response has one coefficient, so the earlier
subgroup's two coefficients obey c_s=c_t. The invariant two-form response
also has one coefficient. A 121-site accepted star realizes that Maxwell
constraint with all radial links relaxed. The selected D4/FCC action
boundary stated below still applies. *[exact finite computations;
conditional invariant variational response]*

The [positive-density corrector result](elser_voronoi_positive_density_corrector_audit.md) proves that unit-conductance energy changes under relaxation on the mathematical Elser–Sloane model set. It does not say whether the **shape** of an eventual effective four-dimensional tensor remains isotropic. Chapter 4's explicit golden projection distinguishes its first three $H_3$ spatial rows from the fourth selected axis. The [exact symmetry checker](elser_voronoi_spatial_symmetry_check.py) now determines the tensor constraint from automorphisms of **that same** $E_8$ lattice, projection and source-defined Voronoi window.

Two signed coordinate permutations of the ambient eight-space suffice. In zero-based coordinates they act as $M e_i=s_i e_{\pi(i)}$ for $0\le i<6$ and fix $e_6,e_7$:

| generator | $\pi(0),\ldots,\pi(5)$ | $s_0,\ldots,s_5$ | order |
| --- | --- | --- | ---: |
| $M_5$ | $(0,2,3,5,1,4)$ | $(1,1,1,-1,1,-1)$ | 5 |
| $M_3$ | $(1,2,0,4,5,3)$ | $(1,1,1,1,1,1)$ | 3 |

The checker verifies exactly that both map the full 240-root set onto itself, preserve the Chapter 4 parallel/perpendicular row spaces and induce orthogonal matrices $O_R=RMR^T/(5+\sqrt5)$ and $O_P=PMP^T/(5-\sqrt5)$ with $RM=O_RR$ and $PM=O_PP$. An $E_8$ root-set automorphism preserves $\operatorname{Vor}(E_8)$, hence $O_P$ preserves its projected window $W=P(\operatorname{Vor}(E_8))$. The generated subgroup has 60 elements, with element-order counts $1,15,20,24$ at orders $1,2,3,5$ respectively: the rotational icosahedral census anticipated by Chapter 4's $H_3$ geometry. Both induced physical matrices fix the fourth axis. One is the three-cycle

$$O_3=\begin{pmatrix}0&1&0&0\\0&0&1&0\\1&0&0&0\\0&0&0&1\end{pmatrix};$$

the other is a genuine golden order-five spatial rotation, recorded exactly in the [JSON receipt](elser_voronoi_spatial_symmetry.json).

Consider the unit-weight scalar root-edge energy in a physical four-ball $B_L$ centered at the origin, with affine boundary values $f_\xi(v)=\xi\cdot Rv$. The windowed graph, the ball, and its boundary layer are invariant under these two automorphisms. Therefore its minimized energy is a quadratic function $E_L(\xi)$ obeying $E_L(\xi)=E_L(O_R\xi)$ for both generators. Solving the ten-dimensional symmetric-matrix invariance equations **exactly over $\mathbb Q(\sqrt5)$** gives rank eight and a two-dimensional commutant with basis

$$\operatorname{diag}(1,1,1,0),\qquad
\operatorname{diag}(0,0,0,1).$$

Consequently, at every symmetric finite size,

$$E_L(\xi)=c_s(L)(\xi_0^2+\xi_1^2+\xi_2^2)
+c_t(L)\xi_3^2$$

up to the energy's stated overall normalization. **Spatial isotropy is exact for this mathematical unit-conductance action even though individual accepted vertices have drift and anisotropic moments.** If a homogenized tensor exists, it inherits this $3+1$ form; the argument does not prove its existence, compute either coefficient, equate $c_s$ and $c_t$, or construct Lorentzian time. The previous positive-density corrector bound shows the spatial minimized coefficient is strictly below its affine-energy comparison in the large-region variational sense.

There is an exact **action-selection boundary**. Apply the same 60 transformations to the [rotated 24-hop $D_4$ and twelve-hop FCC witness](elser_fcc_star_slice_audit.md) used in the conditional Chapter 10 photon/electron construction. Its $D_4$ subset has an orbit of **20 distinct stars** and a three-element stabilizer; its FCC subset has an orbit of **60** and trivial stabilizer. The rotated candidate time axis $t$, even identified with $-t$, also has a **60-member orbit and trivial stabilizer**. The order-five generator retains only six of the chosen 24 $D_4$ directions and none of the twelve FCC directions; the order-three generator retains none of either selected subset. Thus the full unit-root graph has the symmetry above, but one selected $D_4$/FCC hopping action **breaks it**. In particular this group fixes the **fourth displayed projection row**, not the witness's rotated Wick axis. Averaging its whole orbit would mix candidate clocks; even the surviving three-element $D_4$ stabilizer does not preserve that $t$. The scalar energy's spatial-isotropy conclusion cannot be copied to that selected photon/spinor action without a derived orientation state, an invariant completion or its own homogenization proof.

The [Chapter 4 axis comparison](elser_111_d4_axis_compatibility_audit.md) adds a second exact distinction: the collective $[111]$ axis has a ten-member orbit up to reversal and is fixed by the displayed three-cycle, whereas the rotated $t$ has 60. The accepted $[111]$-orthogonal root slice has only eight hops at the origin. The physical local clock, bulk chiral orientation and selected FCC time cannot be equated merely because they all arise from the same eight-dimensional projection.

For the QED map, this is a useful division of labor. The cut-and-project symmetry protects the **three-space tensor shape** of the specified full-root scalar energy, while the accepted-window corrector changes its coefficient. Chapter 11's photon face action, Chapter 10's selected Wilson star, the common clock and the Ricci/involution source still need their own reciprocal all-site rules before that scalar result becomes a Maxwell or Dirac continuum theorem.

**Reproduction:** `sage -python elser_voronoi_spatial_symmetry_check.py` writes the [exact symmetry receipt](elser_voronoi_spatial_symmetry.json).
