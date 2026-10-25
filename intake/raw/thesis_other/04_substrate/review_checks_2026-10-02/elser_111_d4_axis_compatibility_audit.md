# Chapter 4's two time roles and the projected $D_4$ photon witness have distinct axes (2026-10-02)

Chapter 4 §4.1.3 explicitly separates the displayed fourth direction $\mu_4=(0,0,0,1)$ as a **candidate local-time direction** from the collective $[111]$ direction carrying proposed gravity compression and chiral orientation. It does not prove either is Lorentzian time. Later §4.5.2b projects the $[111]$ direction to $(\varphi+1)(1,1,1,0)$. The [rotated $D_4$/FCC witness](elser_fcc_star_slice_audit.md), used as a conditional Chapter 10 photon/electron comparison, instead selects a third axis $t=(0,-\sqrt5/2,-(\sqrt5+1)/4,(1-\sqrt5)/4)$ for its algebraic Wick continuation. The [exact checker](elser_111_d4_axis_compatibility_check.py) tests whether the root geometry equates any of these axes before a physical selection law is imposed.

The [60-element projected spatial subgroup](elser_voronoi_spatial_symmetry_audit.md) gives a useful symmetry distinction. Up to reversal, $[111]$ has a **ten-axis orbit** and a six-element stabilizer; the displayed fourth row is fixed; the selected $D_4$ witness's $t$ has a **60-axis orbit** and trivial stabilizer. The exact three-cycle of the first three displayed coordinates fixes $[111]$, matching its geometric threefold role. It moves the selected $D_4$/FCC star. This is a relation among projection orientations; the separate [Fricke/Ricci graph involution](../../12_cosmology_gravity/review_checks_2026-10-02/involution_ricci_matter_source_audit.md) has not been shown to choose an element of this spatial orbit or to lock one of its signs.

| direction | role in the current source | axis orbit up to sign | perpendicular roots in **each** equal-norm shell |
| --- | --- | ---: | ---: |
| $\mu_4$ | candidate local-time row | 1 | 30 |
| $[111]$ | collective compression/chiral axis | 10 | 8 |
| rotated $t$ | conditional $D_4$/FCC Wick witness | 60 | 12 |

There is a sharper equal-shell obstruction. The projected $E_8$ roots form an inner 120-root shell of squared norm $4$ and its exact outer copy $\varphi$ times that shell. Any axis of a four-axis equal-norm $D_4$ root star must be half the sum of two orthogonal roots in one shell: if its roots include $e_i+e_j$ and $e_i-e_j$, their half-sum is $e_i$. Enumerating all **600** distinct half-sums from orthogonal inner-root pairs gives

$$\max\cos^2(t_{D_4},[111])=\frac{9+3\sqrt5}{16}<1,
\qquad
\max\cos^2(t_{D_4},\mu_4)=\frac{7+3\sqrt5}{16}<1.$$

The outer shell has the same directions, so neither Chapter 4 axis is exactly an axis of an equal-shell projected $D_4$ root star. This is a **necessary-axis test** for that specified root-star construction, not a no-go for every possible longer-hop or weighted continuum regulator. The currently displayed witness is farther away: $\cos^2(t,[111])=23/48+\sqrt5/16\simeq0.618921$ and $\cos^2(t,\mu_4)=(3-\sqrt5)/16\simeq0.047746$. None of its twelve selected FCC directions is perpendicular to $[111]$; only two are perpendicular to $\mu_4$.

The exact slice perpendicular to $[111]$ reveals what the source-defined window **does** supply. Each complete projected shell has only **eight** such roots, so an equal-shell twelve-hop FCC spatial star cannot lie in that hyperplane. The [certified Voronoi window](elser_voronoi_window_certificate_audit.md) accepts precisely the **outer** 120-root shell at the origin, hence exactly eight $[111]$-perpendicular root hops there. In the inner-shell normalization these eight are six planar directions in the first-three-coordinate $[111]^\perp$ plane and the pair $\pm2\mu_4$. Their second moment is

$$M_2=\begin{pmatrix}
8&-4&-4&0\\-4&8&-4&0\\-4&-4&8&0\\0&0&0&8
\end{pmatrix},\qquad
\operatorname{spec}M_2=\{12,12,8,0\}.$$

The outer accepted tensor is $\varphi^2M_2$. This **six planar plus two normal** arrangement is an exact projected-root counterpart of Chapter 4's transverse $A_2$/triangular-sheet geometry with a separate fourth direction. It is not a full FCC twelve-star and its three nonzero eigenvalues are not equal under unit edge weights. At the local moment level, multiplying the normal pair's conductance by $3/2$ would give $12(I-gg^T/3)$ for $g=(1,1,1,0)$; that is an **engineered conditional weight**, not a Ricci-derived photon law. The [positive-density corrector](elser_voronoi_positive_density_corrector_audit.md) further shows why even an isotropic averaged moment would not by itself equal the effective operator.

The resulting action requirement is concrete. The thesis's proposed $[111]$ compression/chiral axis, candidate local-time row $\mu_4$, and rotated $D_4$ Wick axis $t$ are three different source-defined directions. An identification of physical QED needs a dynamical rule choosing which axis is the clock, an accepted-site photon/Dirac action on the corresponding spatial hops, and a map from the Brandt involution/Ricci source to that rule. The conditional $D_4$ diagram generator remains mathematically valid on its uniform parent lattice; this exact comparison prevents assigning it Chapter 4's gravity/time interpretation by an unproved axis equality.

**Reproduction:** `sage -python elser_111_d4_axis_compatibility_check.py` replays the exact window and spatial-symmetry certificates and writes the [JSON receipt](elser_111_d4_axis_compatibility.json).
