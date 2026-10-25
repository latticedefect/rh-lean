# A rotated D4 slice of the Elser–Sloane shell gives an exact local FCC star (2026-10-02)

The displayed Chapter 4 map $R_\parallel:\mathbb R^8\to\mathbb R^4$ sends the 240 $E_8$ roots into two 120-root $H_4$ shells. The [exact check](elser_fcc_star_slice_check.py) uses that matrix and root enumeration over $K=\mathbb Q(\sqrt5)$, with $s=\sqrt5$ and $\varphi=(1+s)/2$.

## The displayed coordinate slice is insufficient

Setting the fourth displayed coordinate of $R_\parallel r$ to zero leaves 60 roots, in two equal-spatial-norm groups of 30. Dropping that coordinate from all 240 roots gives seven nonzero spatial norm groups. At one common squared norm $\ell^2$, an FCC twelve-star needs six antipodal pairs with cross inner products in $\{0,\pm\ell^2/2\}$. The largest compatible set in either 30-vector zero-time group has three pairs; the largest in any full-shadow group also has three. Thus neither that coordinate slice nor simple deletion of the fourth coordinate yields an FCC twelve-star at one radius. This tests only the specified coordinate maps.

## An explicit rotated four-plane witness

Define four vectors in the projected four-space:

\[
\begin{aligned}
e_1&=(1,\tfrac12,-\tfrac{s+1}{4},\tfrac{s-1}{4}),\\
e_2&=(1,-\tfrac12,\tfrac{s+1}{4},\tfrac{1-s}{4}),\\
e_3&=(0,-\tfrac12,\tfrac{3-s}{4},\tfrac{s+3}{4}),\\
t&=(0,-\tfrac{s}{2},-\tfrac{s+1}{4},\tfrac{1-s}{4}).
\end{aligned}
\]

Their exact Gram matrix is $2I_4$. All 24 vectors $\{\pm e_i\pm e_j:1\le i<j\le4\}$ occur in the **inner** norm-four $H_4$ image shell and form a $D_4$ or 24-cell root subsystem. The twelve vectors $S=\{\pm e_i\pm e_j:1\le i<j\le3\}$ are perpendicular to $t$. In the orthonormal basis $e_i/\sqrt2$, $S$ is the FCC cuboctahedron star up to common scale. Each direction has four nearest neighbors among those twelve. With $P_t=tt^{\mathsf T}/2$,

\[
\sum_{v\in S}vv^{\mathsf T}=16(I_4-P_t).
\]

Existence does not select this orientation: five distinct $D_4$ reflection subsystems contain one fixed root of the inner $H_4$ shell. The thesis's physical spin, window or boundary rule would need to choose among them.

The later [axis-compatibility check](elser_111_d4_axis_compatibility_audit.md) makes that selection issue exact. Chapter 4 distinguishes its displayed fourth local-time candidate from the collective $[111]$ compression/chiral direction; neither is an axis of an equal-shell projected $D_4$ root star. The rotated $t$ used below is a third direction. The source-defined Voronoi window's $[111]$-orthogonal root slice at the origin has eight accepted hops (six planar and two normal), not this FCC twelve-star.

The outer-shell copy $\varphi S$ is present too. The independent [Voronoi-window certificate](elser_voronoi_window_certificate_audit.md) accepts all 24 roots of the golden-scaled $\varphi D_4$ at the origin, including all twelve of $\varphi S$. At its certified off-center vertex only nine of those 24 and **five** of those twelve remain. This is a local witness, not an all-vertex FCC neighbor law. The check replays the certificate's root-order hash and membership decisions.

## Complex time aligned with the same chosen axis

Over $K(i)$, set $W_t=I_4+(i-1)P_t$. Exact multiplication gives

\[
W_tW_t^\dagger=I_4,\qquad W_tW_t^{\mathsf T}=\eta_t=I_4-2P_t.
\]

The bilinear metric is negative on $t$ and positive on the three FCC axes. Receipt 196 proves isotropic second and fourth tensors for the **complete** projected root multisets, so applying $W_t$ continues those tensors to corresponding $\eta_t$ tensors. This is an algebraic Wick continuation. It neither makes the point-dependent windowed graph a real Lorentzian generator nor dynamically selects $t$. Chapter 4's separate proposed local-time direction and collective $[111]$ axis must not be identified with this auxiliary witness without an additional map.

## Conditional first gauge vertex

Rescale $S$ to the Chapter 10 FCC directions $v=(\pm1,\pm1,0)$ and permutations. Then $\sum_vv_iv_j=8\delta_{ij}$. If a **chosen** Peierls/Wilson link phase gauges the Chapter 10 Hermitian FCC Hamiltonian, differentiating that same kernel gives, up to the charge-sign convention,

\[
V_j(k,k)=e\,\partial_{k_j}\mathcal H_a(k),\qquad
V_j(0,0)=\frac e8\sum_v(\boldsymbol\alpha\cdot v)v_j=e\alpha_j.
\]

For a straight Wilson line on each hop, one finite-momentum convention is

\[
V_j(k+q,k)=e\int_0^1\partial_{k_j}\mathcal H_a(k+u q)\,du,\qquad
q_jV_j=e[\mathcal H_a(k+q)-\mathcal H_a(k)].
\]

The second equality is the fundamental theorem of calculus. This is a **conditional spatial bare vertex**. It does not derive a transverse photon action, a physical level-197 electron state, the windowed continuum kernel or the on-shell loop form factor $F_2(0)$.

**Reproduction:** run sage -python elser_fcc_star_slice_check.py and sage -python elser_voronoi_window_certificate.py. The first checks the exact shell, Gram, incidence, window overlap and aligned Wick algebra; the second replays 480 exact primal/dual window decisions.
