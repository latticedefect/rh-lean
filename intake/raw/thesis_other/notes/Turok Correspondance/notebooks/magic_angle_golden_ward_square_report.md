# The magic angle generates the two-channel golden Ward square

**Date:** 2026-09-08

**Author of the framework:** Tom Blackburn

**Exact receipt:** `11_qm_brandt_arithmetic/sage/188_magic_angle_generates_golden_ward_square.sage`

**Machine output:** `11_qm_brandt_arithmetic/sage/_out/188_magic_angle_generates_golden_ward_square.json`

## 1. Result

Tom's statement that the missing two-channel interaction comes from the magic angle has
an exact finite realization.

The correct mechanism is not to attach the two magic-angle fractions separately to the
two Brandt operators. In particular, one must not simply declare

$$
\alpha=\frac13,\qquad \beta=\frac23
$$

in receipt 187's Hamiltonian
$H_{\alpha,\beta}=\alpha K_Z+\beta K_X$. There is no existing derivation identifying
$K_Z$ as the longitudinal channel and $K_X$ as the transverse channel, or vice versa.
That substitution would insert the desired correspondence by hand.

What the cubic geometry actually proves is stronger and cleaner:

1. each of the three cubic spin axes has squared projection $1/3$ along $[111]$;
2. each has squared projection $2/3$ into the plane perpendicular to $[111]$;
3. the three transverse projections meet at $120^\circ$;
4. they form a tight frame resolving the identity on that two-plane;
5. substrate receipt 198 maps this selected transverse plane to the actual golden Brandt
   sector;
6. after choosing a metric isometry from that plane to the Hilbert--Schmidt golden
   operator plane $\operatorname{span}\{Z_g,X_g\}$, the sum of the three projected
   spin/color mismatch squares is exactly receipt 187's two-channel Ward square.

The exact identity is

$$
\boxed{
\sum_{i=1}^3\frac12\Delta_{O_i}^T\Delta_{O_i}
=\frac12\Delta_Z^T\Delta_Z
+\frac12\Delta_X^T\Delta_X.}
$$

Thus the magic angle and the threefold cubic symmetry generate both golden mismatch
channels isotropically. Receipt 188 verifies this with 30/30 exact assertions.

## 2. Dependencies and proof boundary

Receipt 188 reads and checks three prior machine outputs.

### Substrate receipt 198

`04_substrate/sage/198_golden_chiral_111_bulk_alignment.sage` proves, among other
things, that

$$
u=(1,-1,0),\qquad v=(0,1,-1)
$$

span the plane perpendicular to

$$
n=(1,1,1),
$$

that

$$
u\times v=n,
$$

and that the selected face plane maps isomorphically onto the two-dimensional golden
sector of the actual $B_2(167)$ operator. Its saved run has all 48 checks passing.

### QM receipt 186

Receipt 186 extracts the same golden sector as

$$
G=\ker(B_2(167)^2+B_2(167)-I)
$$

and constructs its Hilbert--Schmidt orthonormal anticommuting generators $Z_g,X_g$.
Its saved run has 166/166 assertions passing.

### QM receipt 187

Receipt 187 proves that

$$
H_{\rm sync}
=\frac12\Delta_Z^T\Delta_Z
+\frac12\Delta_X^T\Delta_X
$$

has spectrum $\{0,2,2,4\}$ and a unique coevaluation ground ray. Its saved run has
29/29 assertions passing.

Receipt 188 does not rerun the full Brandt calculation. It verifies these dependency
records, then performs only exact $3\times3$, $2\times2$ and $4\times4$ algebra.

## 3. The exact magic-angle split

Let

$$
e_1=(1,0,0),\qquad e_2=(0,1,0),\qquad e_3=(0,0,1)
$$

be the three cubic spin-axis normals, and define

$$
n=(1,1,1),\qquad \hat n=\frac{n}{\sqrt3}.
$$

The projectors parallel and perpendicular to $[111]$ are

$$
P_{111}=\hat n\hat n^T
=\frac13
\begin{pmatrix}
1&1&1\\
1&1&1\\
1&1&1
\end{pmatrix},
$$

and

$$
Q_{111}=I-P_{111}.
$$

For each spin axis define

$$
\ell_i=P_{111}e_i,
\qquad
t_i=Q_{111}e_i.
$$

Then

$$
e_i=\ell_i+t_i,
\qquad
\ell_i\perp t_i.
$$

Direct calculation gives

$$
\ell_i=\frac13n
$$

for every $i$. Therefore

$$
\|\ell_i\|^2=\frac13.
$$

Since $\|e_i\|^2=1$,

$$
\|t_i\|^2=1-\frac13=\frac23.
$$

Equivalently,

$$
\cos^2\theta_{\rm magic}=\frac13,
\qquad
\sin^2\theta_{\rm magic}=\frac23,
$$

where

$$
\theta_{\rm magic}=\arccos\frac1{\sqrt3}
=\arctan\sqrt2.
$$

These are the longitudinal and transverse fractions of each individual cubic spin.
They are not two coefficients already attached to $Z_g$ and $X_g$.

## 4. The transverse vectors form the chiral 120-degree frame

The three transverse projections are

$$
t_1=\frac13(2,-1,-1),
$$

$$
t_2=\frac13(-1,2,-1),
$$

$$
t_3=\frac13(-1,-1,2).
$$

They obey

$$
t_1+t_2+t_3=0.
$$

For $i\ne j$,

$$
t_i\cdot t_j=-\frac13.
$$

Since $\|t_i\|^2=2/3$,

$$
\frac{t_i\cdot t_j}{\|t_i\|\|t_j\|}
=\frac{-1/3}{2/3}
=-\frac12.
$$

Thus their mutual angle is exactly

$$
\arccos(-1/2)=120^\circ.
$$

This is the same threefold orientation around $[111]$ already used in the thesis's
bulk-chirality construction.

## 5. The tight-frame identity

The central identity is

$$
\boxed{
\sum_{i=1}^3t_it_i^T=Q_{111}.}
$$

Thus the three nonorthogonal projected spins exactly resolve the identity on the
two-dimensional plane perpendicular to $[111]$.

Choose any orthonormal basis $b_1,b_2$ of that plane. Receipt 188 uses

$$
b_1=\frac1{\sqrt2}(1,-1,0),
$$

$$
b_2=\frac1{\sqrt6}(1,1,-2).
$$

Let

$$
c_i=
\begin{pmatrix}
b_1\cdot t_i\\
b_2\cdot t_i
\end{pmatrix}
\in\mathbb R^2.
$$

Then

$$
\|c_i\|^2=\frac23,
\qquad
c_i\cdot c_j=-\frac13\quad(i\ne j),
$$

and the three-dimensional tight-frame identity becomes

$$
\boxed{
\sum_{i=1}^3c_ic_i^T=I_2.}
$$

This is why both golden directions appear. No single projected spin spans the plane, but
the symmetric set of three resolves the complete two-dimensional identity.

## 6. Transport to the golden operator plane

Receipt 186 gives an orthonormal basis of the golden operator plane under

$$
\langle C,D\rangle_{\rm HS}
=\frac12\operatorname{tr}(C^TD):
$$

$$
\langle Z_g,Z_g\rangle_{\rm HS}=1,
\qquad
\langle X_g,X_g\rangle_{\rm HS}=1,
\qquad
\langle Z_g,X_g\rangle_{\rm HS}=0.
$$

Use the tight-frame coordinates to define three golden color/spin operators

$$
O_i=(c_i)_1Z_g+(c_i)_2X_g.
$$

Then the isometry preserves the frame geometry:

$$
\sum_iO_i=0,
$$

$$
\langle O_i,O_i\rangle_{\rm HS}=\frac23,
$$

and

$$
\langle O_i,O_j\rangle_{\rm HS}=-\frac13
\quad(i\ne j).
$$

Therefore the three Brandt-side operators retain exactly the magic-angle transverse
length and $120^\circ$ separation.

The normalized isometry is not unique, but receipt 187 already proved that the isotropic
Ward square is invariant under rotations of the $Z_g,X_g$ axes. Consequently no physical
result below depends on which orthonormal coordinates $b_1,b_2$ were used.

## 7. The three color/spin residuals generate both Ward channels

For every $O_i$ define

$$
\Delta_{O_i}=O_i\otimes I-I\otimes O_i^T.
$$

The residual is linear in its operator:

$$
\Delta_{O_i}
=(c_i)_1\Delta_Z+(c_i)_2\Delta_X.
$$

Therefore

$$
\begin{aligned}
\sum_i\Delta_{O_i}^T\Delta_{O_i}
&=\sum_i
\left((c_i)_1\Delta_Z+(c_i)_2\Delta_X\right)^T
\left((c_i)_1\Delta_Z+(c_i)_2\Delta_X\right)\\
&=\sum_{a,b\in\{1,2\}}
\left(\sum_i(c_i)_a(c_i)_b\right)
\Delta_a^T\Delta_b.
\end{aligned}
$$

The tight-frame coefficient is

$$
\sum_i(c_i)_a(c_i)_b=\delta_{ab},
$$

so the cross terms cancel and the diagonal terms have unit coefficient:

$$
\boxed{
\sum_{i=1}^3\Delta_{O_i}^T\Delta_{O_i}
=\Delta_Z^T\Delta_Z+\Delta_X^T\Delta_X.}
$$

Dividing by two gives the exact Hamiltonian identity

$$
\boxed{
H_{\rm magic}
:=\sum_{i=1}^3\frac12\Delta_{O_i}^T\Delta_{O_i}
=K_Z+K_X
=H_{\rm sync}.}
$$

Using receipt 187's closed form,

$$
H_{\rm magic}
=2I-Z_g\otimes Z_g-X_g\otimes X_g.
$$

This is the exact sense in which the magic angle produces the two-channel interaction.

## 8. Spectrum and ground state

Because $H_{\rm magic}=H_{\rm sync}$, receipt 188 independently checks

$$
\chi_{H_{\rm magic}}(u)=u(u-2)^2(u-4).
$$

Hence

$$
\operatorname{spec}(H_{\rm magic})=\{0,2,2,4\}.
$$

Its kernel is one-dimensional:

$$
\ker H_{\rm magic}
=\mathbb K\left(|f_0f_0\rangle+|f_1f_1\rangle\right).
$$

After normalization,

$$
\boxed{
|\Omega\rangle
=\frac{|f_0f_0\rangle+|f_1f_1\rangle}{\sqrt2}}
$$

is the unique ground ray.

Each individual projected spin/color mismatch square has a two-dimensional kernel. The
unique ray appears only after summing the three magic-angle projections. This confirms
that the full $S_3$ frame, rather than one chosen color direction, supplies both golden
constraints.

## 9. Longitudinal photon versus transverse golden sector

The geometry makes the sector split explicit:

$$
e_i=\underbrace{\frac13n}_{\text{longitudinal squared norm }1/3}
+\underbrace{t_i}_{\text{transverse squared norm }2/3}.
$$

Summing the longitudinal pieces gives

$$
\sum_i\ell_i=n,
$$

the symmetric $[111]$ direction. Summing the transverse pieces gives zero, while their
outer products resolve the transverse plane.

This matches the exact finite organization already established in substrate receipt 198:

- the equal three-channel mode points along $[111]$ and is associated with the Ward
  photon;
- the two selected transverse modes map to the golden Brandt sector;
- their oriented normal is the same $[111]$ line.

The magic angle therefore separates the symmetric photon direction from the transverse
golden matter plane while tying them into one orthogonal decomposition.

Calling the finite symmetric mode a propagating Lorentzian photon still requires the
continuum optical map. Receipt 188 does not erase that boundary.

**Subsequent closure (receipts 189--191).** $E_8$ isotropy and the $S_3$ commutant fix the
common transverse stiffness, the positive polar factor fixes the normalized operator map,
and the 50/50 other-color walk reproduces the same $Q_{111}$ resolution from the six directed
$A_2$ transitions. The remaining microscopic question is the derivation of the intercell
transporter and its coupling from the prism-boundary action.

## 10. What has been derived

The following chain is exact:

$$
\boxed{
\begin{aligned}
\theta_{\rm magic}
&\Longrightarrow
\|\ell_i\|^2=\frac13,
\quad
\|t_i\|^2=\frac23,\\
&\Longrightarrow
\sum_it_it_i^T=Q_{111},\\
&\Longrightarrow
\sum_ic_ic_i^T=I_2,\\
&\Longrightarrow
\sum_i\frac12\Delta_{O_i}^T\Delta_{O_i}
=K_Z+K_X,\\
&\Longrightarrow
\ker H_{\rm magic}=\mathbb K|\Omega\rangle.
\end{aligned}}
$$

No coefficients are fitted to the desired Bell state. The unit coefficients of $K_Z$ and
$K_X$ are the tight-frame resolution of the identity.

Receipt 188 passes **30/30 exact assertions**.

## 11. What remains assumed

Three physical steps are not derived:

1. **Equal color/spin coupling.** The microscopic bond action couples with the same
   positive strength to all three $S_3$-related projected spin/color residuals. Cubic
   symmetry motivates this equality, but the scalar/Maxwell action has not yet produced
   the term.
2. **Operator-plane realization.** The normalized isometry from the geometrically selected
   transverse plane to $\operatorname{span}\{Z_g,X_g\}$ is the physical map for the bond
   observables. Receipt 198 proves the corresponding state-sector intertwining, not this
   microscopic operator coupling.
3. **Tensor composition.** Two physical cells compose by the tensor product used in
   receipts 186--188.

The remaining Born-measure and two-boundary terminal-map assumptions from receipts 184--185
also remain.

## 12. Verdict

Tom's magic-angle identification survives the no-smuggling test in the following exact
form:

$$
\boxed{
\text{three magic-angle spins}
\xrightarrow{\text{transverse projection}}
\text{a tight frame on the golden plane}
\xrightarrow{\text{Ward squares}}
H_{\rm sync}
\xrightarrow{}
|\Omega\rangle.}
$$

The $1/3$ and $2/3$ fractions separate the longitudinal $[111]$ mode from the transverse
golden plane. The $120^\circ$ transverse frame then generates both $Z_g$ and $X_g$ mismatch
channels isotropically. This is why the magic angle can supply the interaction without
choosing either golden axis by hand.

What remains is a microscopic field-theory derivation of the equal $S_3$ bond coupling and
the normalized transverse-to-golden operator map. The finite target those dynamics must
reproduce is now exact.
