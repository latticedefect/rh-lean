# The S3/E8 bond action and the polar-normalized golden map

**Date:** 2026-09-09

**Author of the framework:** Tom Blackburn

**Exact receipt:** `11_qm_brandt_arithmetic/sage/189_s3_e8_bond_action_and_polar_map.sage`

**Machine output:** `11_qm_brandt_arithmetic/sage/_out/189_s3_e8_bond_action_and_polar_map.json`

## 1. Question

Receipt 188 proved that the three transverse magic-angle spin/color projections form a
tight frame and that, after normalized transport to the golden Brandt operator plane,
their mismatch squares sum to

$$
H_{\rm sync}
=\frac12\Delta_Z^T\Delta_Z
+\frac12\Delta_X^T\Delta_X.
$$

It left two microscopic questions:

1. Why do the three $S_3$-related color/spin residuals have equal coupling?
2. Can the map from the nonorthonormal geometric basis $(x-y,y-z)$ to the orthonormal
   golden operator basis $(Z_g,X_g)$ be normalized without choosing a fitted matrix?

Receipt 189 answers both questions at the finite algebraic level. It also audits whether
the resulting term is already contained in the existing scalar/Maxwell action.

The result has two parts.

### Positive result

- The exact second moment of the 240 minimal $E_8$ roots is $60I_8$, so any three
  orthonormal cubic spin directions inherit equal microscopic stiffness.
- Every symmetric $S_3$-invariant three-channel coupling matrix is
  $\kappa I+\eta\mathbf1\mathbf1^T$.
- The three magic-angle residuals sum to zero, so the $\eta$ term vanishes identically.
  Only one common stiffness $\kappa$ acts on the transverse sector.
- The positive square root of the geometric Gram matrix supplies an exact normalized
  map to the Hilbert--Schmidt golden operator plane.
- All remaining orthogonal freedom in that map cancels from the tight-frame action.

### Obstruction

The action in receipt 194 has one scalar residual. Its quadratic residual form has rank
one. The new two-cell bond Hessian acts on a four-state pair space and has rank three.
No invertible field redefinition can change rank, so the old one-scalar action cannot
secretly be the new bond action.

The correct conclusion is therefore:

> The bond term is the unique minimal $S_3$- and $E_8$-compatible extension with the
> required field content. Its coefficient equality and metric normalization are derived,
> but the operator-valued pair field is new field content and must be added explicitly.

## 2. Dependency boundary

Receipt 189 verifies the saved completion status of:

- receipt 186: the actual golden Brandt sector and $Z_g,X_g$, 166/166 assertions;
- receipt 187: the positive Ward square, 29/29 assertions;
- receipt 188: the magic-angle tight-frame source, 30/30 assertions;
- substrate receipt 194: the scalar perfect-square/Maxwell completion, all checks passing;
- substrate receipt 195: the $E_8$ exponential-generator continuum bridge, all checks
  passing.

The receipt then reconstructs the $E_8$ root moment and performs its other checks directly.
It does not infer a new result merely from an old prose statement.

## 3. Exact E8 isotropy

The 240 minimal $E_8$ roots consist of:

- 112 roots of the form

$$
(\pm1,\pm1,0,0,0,0,0,0)
$$

with all coordinate placements; and

- 128 half-integral roots

$$
\frac12(\pm1,\ldots,\pm1)
$$

with an even number of minus signs.

Receipt 189 reconstructs all 240 vectors and verifies

$$
\|r\|^2=2
$$

for every root. Their second moment is

$$
\boxed{
\sum_{r\in E_8^{\rm min}}rr^T=60I_8.}
$$

This is the same exact isotropy used by receipt 195 to obtain the continuum Laplacian
normalization of the $E_8$ translation stencil.

Choose any orthonormal three-dimensional subspace carrying the three cubic spin axes.
The restricted moment is

$$
60I_3.
$$

Projecting perpendicular to $[111]$ gives

$$
Q_{111}(60I_3)Q_{111}=60Q_{111}.
$$

Thus the $E_8$ stencil supplies one and the same microscopic quadratic coefficient to
all three cubic spin directions and one isotropic coefficient on their transverse plane.
No separate color stiffness is present in this second moment.

This result is conditional only in its physical use: the three spin/color directions must
be the chosen three-dimensional sector of the $E_8$ translation stencil, and the bond
residual must inherit that stencil weighting.

## 4. S3 forces a single transverse stiffness

Let the three residuals be collected into a channel vector

$$
\mathcal R=(\mathcal R_1,\mathcal R_2,\mathcal R_3).
$$

Start with the most general symmetric channel-coupling matrix

$$
C=
\begin{pmatrix}
c_{00}&c_{01}&c_{02}\\
c_{01}&c_{11}&c_{12}\\
c_{02}&c_{12}&c_{22}
\end{pmatrix}.
$$

Demand invariance under every permutation matrix $P\in S_3$:

$$
P^TCP=C.
$$

Receipt 189 solves all of these linear equations simultaneously. The solution space has
dimension two and is exactly

$$
\boxed{
C=\kappa I_3+\eta\mathbf1_3\mathbf1_3^T.}
$$

Now use the magic-angle frame relation. Since

$$
O_1+O_2+O_3=0,
$$

linearity gives

$$
\Delta_{O_1}+\Delta_{O_2}+\Delta_{O_3}=0.
$$

Therefore the residual triplet lies in the sum-zero standard representation of $S_3$.
On this subspace,

$$
\mathcal R^T
(\eta\mathbf1\mathbf1^T)
\mathcal R
=\eta\left(\sum_i\mathcal R_i\right)^2
=0.
$$

The most general $S_3$-invariant quadratic energy therefore reduces to

$$
\boxed{
\mathcal R^TC\mathcal R
=\kappa\sum_{i=1}^3\|\mathcal R_i\|^2.}
$$

This derives equal coupling in the transverse sector. It is not an additional equality
assumption. The only remaining coefficient is the overall stiffness $\kappa$.

For stability,

$$
\kappa>0.
$$

The value of $\kappa$ fixes the energy scale but not the ground ray.

## 5. Why the raw map is not normalized

The selected geometric basis is

$$
u=(1,-1,0),
\qquad
v=(0,1,-1).
$$

Its Gram matrix is

$$
G_{m geo}
=\begin{pmatrix}
u\cdot u&u\cdot v\\
v\cdot u&v\cdot v
\end{pmatrix}
=\begin{pmatrix}
2&-1\\
-1&2
\end{pmatrix}.
$$

The operator basis $(Z_g,X_g)$ is orthonormal under the Hilbert--Schmidt metric:

$$
G_{m op}=I_2.
$$

Consequently the coordinate identity

$$
u\mapsto Z_g,
\qquad
v\mapsto X_g
$$

is not an isometry. Treating it as one would silently discard the $-1$ overlap of the two
geometric vectors.

## 6. Positive polar normalization

Let

$$
G=egin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$

Its unique positive square root is

$$
\boxed{
S=G^{1/2}
=\frac12
\begin{pmatrix}
1+\sqrt3&1-\sqrt3\\
1-\sqrt3&1+\sqrt3
\end{pmatrix}.}
$$

Receipt 189 verifies

$$
S^T=S,
$$

$$
S^2=G,
$$

and

$$
\det S=\sqrt3>0.
$$

For geometric coefficient vectors $x,y$ in the $(u,v)$ basis, define their operator-plane
coordinates by

$$
\widehat x=Sx,
\qquad
\widehat y=Sy.
$$

Then

$$
\widehat x^T\widehat y
=x^TS^TSy
=x^TGy.
$$

Thus the map is an exact metric isometry from the nonorthonormal geometric coordinates to
the orthonormal golden operator coordinates.

The positive square root is the polar normalization of the raw coordinate identification.
It is not fitted to the Bell state or to the desired Hamiltonian spectrum.

## 7. Explicit magic-angle coordinates

The three transverse projections have $(u,v)$ coordinates

$$
X=
\begin{pmatrix}
2/3&-1/3&-1/3\\
1/3&1/3&-2/3
\end{pmatrix}.
$$

Receipt 189 verifies

$$
(u\ v)X=Q_{111}I_3,
$$

so these columns reproduce the three geometric projected spins. In the nonorthonormal
coordinate metric,

$$
XX^T=G^{-1}.
$$

Apply the polar normalization:

$$
Y=SX.
$$

Then

$$
YY^T
=SX X^TS^T
=SG^{-1}S
=I_2.
$$

Therefore the polar-normalized vectors form the exact unit tight frame needed in receipt
188. Each column still has squared norm $2/3$.

## 8. The orthogonal ambiguity cancels

Every other isometry obtained from the same positive metrics has the form

$$
S'=OS,
\qquad O^TO=I.
$$

Its frame is

$$
Y'=OSX=OY.
$$

Hence

$$
Y'Y'^T
=OYY^TO^T
=OO^T
=I_2.
$$

The tight-frame action depends only on this frame operator, so it is independent of the
orthogonal postcomposition $O$.

Receipt 189 also conjugates all six geometric $S_3$ transformations through the polar map.
Each becomes an orthogonal transformation of the normalized operator plane. Thus the
normalization respects the full permutation geometry; it does not select a preferred color.

There is no need to identify one absolute geometric direction with exactly $Z_g$. The action
is unchanged by the residual $O(2)$ choice.

## 9. The derived bond term

Let $y_i$ be the columns of $Y$, and define

$$
O_i=(y_i)_1Z_g+(y_i)_2X_g.
$$

The normalized tight-frame identity gives

$$
\sum_i y_i y_i^T=I_2.
$$

Therefore

$$
\sum_i\frac12\Delta_{O_i}^T\Delta_{O_i}
=\frac12\Delta_Z^T\Delta_Z
+\frac12\Delta_X^T\Delta_X
=H_{\rm sync}.
$$

The minimal $S_3/E_8$-compatible bond action is consequently

$$
\boxed{
S_{\rm pair}[\psi]
=\frac{\kappa}{4}
\sum_{i=1}^3
\|\Delta_{O_i}\psi\|^2
=\frac{\kappa}{2}
\langle\psi,H_{\rm sync}\psi\rangle.}
$$

Its normalized Euler--Lagrange equation is

$$
\boxed{
\kappa H_{\rm sync}\psi=\lambda\psi.}
$$

For $\kappa>0$, the ground ray is independent of the magnitude of $\kappa$:

$$
\ker(\kappa H_{\rm sync})
=\mathbb K|\Omega\rangle.
$$

The Hessian has rank three and a one-dimensional kernel.

## 10. Relation to the existing action

Receipt 194 uses the single scalar response

$$
X=\Box\sigma+\lambda(\nabla\sigma)^2
$$

and the action term

$$
S_{\rm scalar}\supset-\frac12X^2.
$$

At the level of residual variables, this is a one-dimensional quadratic form. Its Hessian
has rank one.

The pair action instead acts on the four-dimensional two-cell state and has Hessian rank
three. Since invertible field redefinitions preserve rank,

$$
\boxed{1\ne3}
$$

is an exact obstruction to claiming that the pair action was already the scalar square in
different notation.

The fields are also different:

- receipt 194 has one spacetime scalar $\sigma$ and an auxiliary scalar;
- receipt 189 requires an operator-valued two-cell field $\psi\in G\otimes G$;
- the residuals carry a three-channel $S_3$ label before transverse reduction.

Thus the new term must be written explicitly as additional field content.

## 11. The minimal extended action

The honest action-level proposal is

$$
\boxed{
S_{\rm ext}
=S_{191-195}[g,\sigma,f,A_\mu,\Phi]
+\frac{\kappa}{4}
\sum_{\langle xy\rangle}
\sum_{i=1}^3
\left\|
\Delta_{O_i}^{(xy)}\psi_{xy}
\right\|^2.}
$$

Here:

- $S_{191-195}$ denotes the existing scalar/Maxwell/gravity sector;
- $\langle xy\rangle$ denotes a physical two-cell bond;
- $\psi_{xy}$ lies in the golden tensor product on that bond;
- $O_i$ are the three polar-normalized magic-angle operators;
- $S_3$ and the $E_8$ second moment force their common coefficient;
- $\kappa>0$ supplies stability.

This extension has no independent $Z$- and $X$-channel coupling constants. Its only new
quadratic scale is $\kappa$.

The receipt does not calculate $\kappa$ from the old scalar couplings, Newton's constant or
the lattice spacing. It proves that these symmetries reduce the channel-coupling freedom to
that one overall scale.

## 12. What has been derived

The following statements are exact:

1. The reconstructed minimal $E_8$ shell has 240 roots of squared norm two.
2. Its second moment is $60I_8$.
3. The three cubic directions inherit equal weight $60I_3$.
4. The transverse restriction is $60Q_{111}$.
5. The space of symmetric $S_3$-invariant coupling matrices is
   $\operatorname{span}\{I,\mathbf1\mathbf1^T\}$.
6. The all-ones coupling vanishes on the sum-zero residual triplet.
7. A single common transverse stiffness remains.
8. The geometric Gram matrix is $\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)$.
9. The raw coordinate identity is not isometric.
10. Its positive polar normalization is the displayed $\sqrt G$.
11. The normalized magic-angle coordinates resolve $I_2$.
12. All orthogonal map ambiguity cancels from the tight-frame action.
13. The normalized $S_3$ representation is orthogonal.
14. The resulting bond action is exactly $\kappa H_{\rm sync}$.
15. Its Hessian has rank three and one ground ray.
16. The previous one-scalar action has rank one and cannot equal it.
17. Receipt 189 passes **43/43 exact assertions**.

## 13. What remains assumed or open

The following steps remain physical assumptions:

1. The microscopic field content includes a two-cell operator-valued field
   $\psi_{xy}\in G\otimes G$.
2. The bond residual is the diagonal gluing residual
   $\Delta_O=O\otimes I-I\otimes O^T$.
3. The pair term couples to the scalar/Maxwell/gravity action rather than describing an
   independent sector.
4. The chosen three-dimensional $E_8$ sector is the physical cubic spin/color sector.
5. The finite tensor factors acquire the required Lorentzian spacetime localization.
6. The overall stiffness $\kappa$ is derived from microscopic parameters.
7. The Born frequency measure and complex-time terminal dynamics of receipts 184--185 are
   dynamically realized.

The first three items are field-content questions, not missing matrix algebra. They cannot
be solved by another basis change.

## 14. Verdict

The equal channel coupling and metric normalization are no longer arbitrary:

$$
\boxed{
E_8\text{ isotropy}
+S_3\text{ invariance}
+\theta_{\rm magic}
+\text{polar normalization}
\Longrightarrow
S_{\rm pair}
=\frac{\kappa}{4}
\sum_i\|\Delta_{O_i}\psi\|^2.}
$$

This action has exactly one channel stiffness, reproduces the golden Ward square and selects
the Bell/coevaluation ray uniquely.

But it is an extension of the existing action, not a rediscovery of a hidden term. The rank
obstruction proves that the old single-scalar square cannot supply the operator-valued pair
sector by itself. The next genuine problem is to derive the new pair field and its coupling
from the microscopic lattice degrees of freedom or show that the theory cannot support that
extension.

**Subsequent refinement (receipts 190--191).** The pair variable has the exact form
$\psi=\operatorname{vec}(T)$, with $T$ an intercell channel transporter: the Ward residual is
its intertwining defect. The 50/50 other-color walk supplies the $A_2$ transverse channel data.
This removes the need to interpret $\psi$ as an unrelated onsite particle, but the rank
obstruction still requires a link sector beyond the old scalar residual. Deriving $T$ and its
coefficient from the seven prism-cell boundary transitions remains open.
