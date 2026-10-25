# Golden chiral spin, the [111] bulk axis, Kerr rotation, and the Ward photon

## Purpose

This note tests whether the proposed common direction of golden chirality,
bulk compression, Kerr rotation and light can be derived from structures that
already occur in the thesis. The goal is not to write down an alignment
condition and then recover it by definition. The calculation begins with the
axis-selected face quotient of receipt 188, the tetrahedral height deformation
of receipt 186, the equal-spin Kerr cell of Chapter 4, the stationary grand
generator of receipt 193, and the actual level-167 Brandt operators.

The accompanying Sage receipt performs 48 exact checks. Its saved output is
`_out/198_golden_chiral_111_bulk_alignment.json`.

## 1. The golden two-plane produces the [111] chiral axis

Receipt 188 does not select an unspecified two-dimensional space. After the
cubic body diagonal has been chosen, the two surviving antipode-odd modes are

\[
x-y,\qquad y-z.
\]

Their coefficient vectors are

\[
u=(1,-1,0),\qquad v=(0,1,-1).
\]

Let

\[
n=(1,1,1),\qquad \hat n_{111}=\frac{n}{\sqrt3}.
\]

Then

\[
u\cdot n=v\cdot n=0,
\qquad
u\times v=n.
\]

Every three-channel amplitude has the unique orthogonal decomposition

\[
c=(c_R,c_G,c_B)=\bar c\,\mathbf1_3+c_\perp,
\qquad
\bar c=\frac{c_R+c_G+c_B}{3},
\qquad
\mathbf1_3^{\mathsf T}c_\perp=0.
\]

Equivalently,

\[
P_{111}c=\bar c\mathbf1_3,
\qquad
(I-P_{111})c=c_\perp.
\]

The symmetric line is therefore exactly the equal-amplitude, color-balanced
channel, while $u,v$ span the transverse color-imbalance plane. The receipt
also restricts the cyclic permutation
$(c_R,c_G,c_B)\mapsto(c_G,c_B,c_R)$ to this plane and obtains determinant
$+1$. A reflection exchanging two color channels has determinant $-1$.
The oriented area in the transverse plane is consequently invariant under the
threefold color cycle but changes sign under a color reflection. Its
coefficient is a pseudoscalar chirality, while its axial-vector form points on
the invariant color-balanced line.

Thus $u,v$ span the entire plane perpendicular to $[111]$, with an
orientation whose axial normal is $[111]$. For a general path in this plane,

\[
q(s)=a(s)u+b(s)v,
\]

direct expansion gives

\[
\boxed{
q\times\dot q
=\bigl(a\dot b-b\dot a\bigr)n.
}
\]

The signed scalar

\[
\chi_g=a\dot b-b\dot a
\]

is the oriented area rate of the golden two-plane. Its axial-vector form is

\[
\boldsymbol\Omega_g=\chi_g n.
\]

Under microscopic time reversal, $q$ is unchanged while
$\dot q\mapsto-\dot q$, so

\[
\chi_g\mapsto-\chi_g,
\qquad
\boldsymbol\Omega_g\mapsto-\boldsymbol\Omega_g.
\]

This is the first important improvement over the previous wording. The
golden spin is not assigned an arbitrary three-dimensional direction. Once
the already-selected modes $x-y,y-z$ are interpreted as the two spatial
transverse coordinates, their chiral axial vector is forced to lie along
$[111]$.

The transversality hypothesis is essential. The Sage receipt includes a
negative control using a plane containing $n$; its circulation axis is not
parallel to $n$.

## 2. The finite compression flow is normal to the same axis

The independent tetrahedral height deformation uses the triangular face

\[
(1,1,0),\qquad (1,0,1),\qquad (0,1,1).
\]

Its centroid is

\[
c_F=\frac23(1,1,1)=\frac23n.
\]

The moving centre in receipt 186 is

\[
c(s)=(1-s)c_F.
\]

Consequently its compression velocity is

\[
\boxed{
\frac{dc}{ds}=-\frac23n.
}
\]

The face itself lies in $x+y+z=2$, so $n$ is also its exact normal.
Therefore the finite packing's gravity/compression candidate and the golden
chiral axial vector occupy the same unoriented line. Their signs encode
different data: increasing (s) moves the centre in the (-[111]) direction,
whereas $\chi_g$ records the orientation of circulation in the transverse
plane.

## 3. Equal Kerr spin has the same collective direction

The eight-dimensional cell has three independent rotation planes. On the
equal-spin branch their charge vector is

\[
\mathbf J_{\rm K}=(j,j,j)=j n.
\]

This is the existing collective-spin identity of Chapter 4. It gives

\[
(I-P_{111})\mathbf J_{\rm K}=0,
\qquad
P_{111}=\frac13
\begin{pmatrix}
1&1&1\\
1&1&1\\
1&1&1
\end{pmatrix}.
\]

Combining the first three sections yields the finite alignment statement

\[
\boldsymbol\Omega_g\parallel n,
\qquad
\frac{dc}{ds}\parallel n,
\qquad
\mathbf J_{\rm K}\parallel n.
\]

The shared axis is therefore not obtained from one repeated assumption. It
is respectively the oriented normal of the selected golden plane, the normal
of the compressed triangular face, and the collective direction of the three
equal Kerr spins.

## 4. A permutation-invariant variational equation has exactly this kernel

The three spin channels admit a minimal transverse shear energy that can be
written without naming a preferred coordinate axis:

\[
V_\perp(\mathbf J)
=\frac{\kappa}{6}
\left[(J_1-J_2)^2+(J_2-J_3)^2+(J_3-J_1)^2\right].
\]

This expression is invariant under every permutation of the three channels.
It is identically

\[
V_\perp(\mathbf J)
=\frac{\kappa}{2}
\mathbf J^{\mathsf T}(I-P_{111})\mathbf J.
\]

Its Euler derivative is

\[
\boxed{
\frac{\partial V_\perp}{\partial\mathbf J}
=\kappa(I-P_{111})\mathbf J.
}
\]

For $\kappa>0$, the zero-energy and stationary subspace is exactly

\[
J_1=J_2=J_3,
\]

which is the $[111]$ line. An unequal-spin vector has nonzero transverse
energy; the receipt verifies this with an explicit negative control.

More generally, the fixed subspace of the three-channel permutation group is
exactly $\operatorname{span}\{n\}$. Every permutation-equivariant bulk flow
preserves this fixed subspace: if (F(\pi J)=\pi F(J)) and (pi J=J) for all
permutations, then (pi F(J)=F(J)) as well. The receipt checks the corresponding
linearized decomposition

\[
L=\alpha P_{111}+\beta(I-P_{111})
\]

and a nonsymmetric negative control. Therefore an initially equal-spin bulk
remains on the $[111]$ line under an $S_3$-equivariant evolution. Positive
transverse shear additionally makes that line energetically preferred.

This is a valid variational completion, but it is not yet a microscopic
derivation from the scalar/Maxwell action displayed in receipts 191--194. That
action does not presently contain the three spin-channel variable
$\mathbf J$ or the coefficient $\kappa$. The calculation proves the unique
minimal symmetric square and its kernel; it does not pretend the term was
already present.

## 5. The existing rotational chemical potential aligns the signs

Receipt 193 derives, conditional on stationary and axial Killing fields, the
grand generator

\[
G=H-\sum_{i=1}^3\Omega_iJ_i-\Phi_QQ.
\]

On the equal-spin branch

\[
\boldsymbol\Omega=(\omega,\omega,\omega),
\qquad
\mathbf J=(j,j,j),
\]

the rotational term is

\[
-\boldsymbol\Omega\cdot\mathbf J=-3\omega j.
\]

At fixed positive magnitudes, the antiparallel and parallel branches differ
by

\[
G_{\rm anti}-G_{\rm parallel}=6|\omega j|>0.
\]

Thus the sign appearing in the standard rotational chemical-potential term
favors parallel angular velocity and angular momentum. It does not explicitly
break time reversal, because

\[
(\omega,j)\mapsto(-\omega,-j)
\]

leaves $\omega j$ and the grand generator unchanged. The two globally
reversed aligned branches remain exactly paired. Initial or boundary data may
select one of them; the action does not declare one absolute orientation to be
the future.

The proposed framework identification is now narrower and testable:

\[
\boxed{\omega_g\longleftrightarrow\Omega_{\rm Kerr}.}
\]

Once this identification is made, the golden chiral rate and Kerr angular
momentum enter the already-derived (-\Omega J) pairing. The analytic
continuation

\[
t=-i\beta,
\qquad
e^{-itG}\mapsto e^{-\beta G}
\]

then places the same pairing in the complex-time ensemble. What remains open
is the microscopic derivation of $\omega_g=\Omega_{\rm Kerr}$, not the sign or
time-reversal algebra of the grand generator.

## 6. The photon occupies the symmetric channel, but the spatial map remains conditional

The receipt reconstructs the actual level-167 face-to-Brandt intertwiner. It
checks

\[
\mathcal I\operatorname{span}\{x-y,y-z\}=V_g,
\]

where (V_g) is the two-dimensional golden sector with characteristic
polynomial

\[
X^2+X-1.
\]

The longitudinal mode (x+y+z) and pseudoscalar (xyz) lie in the kernel.
At the same time, the constant face function maps to the Brandt photon
$\mathbf1_{15}$, and

\[
\boxed{(3I-B)\mathbf1_{15}=0.}
\]

Independently, the three FCC face-diagonal channel directions satisfy

\[
[110]+[101]+[011]=2[111].
\]

Therefore an equal, color-neutral three-channel amplitude points along the
same $[111]$ line. This supports the statement that the photon rides the
symmetric $[111]$ channel while its transverse golden circulation supplies
the axial chirality.

The remaining boundary is important. The finite intertwiner maps face states
to Brandt states, and the color-direction map sends an equal three-channel
vector to $[111]$. Identifying these two appearances of the symmetric mode as
one Lorentzian photon wavevector is still a framework identification. The Ward
zero is exact; spatial propagation, polarizations and the continuum optical
metric remain to be constructed.

## 7. The static Brandt operator cannot maintain the circulation

In the golden eigenbasis,

\[
B_g=\begin{pmatrix}\varphi^{-1}&0\\0&-\varphi\end{pmatrix},
\qquad
\mathcal J_g=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
\]

The receipt verifies

\[
\mathcal J_g^2=-I,
\qquad
\boxed{
[B_g,\mathcal J_g]
=-\sqrt5\begin{pmatrix}0&1\\1&0\end{pmatrix}\ne0.
}
\]

The static Hecke operator therefore distinguishes the two golden eigenvalues
and cannot itself be the generator of an unforced rotation between them. The
chiral circulation must be sustained by the evolving bulk/rotational sector.
This obstruction is useful: it prevents the alignment result from being
misreported as an automatic symmetry of $B_2(167)$.

## 8. Verdict

The calculation closes a substantial part of the proposed alignment:

| Statement | Status |
|---|---|
| $x-y,y-z$ span the plane perpendicular to $[111]$ | exact |
| The symmetric line is color-balanced and the transverse plane carries cycle-even, reflection-odd chirality | exact |
| The transverse chiral circulation is axial along $[111]$ | exact |
| The tetrahedral compression velocity is along $-[111]$ | exact |
| Three equal Kerr spins have collective direction $[111]$ | exact |
| The $S_3$-invariant shear square has precisely the equal-spin line as its Euler kernel | exact |
| An $S_3$-equivariant flow preserves the equal-spin line | theorem; linearized receipt check |
| The stationary rotational term $-\Omega\cdot J$ is time-reversal even and favors parallel signs | exact, conditional on stationary charges |
| The selected face pair maps to the actual golden Brandt sector | exact |
| The constant face mode maps to the exact Ward photon | exact |
| The Brandt photon is a propagating Lorentzian wave along $[111]$ | identification/open |
| $\omega_g=\Omega_{\rm Kerr}$ | identification/open |
| The scalar/Maxwell action microscopically generates the spin shear term | open |
| The effective action possesses the required Kerr solution | open |
| A Ricci/entropy monotone selects the observed bulk branch | open |

The result is therefore stronger than a proposed alignment equation but
weaker than a complete gravity derivation. The shared $[111]$ axis is forced
by the finite geometry once the axis-selected quotient is accepted. A minimal
permutation-invariant variational square produces the same equal-spin line,
and the existing rotational chemical potential aligns the two spin signs
without destroying the paired time-reversed branch. The remaining problem is
to derive that spin-sector square and the golden/Kerr angular-velocity map
from the microscopic bulk action and then construct the Lorentzian solution.

## Reproduction

From `thesis_final/04_substrate/sage/` run

```sh
sage 198_golden_chiral_111_bulk_alignment.sage
```

The current run ends with `48` checks and `"all_pass": true`.
