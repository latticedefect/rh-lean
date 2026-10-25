# Testing the third route: continuous softening into a sheet

Date: 2026-09-08. Follow-up to Tom Blackburn's request to test the continuous sheet candidate.

## Outcome

**A continuous rank-three → rank-two transition can be constructed from an explicit three-spring energy.** It is not necessary to postulate a double-well polynomial. However, the outcome depends on how compression couples to the cell:

- A smooth positive normal stiffness gives a continuous equilibrium flattening.
- Positive pressure times the **physical volume** gives a cusp at zero signed height and a first-order transition.
- In the pressure-only example, the stable matter height jumps from approximately \(0.720035\) to zero at equal-energy coexistence. Deterministic collapse requires overcoming the remaining barrier or reaching the later loss of local stability.

This tests the local constitutive mechanism; it does not derive its couplings from the Brandt operator or identify its threshold with a black-hole boundary. The triangular face is held fixed throughout, and the other bulk and strain degrees of freedom are not included.

The [receipt](continuous_sheet_soft_mode_audit.sage) passes **36 checks: 35 exact and one numerical collapse-time control**. Its [saved output](_out/continuous_sheet_soft_mode_audit.json) includes the source hash and assumptions.

## 1. Use signed height as the actual geometric order parameter

Keep the triangular face
\[
(1,1,0),\quad(1,0,1),\quad(0,1,1)
\]
fixed, with centroid \(c=(2/3,2/3,2/3)\). Move the fourth vertex to
\[
o(s)=(1-s)c.
\]
This is the existing flattening construction of receipts 185–186, not a new planar projection. The two signs of \(s\) are reflected packings. For the relative-coordinate matrix \(R\),
\[
\det R=-2s,\qquad
\operatorname{spec}(R^TR)=\{1,1,4s^2\}.
\]
Exactly one material direction disappears at \(s=0\), while the face remains nondegenerate. The physical volume is \(|s|/3\), not the signed volume \(s/3\) on both sides.

The earlier distortion variable \(\eta\) in receipt 185 was zero in the intact tetrahedron. Its instability alone did not specify a sheet. Here \(s\) is explicitly the remaining signed normal height: zero means a sheet by construction. That is the additional geometric connection being tested.

## 2. An exact spring energy supplies the local potential

Put three equal Hooke springs between the moving vertex and the fixed face vertices, with spring constant \(k>0\) and rest length \(\ell_0=\sqrt2\). Their common length is
\[
\ell(s)=\sqrt{\frac{2+4s^2}{3}}.
\]
The elastic energy reduces exactly to
\[
E_{\rm el}(s)
=\frac{3k}{2}\bigl[\ell(s)-\sqrt2\bigr]^2
=k\left[\sqrt{1+2s^2}-\sqrt3\right]^2.
\]
It is even in \(s\), vanishes at the two regular tetrahedra \(s=\pm1\), and has a nonzero compression cost at the sheet.

Its force and curvature are
\[
E_{\rm el}'(s)=4ks\left(1-\frac{\sqrt3}{\sqrt{1+2s^2}}\right),
\qquad
E_{\rm el}''(s)=4k\left(1-\frac{\sqrt3}{(1+2s^2)^{3/2}}\right).
\]
Near zero,
\[
E_{\rm el}(s)=E_{\rm el}(0)
+2k(1-\sqrt3)s^2+k\sqrt3\,s^4+O(s^6).
\]
Thus the negative quadratic and positive quartic coefficients follow from this specified elastic geometry. They are not fitted to a desired transition. The choice of Hooke springs, fixed face and \(k\), however, is still constitutive—not derived microscopic dynamics.

## 3. Smooth normal loading gives the continuous route

Add an independent smooth normal loading energy
\[
F_\Gamma(s)=E_{\rm el}(s)+\frac{\Gamma}{2}s^2,
\qquad \Gamma\ge0.
\]
Writing \(y=\sqrt{1+2s^2}\ge1\) makes the global minimization elementary:
\[
F_\Gamma(y)
=\left(k+\frac{\Gamma}{4}\right)y^2
-2k\sqrt3\,y+3k-\frac{\Gamma}{4}.
\]
It is strictly convex in \(y\). Consequently,
\[
s_*^2=
\max\left\{0,\frac12\left[
\frac{3}{(1+\Gamma/(4k))^2}-1\right]\right\}.
\]
At zero load, \(s_*=\pm1\). As the normal stiffness increases, both mirror packings flatten continuously, reaching
\[
\boxed{\Gamma_c=4k(\sqrt3-1),\qquad s_*=0.}
\]
Below the threshold, the nonzero equilibria have positive height curvature; at the threshold the quadratic height stiffness vanishes and the positive quartic term remains. Above it, the sheet is the unique height minimum.

The material Gram eigenvalues along this equilibrium path are \(1,1,4s_*^2\). This is an actual continuous rank-loss path for the local matter geometry, rather than merely an unstable unspecified distortion.

It is an **equilibrium** result. With bounded overdamped mobility, reaching exactly zero at the critical load is asymptotic: the force near zero is \(4k\sqrt3\,s^3+O(s^5)\). Finite-rate loading has critical slowing and does not automatically track the equilibrium curve. Nor has \(\Gamma\) been identified with a Kerr–Newman discriminant or with the golden-mode source.

## 4. Retaining pressure times volume changes the transition

The earlier compression proposal used a pressure-volume coupling. In this signed-height geometry its mirror-even form is
\[
F_{\Gamma,p}(s)=E_{\rm el}(s)+\frac{\Gamma}{2}s^2+\frac{p}{3}|s|,
\qquad p>0.
\]
The absolute value matters. Replacing it by \(s\) across the mirror would change the physical volume and explicitly break the reflection symmetry.

For every positive \(p\), the sheet is already a local minimum: its two one-sided slopes are \(\pm p/3\). A nonzero tetrahedral minimum can coexist with it. This is the origin of a discontinuous transition, without inserting an artificial double-well barrier.

The coexistence curve can be solved exactly. Let
\[
y=\sqrt{1+2s_j^2}>1,\qquad s_j=\sqrt{\frac{y^2-1}{2}}.
\]
Equality of the tetrahedron and sheet energies, together with stationarity at \(s_j\), gives
\[
\boxed{
p=\frac{6k\sqrt3\,(y-1)^2}{y\,s_j},
\qquad
\Gamma=4k\left[\frac{2\sqrt3}{y(y+1)}-1\right].
}
\]
For the part of this curve with \(\Gamma\ge0\), both minima are admissible. The nonzero minimum's curvature is
\[
F''(s_j)=
\frac{4k\sqrt3(2y+1)(y-1)}{y^3(y+1)}>0.
\]
Also \(\Gamma<\Gamma_c\) for every \(y>1\): pressure makes the sheet energetically competitive before the smooth-load critical point. For arbitrarily small but nonzero pressure the jump is nonzero, tending continuously to zero only as \(p\to0\).

These are global competing minima within the one-height model. On \(s>0\), the curvature \(4k[1-\sqrt3/(1+2s^2)^{3/2}]+\Gamma\) increases strictly, so the derivative can have at most two zeros: an intervening maximum and the nonzero minimum. There are no additional positive-height minima hiding below the coexistence pair.

## 5. A pressure-only calculation: coexistence is not yet collapse

Set \(\Gamma=0\), leaving only the spring energy and pressure-volume load. The equal-energy point is
\[
y_j=\frac{\sqrt{1+8\sqrt3}-1}{2},
\qquad
s_j\simeq0.7200351223,
\qquad
\frac{p_{\rm coex}}{k}\simeq1.8455960151.
\]
At that point the system can change from finite height directly to the sheet. But a noiseless overdamped trajectory does not jump over an energy barrier merely because the global energy ordering changes.

The tetrahedral local minimum survives until its curvature vanishes:
\[
y_{\rm sp}=3^{1/6},
\qquad
s_{\rm sp}=\sqrt{\frac{3^{1/3}-1}{2}},
\qquad
\frac{p_{\rm sp}}{k}\simeq2.4955563322.
\]
Thus coexistence, nucleation/barrier crossing and deterministic loss of local stability are different thresholds. This is an explicit metastability interval, not an unresolved numerical error.

Above \(p_{\rm sp}\), the positive-height branch has no stationary minimum. For unit \(k\), unit height mobility, \(\Gamma=0\), \(p=3\) and \(s(0)=1\), the overdamped law reaches \(s=0\) in finite time:
\[
\tau_{\rm hit}
=\int_0^1
\frac{ds}{4s[1-\sqrt3/\sqrt{1+2s^2}]+1}
\simeq2.9625484227.
\]
The integral is a numerical control, not an exact decimal prediction. Finite arrival itself follows from the force bound
\[
F'(s)\ge\frac{p-p_{\rm sp}}3>0
\quad(0\le s\le1),
\qquad
\tau_{\rm hit}\le\frac{3}{p-p_{\rm sp}}
\]
in these unit conventions. After arrival, the overdamped subgradient flow can remain on the sheet. It does not automatically cross into the mirror tetrahedron; crossing needs inertia, different forcing or a separate continuation rule.

This finite-time result concerns the **independent height \(s\)**. It does not undo the earlier proof that the original jitterbug coordinate \(t\), obeying \(\dot t\propto-t^2\), approaches zero only asymptotically.

## 6. What the third candidate now means

The continuous candidate is viable in a specified elastic model under a smooth normal load. It is no longer just a zero Hessian for an unspecified distortion. However, the already-proposed positive pressure-volume coupling makes a first-order transition the relevant competitor, and in the pressure-only model it generates that transition directly.

The model does not choose \(\Gamma\), \(p\), \(k\), the height mobility, or their dependence on the golden excitation and gravitational parameters. It also holds the triangular face fixed; stability against its deformation and against all other bulk modes is untested. A rank-two matter cell still does not establish suppression of the bulk's out-of-plane propagation.

Accordingly, the next physical discriminator is **which loading energy the microscopic cell dynamics supplies**, not which polynomial can be made to have a sheet minimum. Matching a transition threshold to Kerr–Newman extremality, a horizon or Turok's boundary requires additional equations. No such match is fitted into these tests.

### Provenance and verification

The exact flattening and mirror geometry comes from [receipt 185](185_tetrahedral_quark_kerr_newman_breaking_limit.sage) and [receipt 186](186_tetrahedral_sheet_black_mirror_parity.sage). The earlier [endpoint audit](spacetime_endpoint_rank_and_shear_audit.md) distinguishes this independent height from the original jitterbug coordinate.

The matrix calculation uses the same Gram-positivity reduction documented in that audit's corpus check; no new Lean formalization is claimed. Parameter identities in this receipt are exact Sage algebra; the final arrival-time quadrature is separately marked numerical. The numerical thresholds are dimensionless model values, not measured particle or black-hole parameters.
