# What the existing Connes triple fixes about the involution clock

Date: 2026-09-12. Context: Tom Blackburn's substrate construction and the proposed
internal involution around the balanced 111 direction. This note gives an exact
operator construction using the existing Chapter 5 triple. Identifying its parameter
with physical time or its two-dimensional blocks with spatial planes is conditional.

## 1. Use the actual triple

Chapter 5, §5.5.10 and receipts 34–36 specify

\[
\mathcal A=C^{15},\quad \mathcal K=\mathcal H_V\oplus\mathcal H_E,
\quad D=\begin{pmatrix}0&d^*\\d&0\end{pmatrix},\quad
\gamma=\begin{pmatrix}I_{15}&0\\0&-I_{38}\end{pmatrix},
\quad d^*d=H=3I-B_2(167).
\]

Adjoints use the stated weighted Hilbert inner product. In particular
\(D^*=D\), \(\gamma^*=\gamma\), \(\gamma^2=1\), and
\(\gamma D=-D\gamma\). The real structure is antiunitary with
\(J^2=1,JD=DJ,J\gamma=\gamma J\). The lifted Fricke symmetry \(U_W\)
commutes with both \(D\) and \(\gamma\); it is distinct from \(J\).

This is substantially more data than a list of eigenvalues. It fixes a represented
algebra, graph conductances, a normalized dimensionless first-order operator,
and a nondegenerate Connes distance. The latter follows from

\[
\|[D,\pi(a)]\|^2=\max_j\frac12\sum_{i\ne j}B_{ji}|a_j-a_i|^2.
\]

The axioms alone do not uniquely select this particular triple. Once it is selected,
its displayed normalization fixes these quantities; we should use them rather than
introduce an unrelated oscillator operator.

## 2. Exact involution transport theorem

For a real dimensionless parameter \(\tau\), choose the Dirac-generated unitary
\(U(\tau)=e^{-i\tau D}\), and define

\[
M(\tau)=U(\tau)\gamma U(\tau)^*=e^{-2i\tau D}\gamma.
\]

The last equality follows by expanding the exponential and using
\(\gamma D^k=(-1)^kD^k\gamma\). Unitary conjugation proves
\(M^*=M\), \(M^2=1\). Differentiation and multiplication give

\[
\boxed{\dot M=-i[D,M],\qquad
M(\tau+\delta)M(\tau)=e^{-2i\delta D}.}
\]

Indeed, moving the middle \(\gamma\) through the second exponential turns
\(e^{-2i\tau D}\) into \(e^{2i\tau D}\), leaving the displayed increment.
This is the precise operator version of successive reflections producing a rotation.
The flow has been defined using \(D\); a spectral triple does not by itself assert
that this flow is physical time evolution. Using \(D^2\) as generator instead makes
\(\gamma\) stationary, since \([D^2,\gamma]=0\).

For a normalized vertex eigenvector \(e\) with \(He=he\), \(h>0\), put
\(f=de/\sqrt h\). Then \(\|f\|=1\), and on the ordered basis \((e,f)\),

\[
D_h=\sqrt h\,\sigma_x,\qquad\gamma_h=\sigma_z,\qquad
M_h(\tau)=\cos(2\sqrt h\tau)\sigma_z-
\sin(2\sqrt h\tau)\sigma_y.
\]

The constant unitary \(T=\operatorname{diag}(1,i)\) turns this into
\(T^*M_hT=\cos(2\sqrt h\tau)\sigma_z-\sin(2\sqrt h\tau)\sigma_x\),
a real planar reflection whose axis angle is \(-\sqrt h\tau\) in this convention.
Its configuration period is \(\pi/\sqrt h\). Thus the previously derived axial
mirror law has an exact two-dimensional operator realization. The basis \((e,f)\)
consists of vertex and edge modes, not established spatial directions.

There are 14 such nonzero mode pairs and 25 stationary zero directions in this
53-dimensional triple. A choice identifying a pair with a transverse spatial plane
and adjoining a fixed 111 axis gives the axial picture; that spatial identification
does not follow from the block theorem.

## 3. Frequencies, symmetries and normalization

On the two-dimensional golden vertex sector,

\[
h_\pm=\frac{7\pm\sqrt5}{2},\qquad
\omega_\pm=2\sqrt{h_\pm},\qquad
\frac{\omega_+}{\omega_-}=\sqrt{\frac{7+\sqrt5}{7-\sqrt5}}\ne\varphi.
\]

These are frequencies of the rotating involution components. The phase of its
reflection axis advances at half that rate. The golden ratio previously obtained
for an isolated frustrated pentagon concerns a different operator and cannot be
substituted for this ratio. A physical map between the two systems must account for
their different spectra.

The existing symmetries propagate without adding parameters:

\[
[U_W,M(\tau)]=0,\qquad J M(\tau)J^{-1}=M(-\tau).
\]

The second formula uses anti-linearity: \(J iJ^{-1}=-i\). It supplies a paired
reversal of the parameter, not a preferred arrow of time. The commuting Fricke
operator itself remains stationary under this flow.

Also \(\dot M^2=4D^2\), and the actual matrices give
\(\operatorname{Tr}D^2=82\), hence \(\operatorname{Tr}\dot M^2=328\).
This fixes a dimensionless speed norm once this evolution is chosen; it is not
an independently derived physical kinetic-action coefficient. If \(\tau=E_0t/\hbar\),
the physical frequencies acquire the common factor \(E_0/\hbar\).

## 4. Check that motion is not confused with a changing geometry

A grading of the fixed triple must commute with \(\pi(\mathcal A)\). Although
\(M(\tau)\) remains an involution and anticommutes with \(D\), differentiation at zero gives

\[
\left[\dot M(0),\pi(a)\right]=-2i[D,\pi(a)]\gamma.
\]

This is nonzero for a nonconstant \(a\), including the exactly checked vertex
projection \(a=\delta_0\). Consequently this moving observable cannot generally
replace \(\gamma\) while leaving the represented algebra fixed.

Alternatively conjugate all triple data together: \(\pi_\tau=U\pi U^*\),
\(\gamma_\tau=U\gamma U^*\), \(J_\tau=UJU^*\), and \(D_\tau=UDU^*=D\).
This is a unitarily equivalent triple. Its corresponding state distances and
spectral action are unchanged. Therefore this conjugation alone does not establish
propagating metric deformations, an ergosphere wave, or a Kerr spacetime.

The spectral action supplies an additional organized route to dynamics once a
family of Dirac operators and an action are specified. The original
[Chamseddine–Connes spectral action](https://arxiv.org/abs/hep-th/9606001)
contains a cutoff function and scale. The Chapter 5 finite action
\(\operatorname{Tr}f(D/\Lambda)\) with fixed \(D\) does not determine an arbitrary
neighbor-phase action or a Lorentzian metric merely by being well defined.

Thus the proved improvement is explicit: the existing triple supplies the normalized
generator, grading, phase spectrum and reversal relation for a conditional involution
clock. Deriving physical time along 111 requires the geometric identification and
dynamical prescription; it is not settled by the spectral-triple axioms alone.

## Verification and sources

The accompanying [Sage receipt](sage/connes_dirac_involution_clock_2026_09_12.sage)
checks the actual matrices, mode counts, golden sector, speed norm, obstruction to
using the moving observable as a grading, and universal two-dimensional reflection
block with exact arithmetic. Exponential identities are proved analytically above;
these are not claimed as Lean-kernel-checked theorems.

Primary local sources: Chapter 5 §5.5.10; its Sage receipts 34 and 36;
[the preceding axial-clock note](AXIAL_INVOLUTION_CLOCK_2026-09-12.md).
Canonical Chapter 4, §4.5.7, follows the Fricke-related chiral exchange and its
physical matching problem. The grading-transport proof retained here is a
separate operator construction; it does not replace that exchange.
