# Exact matching of the Fricke phase family to the chiral lift

This calculation continues the [Dirac restriction](FRICKE_DIRAC_CELL_ACTION_2026-09-12.md)
using the operators already defined in
[receipt 173](../11_qm_brandt_arithmetic/sage/173_spiraling_involution_brandt.sage)
and [receipt 180](../11_qm_brandt_arithmetic/sage/180_involution_energy_ricci_compression.sage).
The statements below are exact finite matrix identities. They do not assume
an identification of a graph parameter with a physical angular velocity.

## 1. Fix the carrier and basis

Let \(W=B_{167}\), and retain the existing diagonal phase charge
\[
Q=e_4e_4^T+e_7e_7^T-e_6e_6^T-e_8e_8^T.
\]
Its support projector is \(P=Q^2\). Use the ordered active basis
\((e_4,e_7,e_6,e_8)\), with embedding \(E:\mathbb C^4\to\mathbb C^{15}\).
All four weights are one, so \(E^\dagger GE=I_4\), where
\(G=\operatorname{diag}(1/w_i)\) is the Brandt metric. The restrictions are
\[
W_4=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix}=\gamma^0,
\qquad Q_4=\begin{pmatrix}I_2&0\\0&-I_2\end{pmatrix}=\chi.
\]
Therefore
\[
\boxed{W_4Q_4=\begin{pmatrix}0&-I_2\\I_2&0\end{pmatrix}=S},
\qquad S^2=-I_4.
\]
These equations distinguish the operators: \(W_4\) is the order-two
Fricke matrix, while \(W_4Q_4\) is the order-four spinor lift obtained in
the preceding calculation. On the full graph \((WQ)^2=-P\), since \(Q\)
vanishes off the active cells.

Let \(J:\mathbb C^4\to\mathbb C^{16}\) be the previously recorded spinor
isometry, with \(S_8J=JS\). Then \(F=EJ^\dagger\) has rank four and
\[
F S_8=WQ F.
\]
To see this, the invariant orthogonal spinor projector \(JJ^\dagger\)
commutes with \(S_8\), hence \(J^\dagger S_8=SJ^\dagger\), and
\(ES=WQE\). The receipt checks the same relation on the selected spinor
sector. This is a spinor map to the composite \(WQ\); it is different
from the earlier rank-two coordinate map intertwining \(U_8\) with \(W\).

## 2. The same lift occurs in the existing phase family

Define, exactly as in receipt 173,
\[
R_\theta=e^{i\theta Q_4},\qquad
\mathcal W_\theta=R_\theta W_4R_\theta^\dagger.
\]
Since \(Q_4^2=I\) and \(Q_4W_4=-W_4Q_4\), expansion gives
\[
\boxed{\mathcal W_\theta
=\cos(2\theta)W_4-i\sin(2\theta)S}.
\]
Consequently
\[
\boxed{\mathcal W_{-\pi/4}=iS},\qquad
\mathcal W_\theta^2=I.
\]
The factor \(i\) matters: \(S^2=-I\), whereas \((iS)^2=I\).
The Hamiltonian of the earlier constant-coupling calculation is therefore
\[
H=i m_pS=m_p\mathcal W_{-\pi/4}.
\]
This is an equality with a member of the already defined phase family.
It does not select that phase or determine \(m_p\).

There is also an exact tangent relation. For \(\theta(t)=\omega t\),
\[
\dot{\mathcal W}_0=i\omega[Q_4,W_4]=-2i\omega S.
\]
Thus the same Hermitian matrix \(iS\) is the tangent direction of the
Fricke family at zero phase. Its squared speed gives receipt 180's locked
functional:
\[
\frac18\operatorname{Tr}(\dot{\mathcal W}_0^\dagger
\dot{\mathcal W}_0)=2\omega^2.
\]
The linear generator and quadratic functional are related by this identity;
the functional alone does not specify a Hamiltonian normalization.

## 3. Keep the actual hopping matrix in the calculation

The induced active hopping is
\[
A=E^\dagger GB_2E
=\begin{pmatrix}0&T\\T&0\end{pmatrix},\qquad
T=\begin{pmatrix}0&1\\1&1\end{pmatrix},\qquad T^2-T-I_2=0.
\]
Equivalently \(A=\gamma^0(I_2\otimes T)\). Since \(R_\theta\) commutes
with \(I_2\otimes T\),
\[
A_\theta=\mathcal W_\theta(I_2\otimes T),\qquad
\boxed{A_{-\pi/4}=iS(I_2\otimes T)}.
\]
This is the existing hopping expressed in the same phase frame, with its
channel matrix retained. It is not generally a scalar multiple of \(iS\).
The two eigenvalues of \(T\) are \(\lambda_+=\varphi\) and
\(\lambda_-=-\varphi^{-1}\). They label channels of this induced matrix;
identifying the channel index with a physical spin index is not needed here.

To include the existing connection, use the centered operator
\(D_\omega=a A+\omega Q_4\), where \(a\) and \(\omega\) have the same
units. Receipt 173 uses \(a=1\). Constant phase conjugation gives
\[
R_{-\pi/4}D_\omega R_{-\pi/4}^\dagger
=a\,iS(I_2\otimes T)+\omega\chi.
\]
On a \(T\)-eigenchannel,
\[
H_\lambda=a\lambda\,iS+\omega\chi,\qquad
H_\lambda^2=((a\lambda)^2+\omega^2)I.
\]
This matches the earlier rest calculation with
\(m_s=0\), \(m_p=a\lambda\), \(h=-\omega\). For a normalized state
initially in the positive \(\chi\) sector of that channel,
\[
\Pr(+\to-)=\frac{(a\lambda)^2}{(a\lambda)^2+\omega^2}
\sin^2\!\left(\frac{t\sqrt{(a\lambda)^2+\omega^2}}{\hbar}\right).
\]
Here \(\omega\) is the connection coefficient in the operator. If it is
written as a phase velocity, the corresponding energy coefficient is
\(\hbar\dot\theta\), with sign fixed by the chosen frame convention.

For \(\omega=0\), \(a\ne0\), the individual first exchange times are
\[
t_+=\frac{\pi\hbar}{2|a|\varphi},\qquad
t_-=\frac{\pi\hbar\varphi}{2|a|},\qquad
\boxed{t_-/t_+=\varphi^2}.
\]
There is no nonzero time when both channel propagators are proportional to
\(S\) simultaneously: each would require its cosine to vanish, making
\(\varphi^2\) a ratio of odd integers, contrary to its irrationality.
Thus the scalar-coupling result applies channel by channel; it cannot be
silently applied to this whole four-component hopping matrix.

Finally, the active space is an induced block, not an invariant subspace of
the full hopping. The exact exit rank is two; the odd Fricke combinations
cancel at the exits while the even combinations couple out. The full
connection determinant remains
\[
\det(3I_{15}-B_2-\omega Q)=36\omega^2(29\omega^2-165).
\]
These facts delimit the induced-block evolution without changing its exact
matrix identities.

## Verification

[The matching script](sage/fricke_existing_phase_match_2026_09_12.sage)
passes **23 exact checks**, including the weighted embedding, previously
recorded spinor isometry, phase identity, golden channel equation and
connection response. The [receipt](sage/_out/fricke_existing_phase_match_2026_09_12.json)
records source hashes for this calculation and receipts 173 and 180.
The earlier [coupling diagnostics](sage/fricke_coupling_extraction_2026_09_12.sage)
test different Chapter 10 blocks; their zero coefficient is not an absence
claim about this existing phase family.
