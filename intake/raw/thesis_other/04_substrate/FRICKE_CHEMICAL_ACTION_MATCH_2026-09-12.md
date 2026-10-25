# Chemical action, Fricke phase, and the Clifford factor

This continues the [existing phase matching](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md).
The reduction uses the Clifford anticommutator, as formalized by Mathlib's
`LinearAlgebra/CliffordAlgebra/Basic.lean` (`ι_sq_scalar`,
`ι_mul_ι_add_swap`), and elementary matrix conjugation. All claims below
are finite algebraic identities or consequences of the specified action.

## 1. Start with the charged oscillator

[Hartnoll–Yang §6.1, equations 78–87](https://arxiv.org/html/2502.02661v2#S6.SS1)
give a charged bosonic pair with
\[
H_p=(\log p)(N_++N_-),\qquad Q_p=N_+-N_-,\qquad
Z_p=\operatorname{Tr}e^{-sH_p+i\theta_pQ_p}.
\]
On the one-excitation space \((|1,0\rangle,|0,1\rangle)\), these restrict to
\(H_p=(\log p)I_2\) and \(Q=\operatorname{diag}(1,-1)\).
Define exchange of the two states by \(W=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\).
Then \(S=WQ\) obeys \(S^2=-I\). Tensoring this representation with the two
channel labels gives precisely the matrices of the weighted active Brandt
space in order \((4,7,6,8)\), as established in the preceding note.

The Euclidean action in their equation 84 has, apart from its normalization
constant, the kernel
\[
\int_0^1\left(|(\partial_\tau+i\theta_p)\phi|^2
+(s\log p)^2|\phi|^2\right)d\tau.
\]
Its Fourier coefficient at integer \(n\) is
\[
k_n=(2\pi n+\theta_p)^2+m^2,\qquad m=s\log p.
\]
These parameters are dimensionless in the stated unit-period action.

## 2. The kernel has the same Clifford factorization

Set \(\nu_n=2\pi n+\theta_p\). The two-component auxiliary matrix
\[
\boxed{D_n=mW+\nu_nQ}
\]
satisfies
\[
\boxed{D_n^2=(m^2+\nu_n^2)I_2=k_nI_2}.
\]
The proof is simply \(W^2=Q^2=I\) and \(WQ+QW=0\).
Thus the chemical shift occurs in exactly the charge direction used by the
existing Brandt connection.

Keep two angles distinct: \(\theta_p\) is the chemical holonomy, while
\(\alpha\) denotes a change of the Fricke phase frame. The constant unitary
\(R_{-\pi/4}=e^{-i\pi Q/4}\) gives
\[
R_{-\pi/4}WR_{-\pi/4}^{\dagger}=iS,\qquad
R_{-\pi/4}QR_{-\pi/4}^{\dagger}=Q,
\]
and hence
\[
\boxed{D'_n=i mS+\nu_nQ,\qquad (D'_n)^2=k_nI_2.}
\]
No condition \(\theta_p=-\pi/4\) is needed. The constant change of frame
rotates the matrix multiplying \(m\); it leaves the chemical coefficient intact.

**Fourier pairing and multiplicity.** At a fixed frequency \(2\pi n\), a
physical charge doublet has the two scalar kernels
\(m^2+(2\pi n+\theta_p)^2\) and \(m^2+(2\pi n-\theta_p)^2\).
They agree at \(n=0\). At general \(n\), charge conjugation also reverses
the Fourier label: \((n,+)\leftrightarrow(-n,-)\) preserves \(k_n\).
The displayed auxiliary factor concerns one scalar kernel, or this paired
description, rather than identifying those two unequal fixed-frequency kernels.
In particular \(\det D_n=-k_n\) but \(\det D_n^2=k_n^2\).
The original complex bosonic Gaussian contributes \(k_n^{-1}\).
Replacing it by two independent components or by a fermionic determinant
would change the integral. Nor is \(D_n\) the oscillator excitation
Hamiltonian \((\log p)I\): the latter commutes with \(Q\), while
\([D_n,Q]=2mS\).

## 3. Compare the existing Brandt coefficients

The actual active hopping is
\[
A=W\otimes T,\qquad
T=\begin{pmatrix}0&1\\1&1\end{pmatrix},\quad
Q_4=Q\otimes I_2.
\]
Receipt 173 uses the centered connection \(aA+\omega Q_4\), with \(a=1\)
in its normalization. After the same constant frame change this is
\[
a\,iS_4(I_2\otimes T)+\omega Q_4.
\]
For \(T\)-eigenvalue \(\lambda\), the parameter correspondence is therefore
\[
(m,\nu)\longleftrightarrow(a\lambda,\omega),\qquad
\lambda\in\{\varphi,-\varphi^{-1}\}.
\]
This is an exact correspondence of the two-parameter matrix family.
It is not a numerical identification \(s\log p=a\lambda\): at a fixed
prime the two original oscillator pairs have the same energy \(\log p\),
whereas the magnitudes of the two eigenvalues of \(T\) differ.

The coefficient of a moving-frame connection is fixed independently.
For the first-order action
\(\int\psi^\dagger(i\hbar\partial_t-H_0)\psi\,dt\), set
\(\psi'=R_\alpha\psi\), \(R_\alpha=e^{i\alpha(t)Q}\). Substitution gives
\[
\boxed{H'=R_\alpha H_0R_\alpha^{\dagger}-\hbar\dot\alpha Q.}
\]
The coefficient is fixed by the kinetic term and the unit charge. In the
previous notation \(H=i m_pS-hQ\), this gives \(h=\hbar\dot\alpha\)
at the corresponding phase frame. This is an equality of transformed
actions; by itself a change of frame does not add a physical interaction.

The chemical holonomy remains meaningful in the Euclidean boundary data.
Writing \(\phi=e^{-i\theta_p\tau}\xi\) removes the connection locally,
but periodic \(\phi\) implies \(\xi(1)=e^{i\theta_p}\xi(0)\).
Thus the phase factor survives in the trace. Conjugating an operator by
that factor is distinct from inserting it in a trace: the first preserves
the spectrum, while the second weights charge sectors.

## 4. The chemical factors reproduce the golden Brandt determinant

Let \(r=e^{-s\log p}\), \(z=e^{i\theta_p}\). The charged pair contributes
\[
Z_p^{-1}=(1-rz)(1-rz^{-1})=1-2r\cos\theta_p+r^2.
\]
For the weight-two normalization at \(p=2\), write
\(b=2\sqrt2\cos\theta\) and \(r=\sqrt2 u\). Then the denominator is
\(1-bu+2u^2\). The golden Brandt block is
\[
B_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix}=-T,
\qquad b_1=\varphi^{-1},\quad b_2=-\varphi.
\]
Consequently
\[
\boxed{
\prod_{j=1}^2(1-b_j u+2u^2)
=\det(I-uB_g+2u^2I)
=1+u+3u^2+2u^3+4u^4.
}
\]
This is an exact equality of the paired chemical Euler factors with the
golden Bass determinant. It uses the specified normalization change,
not equality of oscillator energies with Brandt eigenvalues.

## Verification

[The Sage calculation](sage/fricke_chemical_action_match_2026_09_12.sage)
passes **27 exact checks**, covering the kernel square, Fourier pairing,
constant frame, moving connection, weighted active block, and golden
polynomial. The [receipt](sage/_out/fricke_chemical_action_match_2026_09_12.json)
records source and input hashes. The action-kernel factorization and
determinant identities are the established results of this calculation.
