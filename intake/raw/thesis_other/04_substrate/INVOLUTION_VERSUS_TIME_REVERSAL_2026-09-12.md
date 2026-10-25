# Involution instead of reversing physical time

Tom Blackburn's clarification, 12 September 2026: “or it involutes.”

**Result.** A fixed internal mirror involution can reverse circulation while
leaving the time coordinate unchanged. This is an exact alternative to the
two-time-history interpretation. The existing in-plane model already has the
required reflection algebra. A moving mirror has an additional circulation
term, so its dynamics cannot be inferred from the involution identity alone.

A separate involutive parity can protect a classical invariant field subspace
if imposed on the full interacting action. An explicit completion does this,
but it modifies the proposed action and does not prove quantum ghost absence.

[Script](sage/involution_interaction_completion_2026_09_12.sage) and
[receipt](sage/_out/involution_interaction_completion_2026_09_12.json):
**24 exact checks pass.** The geometry follows the fully read
[receipt 203](sage/203_inplane_involution_checkerboard.sage).

## 1. A mirror flips circulation without reversing the clock

An involution is an operation M satisfying M²=I. The existing internal mirror is

\[
M_\theta=R_\theta ZR_\theta^T,\qquad
Z^2=I,\quad Z^T=Z,\quad\det Z=-1.
\]

Consequently Mθ²=I and det Mθ=−1. For a planar position q and momentum p,
apply the fixed mirror to the phase-space state:

\[
(q,p)\mapsto(M_\theta q,M_\theta p).
\]

The oriented angular momentum obeys

\[
\boxed{L'=\det(M_\theta)L=-L,\qquad M_\theta^2=I.}
\]

This uses the elementary identity det[Mu,Mv]=det(M)det[u,v]. A second
application restores the initial state. The isotropic energy proportional to
|p|²+ω²|q|² is unchanged because Mθ is orthogonal.

This operation is canonical: diag(Mθ,Mθ) preserves the symplectic form
Σdqᵢ∧dpᵢ. Ordinary time reversal, (q,p)↦(q,−p), reverses that form.
Thus the two operations can both reverse circulation while acting differently
on the full state. There is no need to interpret an internal reflection as a
second physical time coordinate.

It is also different from the central half-turn −I: det(−I)=+1 in two
dimensions, so rotating both q and p by a half-turn preserves L.

If the mirror angle changes with time, however,

\[
q'=M_{\theta(t)}q,\qquad
\dot q'=M_\theta\dot q+\dot M_\theta q.
\]

For J₂=[[0,−1],[1,0]], Ṁθ=2θ̇J₂Mθ. Hence the circulation built from velocity is

\[
\boxed{q'\mathbin\times\dot q'=-q\mathbin\times\dot q
                                  +2\dot\theta|q|^2.}
\]

The pure reversal holds for a fixed mirror. A moving involution remains an
involution at every instant, but its frame motion contributes to circulation.
This is a precise kinematic model; it does not yet define an involution of
the parent Kerr metric or its interior.

## 2. Two existing involutions do different jobs

The source golden block and its two channel involutions are

\[
B_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},\quad
Z_g=\frac{2B_g+I}{\sqrt5},\quad X_g=J_2Z_g.
\]

They obey Zg²=Xg²=I and XgZgXg=−Zg. In the golden eigenbasis:

- Zg assigns parity +1 and −1 to the two eigenlines and commutes with Bg.
- Xg exchanges those eigenlines and conjugates Bg to −I−Bg.

For the positive operator Hg=3I−Bg,
XgHgXg=7I−Hg. Therefore Xg is an exchange involution but is not a symmetry of
the fixed Hg. Merely saying “it involutes” does not specify which operation
acts on which physical quantity.

An orientation pair can carry an exact exchange symmetry. Define

\[
H_{\rm pair}=\begin{pmatrix}H_g&0\\0&X_gH_gX_g\end{pmatrix},\qquad
\mathcal I=\begin{pmatrix}0&X_g\\X_g&0\end{pmatrix}.
\]

Then I²=I₄ and [I,Hpair]=0. Both blocks have positive eigenvalues
(7±√5)/2. This is a consistent doubled finite Hamiltonian with an involutive
exchange of orientation labels. It is a supplied construction, not a derivation
of two physical bulk components or a cure for a Lorentzian kinetic instability.

## 3. An involution can remove the classical interaction leakage—conditionally

The preceding [interaction test](BULK_SPIN_TIME_REVERSAL_2026-09-12.md) found
that the finite action Sᴮ(s)=||Hs−λΓ(s,s)||²_G/2 has a term

\[
\frac{25\sqrt5-53}{2}\lambda^2\epsilon^3\xi
\]

on s=εp+ξm, with p and m the positive and negative golden eigenvectors.
The Atkin–Lehner involution W acts as −1 on both vectors. This quartic term
is even under (ε,ξ)↦(−ε,−ξ), so that existing involution does not forbid it.

In contrast, the full Brandt spectral parity K=sign(B), interpreted in the
positive G inner product, has Kp=p and Km=−m. It satisfies K²=I and
KᵀGK=G, fixes the constant vector, and commutes with H. If the interacting
action is required to obey S(Ks)=S(s), odd powers of the negative amplitude
are forbidden.

Here is an explicit **modified candidate action** implementing that requirement:

\[
\boxed{S_{\rm even}(s)=\tfrac12[S_B(s)+S_B(Ks)].}
\]

This is an additional symmetry completion. It is not an identity already
satisfied by receipt 194's interacting action.

It has three exact properties:

1. S_even≥0, and its zero set remains precisely the constant vectors, by the
   previously proved zero-set theorem for Sᴮ.
2. Its quadratic Hessian at a constant remains GH², since K commutes with H
   and is G-orthogonal.
3. Its G-gradient obeys ∇G S_even(Ks)=K∇G S_even(s). Therefore the fixed
   subspace Ks=s is invariant under its classical G-gradient flow. With a
   compatible kinetic term and initial velocity in that subspace, the same
   conclusion holds for the corresponding classical second-order equations.

For property 3, differentiate S_even(Ks)=S_even(s), then use KᵀGK=G to
convert the covector derivative into the gradient. At Ks=s, the gradient
must itself have parity +1. This proves that it cannot point into the
negative subspace.

The exact golden-mode check gives ∂ξS_even(εp+ξm)|ξ=0=0, removing the
previous leakage. The operation of averaging the action is itself idempotent.

## 4. What this does not establish

An even interaction proportional to **64λ²ε²ξ²** remains in the tested
golden restriction. Classical invariance of the zero-negative-amplitude
subspace is therefore not complete decoupling of the two sectors.

In a field quantization, a Z₂ parity permits production of negative-parity
quanta in pairs. This even mixed vertex is allowed by the symmetry; whether
any process actually occurs depends on the quantum theory and its kinematics.
Thus the constructed classical protection does not prove a ghost-free quantum
theory or resolve the independent continuum kinetic-sign calculation.

To make the user's bulk involution supply this protection, one must derive
its induced action on the full 15-component field and show that it enforces
the required symmetry or a stronger constraint. Its action on a two-dimensional
internal circle alone does not establish that correspondence.

The useful advance is specific: an internal involution can flip circulation
without reversing physical time, and an appropriate involutive symmetry can
repair the identified classical mixing in a modified finite action. The
parent-field map, the origin of that modification, and its physical evolution
remain to be derived.
