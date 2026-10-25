# Golden-pair Ward square: deriving the Bell ground ray from local mismatch penalties

**Date:** 2026-09-08

**Author of the framework:** Tom Blackburn

**Exact receipt:** `11_qm_brandt_arithmetic/sage/187_golden_pair_ward_square.sage`

**Machine output:** `11_qm_brandt_arithmetic/sage/_out/187_golden_pair_ward_square.json`

**Dependency:** receipt 186, `186_brandt_golden_sector_bell_derivation.json`

## 1. Question

Receipt 186 proved that the actual level-167 Brandt operator contains a canonical
two-dimensional golden sector,

$$
G=\ker(B_2(167)^2+B_2(167)-I),
$$

and that this sector generates an anticommuting pair of symmetric involutions
$Z_g,X_g$. It also exhibited the metric coevaluation state

$$
|\Omega\rangle
=\frac{|f_0f_0\rangle+|f_1f_1\rangle}{\sqrt2}
$$

and the pair-Casimir identity

$$
|\Omega\rangle\langle\Omega|
=\frac{I+Z_g\otimes Z_g+X_g\otimes X_g+J\otimes J}{4}.
$$

That result left a sharp question. Was the corresponding pair Hamiltonian merely
chosen because it has the desired ground state, or could it be obtained by squaring a
natural local gluing condition?

Receipt 187 tests the latter possibility. It asks whether two golden cells can be
glued by requiring the action of the same local observable on the first factor and the
transposed action on the second factor to agree. It then squares the residuals, exactly
as a positive perfect-square action should.

The result is affirmative at the finite algebraic level. The two Brandt-derived
generators give a positive bond Hamiltonian whose unique zero-energy ray is
$|\Omega\rangle$. The earlier pair-Casimir projector is exactly the joint zero-mode
projector of those squared Ward residuals.

The result is not an unconditional derivation of a physical interaction. It proves a
conditional statement:

> If two physical golden cells compose by the displayed tensor product and their bond
> action penalizes mismatch of both Brandt-derived golden generators with positive
> coefficients, then the unique normalized ground ray is the Bell/co-evaluation ray.

No equal-coupling choice, fitted eigenvalue, or imported Bell vector is needed.

## 2. Exact input boundary

To keep the new calculation small, receipt 187 does not reconstruct the full
$15\times15$ Brandt matrix or its $225\times225$ tensor square. It reads only the exact
machine output of receipt 186 and verifies:

1. the dependency is receipt 186;
2. receipt 186 completed with 166/166 assertions;
3. the golden kernel has dimension two;
4. the restricted matrix is exactly

$$
A=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix};
$$

5. $A^2+A-I=0$.

Thus the provenance is explicit:

$$
B_2(167)\xrightarrow{\text{receipt 186}}A
\xrightarrow{\text{receipt 187}}H_{\rm sync}.
$$

Receipt 187 does not silently replace the Brandt operator by a convenient unrelated
$2\times2$ matrix. The imported matrix is checked against the exact restriction already
extracted from the actual operator.

## 3. The two golden generators

Work over $K=\mathbb Q(\sqrt5)$. Define

$$
Z_g=\frac{2A+I}{\sqrt5}
=\frac1{\sqrt5}
\begin{pmatrix}1&-2\\-2&-1\end{pmatrix},
$$

choose an orientation

$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
$$

and put

$$
X_g=JZ_g
=\frac1{\sqrt5}
\begin{pmatrix}2&1\\1&-2\end{pmatrix}.
$$

Receipt 187 rechecks

$$
Z_g^T=Z_g,\qquad X_g^T=X_g,
$$

$$
Z_g^2=X_g^2=I,
$$

and

$$
Z_gX_g+X_gZ_g=0.
$$

These are not free Pauli variables. $Z_g$ is the normalized centered restriction of
$B_2(167)$ to its golden primary sector. $X_g$ is the oriented Galois-swap generator
constructed from that restriction and the metric orientation.

The orientation remains one physical bit. The perfect-square result below is invariant
under reversing its convention, but the framework still has to connect that convention
to the proposed bulk chirality.

## 4. The diagonal gluing identity

Let $V$ be the normalized two-dimensional golden factor. For any operator
$O\in\operatorname{End}(V)$ define the two-cell mismatch operator

$$
\Delta_O=O\otimes I-I\otimes O^T.
$$

Let

$$
|\omega\rangle=|f_0f_0\rangle+|f_1f_1\rangle
=\operatorname{vec}(I).
$$

The elementary vectorization identity gives

$$
(O\otimes I)\operatorname{vec}(I)
=(I\otimes O^T)\operatorname{vec}(I),
$$

so

$$
\boxed{\Delta_O|\omega\rangle=0.}
$$

Receipt 187 does not verify this only for $Z_g$ and $X_g$. It introduces an arbitrary
polynomial matrix

$$
O=\begin{pmatrix}a&b\\c&d\end{pmatrix}
$$

and checks the identity coefficient by coefficient over
$\mathbb Q[a,b,c,d]$. The normalized version is

$$
|\Omega\rangle=\frac{|\omega\rangle}{\sqrt2}.
$$

This is the finite diagonal Ward or gluing identity: the coevaluation state intertwines
the action on the first cell with the transpose action on the second.

It is important not to overname the result. This identity is not yet the continuum
gravitational Ward identity following from diffeomorphism invariance. It is an exact
finite intertwining identity on the golden two-cell sector. Its relevance is that it
provides a concrete algebraic residual that can be squared.

## 5. The positive perfect-square bond action

For the two Brandt-derived generators define

$$
\Delta_Z=Z_g\otimes I-I\otimes Z_g^T,
$$

$$
\Delta_X=X_g\otimes I-I\otimes X_g^T.
$$

Because $Z_g$ and $X_g$ are symmetric involutions,

$$
\frac12\Delta_Z^T\Delta_Z
=I-Z_g\otimes Z_g,
$$

and

$$
\frac12\Delta_X^T\Delta_X
=I-X_g\otimes X_g.
$$

Write

$$
K_Z=\frac12\Delta_Z^T\Delta_Z,
\qquad
K_X=\frac12\Delta_X^T\Delta_X.
$$

The isotropic synchronization Hamiltonian is

$$
\boxed{
H_{\rm sync}=K_Z+K_X
=2I-Z_g\otimes Z_g-X_g\otimes X_g.}
$$

The associated quadratic bond action may be written

$$
S_{\rm bond}[\psi]
=\frac14\left(
\|\Delta_Z\psi\|^2+\|\Delta_X\psi\|^2
\right)
=\frac12\langle\psi,H_{\rm sync}\psi\rangle.
$$

This expression is manifestly nonnegative in the positive Brandt metric. No negative
coupling or energy shift is needed to select the state.

## 6. Field equation

Varying the real quadratic action gives

$$
\boxed{H_{\rm sync}\psi=0}
$$

for an unconstrained zero-action configuration. If the state is constrained by
$\langle\psi,\psi\rangle=1$, introduce a multiplier $\lambda$ and obtain

$$
\boxed{H_{\rm sync}\psi=\lambda\psi.}
$$

Thus the normalized stationary states are the eigenvectors of the Ward-square
Hamiltonian, and its minimum-energy solution is its zero mode.

Receipt 187 computes the characteristic polynomial exactly:

$$
\chi_{H_{\rm sync}}(u)=u(u-2)^2(u-4).
$$

Therefore

$$
\operatorname{spec}(H_{\rm sync})=\{0,2,2,4\}.
$$

The kernel has dimension one and contains $|\omega\rangle$, hence

$$
\boxed{
\ker H_{\rm sync}=\mathbb K|\omega\rangle.}
$$

After normalization, the unique ground ray is $|\Omega\rangle$. Over a complex state
space the remaining freedom is only its physically irrelevant overall phase.

## 7. Why both golden generators matter

Each separate mismatch square has a two-dimensional kernel:

$$
\dim\ker K_Z=2,
\qquad
\dim\ker K_X=2.
$$

Thus matching the Brandt energy axis $Z_g$ alone does not select a unique state. The
second, oriented Galois-swap axis is essential:

$$
\dim\ker(K_Z+K_X)=1.
$$

This is a precise role for the chiral/oriented complement. The energy-like golden
involution supplies one constraint; its oriented Galois partner removes the remaining
twofold ambiguity.

This does not prove the thesis identification of $J$ with bulk chiral spin. It proves
what that identification would do in the two-cell quantum sector: it supplies exactly
the second independent Ward constraint needed to isolate one entangled ray.

## 8. Unequal positive couplings: no fine tuning

The physical bond need not weight the two residuals equally. Let

$$
H_{\alpha,\beta}=\alpha K_Z+\beta K_X.
$$

Receipt 187 computes its characteristic polynomial symbolically over
$\mathbb Q(\sqrt5)[\alpha,\beta]$:

$$
\boxed{
\chi_{H_{\alpha,\beta}}(u)
=u(u-2\alpha)(u-2\beta)
\bigl(u-2(\alpha+\beta)\bigr).}
$$

Hence, for every

$$
\alpha>0,\qquad\beta>0,
$$

the spectrum is

$$
\{0,2\alpha,2\beta,2(\alpha+\beta)\},
$$

and the zero eigenspace remains exactly one-dimensional:

$$
\ker H_{\alpha,\beta}=\mathbb K|\omega\rangle.
$$

This is the robustness result. The Bell/co-evaluation ground ray does not require
$\alpha=\beta$, a chosen spectral gap, or the exact coefficient used in receipt 186's
flattened pair Hamiltonian. Only positivity and the presence of both independent
mismatch channels are required.

If either coefficient vanishes, the kernel returns to dimension two. That boundary is
also exact: both channels must actually be present.

## 9. The Casimir projector follows from the Ward squares

Because the two involutions anticommute, their doubled operators commute:

$$
[Z_g\otimes Z_g,X_g\otimes X_g]=0.
$$

The zero-mismatch projectors are

$$
P_Z=\frac{I+Z_g\otimes Z_g}{2},
\qquad
P_X=\frac{I+X_g\otimes X_g}{2}.
$$

Their product projects onto the simultaneous Ward kernel:

$$
P_0=P_ZP_X.
$$

Using $Z_gX_g=-J$ gives

$$
(Z_g\otimes Z_g)(X_g\otimes X_g)=J\otimes J.
$$

Therefore

$$
\begin{aligned}
P_0
&=\frac14(I+Z_g\otimes Z_g)(I+X_g\otimes X_g)\\
&=\frac14\left(
I+Z_g\otimes Z_g+X_g\otimes X_g+J\otimes J
\right).
\end{aligned}
$$

Since the joint kernel is the coevaluation ray,

$$
\boxed{P_0=|\Omega\rangle\langle\Omega|.}
$$

This recovers receipt 186's pair-Casimir projector, but now as a consequence of the two
squared matching constraints. If

$$
C_{\rm pair}
=Z_g\otimes Z_g+X_g\otimes X_g+J\otimes J,
$$

then

$$
\boxed{C_{\rm pair}=4P_0-I.}
$$

Thus the previous pair Casimir is the spectral flattening of the joint Ward projector.
The state is not selected by guessing the sign of three tensor terms; it is selected as
the unique simultaneous zero of two positive local residuals.

## 10. Axis-rotation covariance

For formal coefficients $q,r$, rotate the two generator axes by

$$
Z'=qZ_g+rX_g,
\qquad
X'=-rZ_g+qX_g.
$$

Receipt 187 proves the polynomial identity

$$
\Delta_{Z'}^T\Delta_{Z'}+\Delta_{X'}^T\Delta_{X'}
=(q^2+r^2)
\left(
\Delta_Z^T\Delta_Z+\Delta_X^T\Delta_X
\right).
$$

For $q^2+r^2=1$, the equal-weight square is unchanged. Therefore the isotropic bond
action depends on the two-dimensional golden operator plane, not on an arbitrary
orthonormal coordinate choice inside that plane.

This covariance does not remove the physical orientation question. It shows that once
the oriented golden plane exists, the isotropic sum of its mismatch squares is
basis-independent.

## 11. What is now derived

The following statements are exact finite algebra:

1. The local generators are inherited from the actual golden sector of $B_2(167)$ via
   receipt 186.
2. The coevaluation vector satisfies the diagonal Ward identity for every local
   $2\times2$ operator.
3. Squaring the $Z_g$ and $X_g$ residuals gives a positive Hamiltonian.
4. Its spectrum is exactly $\{0,2,2,4\}$.
5. Its kernel is exactly the coevaluation ray.
6. Arbitrary positive weights $\alpha,\beta$ preserve that unique ray.
7. Each channel alone leaves a two-dimensional degeneracy.
8. The joint zero-mode projector equals the pair-Casimir projector of receipt 186.
9. The equal-weight square is invariant under rotations of the golden operator axes.
10. Receipt 187 passes **29/29 exact assertions**.

## 12. What remains assumed

The following statements are not derived by receipt 187:

1. **Physical composition.** Two separated physical golden cells compose by
   $G_{\mathbb C}\otimes G_{\mathbb C}$.
2. **Physical bond law.** Receipt 188 shows that the three transverse magic-angle spin/color
   projections form the required tight frame; receipt 189 derives the equal $S_3/E_8$
   stiffness and polar-normalized operator map; and receipt 190 identifies the pair variable
   as the intercell transporter of that color/chiral datum. Receipt 191 derives the 50/50
   $A_2$ color walk. What remains is to derive the transporter and its coupling from the
   seven prism-cell boundary transitions.
3. **Spacetime map.** The two tensor factors become causally separated laboratory
   subsystems in the continuum limit.
4. **Bulk chirality map.** The orientation $J$ is fixed by the proposed bulk chiral spin.
5. **Frequency measure.** Receipt 185's noncontextual projector-measure hypotheses govern
   observed frequencies.
6. **Terminal dynamics.** Receipt 184's global contextual terminal map follows from the
   complex-time two-boundary action.

The new result reduces the interaction assumption. Receipt 186 had to say, “assume the
physical Hamiltonian realizes this particular pair Casimir with this sign.” Receipt 187
only needs the broader and more local statement, “assume the bond positively penalizes
mismatch of both golden generators.” Every positive choice has the same unique ground
ray. Receipt 188 subsequently derives their isotropic sum from the magic-angle tight
frame, conditional on the microscopic bond map.

## 13. Relation to the thesis's perfect-square programme

The bond action has exactly the form emphasized elsewhere in the thesis:

$$
S_{\rm bond}=\frac14\sum_{O\in\{Z_g,X_g\}}\|\Delta_O\psi\|^2.
$$

Its field equation is generated by the adjoint-square operator

$$
H_{\rm sync}=\frac12\sum_O\Delta_O^T\Delta_O.
$$

This is a finite quantum-sector instance of a perfect-square construction. It does not
by itself identify $\Delta_O$ with a spacetime covariant derivative, nor does it derive
the nonlinear gravitational Ward identity. What it supplies is a concrete finite target
for such a lift:

$$
\text{continuum covariant gluing}
\quad\longrightarrow\quad
\Delta_O=O\otimes I-I\otimes O^T
$$

on the golden two-cell sector.

A future continuum derivation must reproduce this residual rather than merely reproduce
the eigenvalue $2\sqrt2$.

## 14. Verdict

The exact finite chain is now

$$
\boxed{
\begin{aligned}
B_2(167)
&\longrightarrow G=\ker(B^2+B-I)\\
&\longrightarrow \{Z_g,X_g\}\\
&\longrightarrow
S_{\rm bond}=\frac14
\left(\|\Delta_Z\psi\|^2+\|\Delta_X\psi\|^2\right)\\
&\longrightarrow
\ker H_{\rm sync}=\mathbb K|\Omega\rangle\\
&\longrightarrow
P_\Omega=\frac{I+C_{\rm pair}}4.
\end{aligned}}
$$

Receipt 186 then uses this same $|\Omega\rangle$ and the Brandt-derived axes to obtain
$S_{\rm CHSH}=2\sqrt2$ and the exact Born table.

So the pair interaction is no longer merely an isolated Hamiltonian chosen to have a
Bell ground state. It is the spectral form of a positive perfect-square synchronization
law on the two golden generators. Receipts 188--191 derive its magic-angle/$A_2$ channel
frame, equal $S_3/E_8$ stiffness, normalized operator map and link-transporter form. The
honest remaining question is whether the seven prism-cell boundary transitions derive that
transporter and its coupling to the existing scalar/Maxwell/gravity action.
