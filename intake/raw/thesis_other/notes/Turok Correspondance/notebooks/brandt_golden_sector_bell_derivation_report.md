# The Brandt golden sector generates an arithmetic qubit and Bell experiment

**Framework author:** Tom Blackburn  
**Exact receipt:** `11_qm_brandt_arithmetic/sage/186_brandt_golden_sector_bell_derivation.sage`  
**Machine output:** `11_qm_brandt_arithmetic/sage/_out/186_brandt_golden_sector_bell_derivation.json`  
**Prerequisite Born audit:** `notes/Turok Correspondance/notebooks/born_probability_derivation_audit.md`  
**Date:** 2026-09-08

## 1. Question

Receipts 184 and 185 established two things:

1. a four-dimensional Bell model can be written as deterministic global shared paths;
2. the Born square is forced under explicit half-density or Gleason projector-measure
   hypotheses.

But those receipts imported the two-dimensional local factors and their Pauli measurement
axes. The remaining question was whether the actual Brandt operator supplies those objects,
or whether they had merely been placed beside it.

Receipt 186 answers a substantial part of that question affirmatively. The exact
two-dimensional golden invariant sector of $B_2(167)$ generates:

- a normalized two-state space;
- two symmetric anticommuting involutions, hence an arithmetic Pauli pair;
- the Galois exchange of the two golden eigenlines;
- the full local $2\times2$ matrix algebra;
- a canonical metric coevaluation state in the two-copy sector;
- a rank-one Casimir projector selecting that state;
- a two-copy Hamiltonian for which it is the unique ground state;
- the optimal CHSH axes and $S_{\rm CHSH}=2\sqrt2$;
- all sixteen closed-path Born weights and exact no-signalling marginals.

The calculation is exact in the compositum $\mathbb Q(\sqrt2,\sqrt5)$ and embeds back into
the actual $15^2=225$ dimensional two-copy Brandt module.

The remaining assumptions have become narrower. Physical composition must use the
complexified tensor product of two golden sectors; the arithmetic pair interaction must be
physically realized; an orientation sign must be selected; and the projector-measure
hypotheses of receipt 185 must govern observed frequencies.

## 2. Extracting the golden sector from (B_2(167))

Let

$$B=B_2(167)\in M_{15}(\mathbb Q).$$

No eigenvalue approximation is used. Define the rational invariant subspace

$$
G=\ker(B^2+B-I).
$$

Exact row reduction gives

$$\dim_{\mathbb Q}G=2.$$

In the fixed Brandt vertex ordering, the reduced-row-echelon basis is

$$
r_0=e_4-e_6,
\qquad
r_1=e_7-e_8,
$$

with zero-based vertex indices. Thus the golden sector is supported on two antisymmetric
channel pairs. The second is exactly the previously identified $(7,8)$ seam; the first is
the independent $(4,6)$ antisymmetric pair.

Put these columns into the embedding matrix

$$R=(r_0\;r_1)\in M_{15\times2}(\mathbb Q).$$

The kernel equation is

$$
(B^2+B-I)R=0.
$$

Because the subspace is invariant, there is a unique $2\times2$ restriction $A$ satisfying

$$BR=RA.$$

Exact multiplication gives

$$
\boxed{
A=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix}.}
$$

It obeys

$$A^2+A-I=0,$$

and therefore

$$\chi_A(x)=x^2+x-1.$$

Its eigenvalues are

$$
\lambda_+=\frac{-1+\sqrt5}{2}=\frac1\varphi,
\qquad
\lambda_- =\frac{-1-\sqrt5}{2}=-\varphi.
$$

These are the actual golden eigenvalues of $B_2(167)$, now represented without numerical
diagonalization.

## 3. The restricted Brandt metric

Let $D$ be the diagonal matrix of Brandt monodromy weights. The full operator satisfies the
exact weighted-adjoint identity

$$BD=DB^T.$$

Equivalently, $B$ is self-adjoint for the $D^{-1}$ metric. On the golden embedding,

$$
R^TD^{-1}R=2I_2.
$$

Thus $r_0,r_1$ are orthogonal and have equal squared norm two. Define normalized basis
vectors

$$
f_0=\frac{r_0}{\sqrt2},
\qquad
f_1=\frac{r_1}{\sqrt2}.
$$

Then

$$\langle f_i,f_j\rangle_{D^{-1}}=\delta_{ij}.$$

The equality of the two norms is important: no fitted rescaling is required to make the
golden sector a balanced two-state system.

## 4. The first arithmetic Pauli axis

The minimal polynomial centers and normalizes $A$ canonically. Define

$$
Z_g=\frac{2A+I}{\sqrt5}.
$$

Since $A^2+A=I$,

$$
(2A+I)^2
=4A^2+4A+I
=4I+I
=5I.
$$

Therefore

$$
\boxed{Z_g^2=I.}
$$

Explicitly,

$$
Z_g=\frac1{\sqrt5}
\begin{pmatrix}
1&-2\\
-2&-1
\end{pmatrix}.
$$

It is symmetric and traceless. Its two eigenvalues are $+1$ and $-1$, and its eigenspaces
are the two golden conjugate eigenlines of $A$. This is a dichotomic observable derived
directly from the centered Brandt restriction.

## 5. Orientation produces the second Pauli axis

The ordered orthonormal basis of the two-dimensional real sector supplies the orientation
operator

$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

It satisfies

$$J^TJ=I,qquad J^2=-I.$$

Changing the orientation replaces $J$ by $-J$. This sign is not determined by the
unoriented metric; it is a registered remaining choice. Define

$$
X_g=JZ_g.
$$

Explicitly,

$$
X_g=\frac1{\sqrt5}
\begin{pmatrix}
2&1\\
1&-2
\end{pmatrix}.
$$

Exact multiplication gives

$$
X_g^T=X_g,qquad X_g^2=I,qquad
Z_gX_g+X_gZ_g=0.
$$

So $Z_g$ and $X_g$ are a symmetric anticommuting Pauli pair. Their oriented products are

$$X_gZ_g=J,qquad Z_gX_g=-J.$$

Moreover,

$$
\frac12\operatorname{tr}(Z_g^TZ_g)=1,
\qquad
\frac12\operatorname{tr}(X_g^TX_g)=1,
\qquad
\frac12\operatorname{tr}(Z_g^TX_g)=0.
$$

They are orthonormal axes in the Hilbert--Schmidt metric.

## 6. (X_g) is the golden Galois swap

The two roots of $x^2+x-1$ obey

$$\lambda_-=-1-\lambda_+.$$

Receipt 186 proves the operator identity

$$
\boxed{X_gAX_g=-I-A.}
$$

Thus conjugation by $X_g$ exchanges the two eigenspaces of $A$ exactly as the Galois
automorphism $\sqrt5\mapsto-\sqrt5$ exchanges $1/\varphi$ and $-\varphi$.

The second Pauli direction is therefore not an unrelated matrix chosen to make CHSH work.
It is the involution implementing the golden field conjugation in the oriented two-state
representation.

## 7. The full local event algebra

The four matrices

$$I,qquad Z_g,qquad X_g,qquad J$$

are linearly independent. Receipt 186 verifies their rank is four in the four-dimensional
vector space $M_2$. Hence they span the complete real $2\times2$ operator algebra, and after
complexification they span $M_2(\mathbb C)$.

This is the local qubit algebra:

$$
\boxed{
G_{\mathbb C}=G\otimes_{\mathbb Q}\mathbb C,qquad
\operatorname{End}(G_{\mathbb C})\cong M_2(\mathbb C).}
$$

The complexification is still a physical assumption about the state space, but the
two-dimensional factor and its generating observables are now extracted from the actual
Brandt operator.

## 8. Two copies and the 225-state embedding

For two parties, take the mathematical composite

$$G_{\mathbb C}\otimes G_{\mathbb C}.$$

It has complex dimension four. In the full two-copy Brandt module the embedding is

$$
R\otimes R:G\otimes G\hookrightarrow\mathbb Q^{15}\otimes\mathbb Q^{15}
\cong\mathbb Q^{225}.
$$

Receipt 186 verifies

$$
(B\otimes I_{15})(R\otimes R)
=(R\otimes R)(A\otimes I_2),
$$

and

$$
(I_{15}\otimes B)(R\otimes R)
=(R\otimes R)(I_2\otimes A).
$$

Thus the four-dimensional tensor sector is an exact invariant two-copy sector of the actual
Brandt dynamics, not merely an abstract vector space with the same dimension.

What the single operator does not decide is whether the physical composition law for two
separated cells is this tensor product. That compositional rule remains an explicit
assumption.

## 9. The metric coevaluation state

The Brandt metric identifies $G$ with its dual. The associated coevaluation element is

$$
|\Omega\rangle
=\frac{|f_0\rangle\otimes|f_0\rangle
+|f_1\rangle\otimes|f_1\rangle}{\sqrt2}.
$$

In local coordinates,

$$
|\Omega\rangle=\frac1{\sqrt2}(1,0,0,1)^T.
$$

It is normalized, and tracing out either factor gives

$$
\rho_A=\rho_B=\frac12I_2.
$$

It is therefore maximally entangled.

This vector is not tied to the displayed orthonormal basis. For any real orthogonal change
of basis $O$,

$$
(O\otimes O)|\Omega\rangle=|\Omega\rangle.
$$

The receipt checks this exactly for the arithmetic orthogonal transformations $Z_g$, $X_g$
and $J$. More generally it verifies the coevaluation trace identity

$$
\langle\Omega|C\otimes D|\Omega\rangle
=\frac12\operatorname{tr}(C^TD)
$$

for all twenty-five ordered pairs drawn from $\{I,Z_g,X_g,J,A\}$.

The state embeds into the full $225$-state module through the normalized map
$F=R/\sqrt2$. Its ambient form

$$
(F\otimes F)|\Omega\rangle
$$

has eight nonzero Brandt-pair coordinates and norm one in the product $D^{-1}\otimes D^{-1}$
metric, all checked exactly.

## 10. The arithmetic pair Casimir selects the state

The coevaluation vector need not be inserted as an arbitrary Bell state. The arithmetic
operator basis defines the symmetric two-copy coupling

$$
C_{\rm pair}
=Z_g\otimes Z_g
+X_g\otimes X_g
+J\otimes J.
$$

The exact identity is

$$
\boxed{
P_\Omega=|\Omega\rangle\langle\Omega|
=\frac{I_4+C_{\rm pair}}4.}
$$

Receipt 186 verifies that the right-hand side is idempotent, has rank one and trace one,
and equals the projector computed directly from $|\Omega\rangle$.

Define the pair Hamiltonian

$$
H_{\rm pair}=-C_{\rm pair}.
$$

Its characteristic polynomial is

$$
\chi_{H_{\rm pair}}(u)=(u+3)(u-1)^3.
$$

Therefore $|\Omega\rangle$ is the unique ground state:

$$
H_{\rm pair}|\Omega\rangle=-3|\Omega\rangle,
$$

while the three-dimensional orthogonal complement has energy $+1$.

This materially narrows the preparation gap. The state is the uniquely selected ground
state of an interaction built from the complete arithmetic basis. Receipt 186 alone leaves
open why the physical two-cell Hamiltonian contains this pair-Casimir coupling with the
stated sign and normalization. Subsequent receipt 187 improves that boundary: the same
projector is the joint kernel of two positive Brandt-generator mismatch squares, and every
positive weighting of the two squares selects the same ray. What remains open there is the
physical origin of both mismatch channels, not a special Casimir normalization. Receipt
188 then derives their isotropic sum from the three transverse magic-angle spin/color
projections, conditional on the microscopic bond map.

## 11. CHSH axes from the arithmetic observables

Take Alice's axes to be the two Brandt-derived involutions

$$A_0=Z_g,qquad A_1=X_g.$$

Because they anticommute and have equal Hilbert--Schmidt norm, the normalized bisectors are

$$
B_0=\frac{Z_g+X_g}{\sqrt2},
\qquad
B_1=\frac{Z_g-X_g}{\sqrt2}.
$$

No standard Pauli matrices are imported. Exact anticommutation gives

$$B_0^2=B_1^2=I.$$

Using the coevaluation trace identity,

$$
E_{xy}=\langle\Omega|A_x\otimes B_y|\Omega\rangle
=\frac12\operatorname{tr}(A_x^TB_y).
$$

Since $Z_g$ and $X_g$ are orthonormal,

$$
E_{00}=E_{01}=E_{10}=\frac1{\sqrt2},
\qquad
E_{11}=-\frac1{\sqrt2}.
$$

Therefore

$$
\boxed{S_{\rm CHSH}=2\sqrt2.}
$$

The full Bell operator is

$$
\mathcal B
=A_0\otimes B_0+A_0\otimes B_1
+A_1\otimes B_0-A_1\otimes B_1.
$$

Receipt 186 verifies the eigenvector identity

$$
\mathcal B|\Omega\rangle=2\sqrt2|\Omega\rangle
$$

and

$$\mathcal B^2|\Omega\rangle=8|\Omega\rangle.$$

Thus the Tsirelson-saturating state and axes are generated from the golden Brandt sector,
subject to the two-copy composition and orientation assumptions.

## 12. Born probabilities and no-signalling

For $a,b\in\{-1,+1\}$ define the arithmetic terminal projectors

$$
P_{ab|xy}
=\frac{I+aA_x}{2}\otimes\frac{I+bB_y}{2}.
$$

Each is rank one. Under the projector measure derived conditionally in receipt 185,

$$
p(a,b|x,y)
=\langle\Omega|P_{ab|xy}|\Omega\rangle
=\|P_{ab|xy}\Omega\|^2.
$$

Receipt 186 obtains

$$
p(a,b|x,y)=\frac{1+abE_{xy}}4
$$

for all sixteen events. It verifies positivity and normalization without floating-point
arithmetic. Summing over the remote outcome gives

$$
\sum_b p(a,b|x,y)=\frac12,
\qquad
\sum_a p(a,b|x,y)=\frac12.
$$

The construction is exactly no-signalling at the observable level.

Receipt 184's Bell theorem still applies: a deterministic completion of these probabilities
cannot factor into local response functions. The Brandt-derived Bell experiment therefore
supports the same global/contextual boundary map, now with its state and measurement algebra
coming from the golden sector.

## 13. What has changed relative to receipts 184 and 185

### Previously imported, now derived from (B_2(167))

- The local two-dimensional vector space is now $G=\ker(B^2+B-I)$.
- The local metric is the restricted Brandt monodromy metric.
- One measurement axis is the normalized centered restriction of $B$.
- The other is the oriented Galois-swap involution.
- The full local $M_2$ operator algebra is generated by these arithmetic matrices.
- The Bell state is the metric coevaluation element.
- Its projector is the arithmetic pair Casimir.
- It is the unique ground state of the corresponding pair Hamiltonian.
- The optimal Bob axes are the normalized bisectors of the arithmetic axes.
- The four-dimensional sector embeds exactly in the $225$-state two-copy Brandt module.

### Still assumed or open

- **Composition:** two physical cells compose as the complexified tensor product
  $G_{\mathbb C}\otimes G_{\mathbb C}$.
- **Interaction:** receipt 187 shows that no particular Casimir normalization is needed:
  every positive sum of the $Z_g$ and $X_g$ diagonal Ward-mismatch squares has the same
  unique ground ray. Receipt 188 shows the magic-angle $S_3$ frame generates their
  isotropic sum. The physical action must still be shown to realize the equal color/spin
  bond coupling and normalized operator map.
- **Orientation:** the physical chirality fixes one of the two signs of $J$. Reversing it
  changes conventions but not the attainable CHSH magnitude.
- **Probability event axioms:** the observable event measure satisfies the Gleason
  noncontextuality and orthogonal-additivity hypotheses of receipt 185.
- **Spacetime localization:** the two tensor factors correspond to separated experimental
  parties with the required relativistic causal arrangement.
- **Deterministic dynamics:** the global terminal map of receipt 184 follows from the
  two-boundary lattice action rather than being constructed afterward from the probability
  table.

## 14. Tier ledger

### Exact computation/theorem on the actual finite operator

- $\dim\ker(B^2+B-I)=2$.
- The RREF support is $(e_4-e_6,e_7-e_8)$.
- $BR=RA$ with $A=\left(\begin{smallmatrix}0&-1\\-1&-1\end{smallmatrix}\right)$.
- $A^2+A-I=0$.
- The restricted metric is $2I$.
- $Z_g^2=X_g^2=I$ and $\{Z_g,X_g\}=0$.
- $X_gAX_g=-I-A$ implements the golden Galois exchange.
- $I,Z_g,X_g,J$ span $M_2$.
- The two-copy sector intertwines exactly with the $225$-state Brandt product.
- $|\Omega\rangle$ is maximally entangled and basis-independent under simultaneous
  orthogonal changes.
- $(I+C_{\rm pair})/4$ is exactly its rank-one projector.
- $H_{\rm pair}$ has spectrum $\{-3,1,1,1\}$.
- The Brandt-derived CHSH experiment gives $2\sqrt2$.
- All sixteen Born weights are closed projected paths with exact no-signalling marginals.
- Receipt 186 ends with **166/166 assertions passed**.

### Identification/assumption level

- Tensor-product composition is the physical multi-cell composition law.
- The FCC/complex-time action realizes the equal $S_3$ bond coupling and normalized
  transverse-to-golden operator map (narrowed by receipts 187--188).
- The ordered-sector orientation is the bulk chiral orientation.
- The Gleason measure is the observed long-run frequency measure.
- The two-copy factors are laboratory-separated parties.

## 15. Verdict

This is not merely another numerical match. The same exact subspace of the actual
$B_2(167)$ operator supplies the two-state factor, the golden Galois involution, the
anticommuting observable pair, the maximally entangled metric state, its selecting
Hamiltonian, and the Tsirelson-saturating Bell experiment.

The result can be summarized as

$$
\boxed{
B_2(167)
\longrightarrow
G=\ker(B^2+B-I)
\longrightarrow
\{Z_g,X_g\}
\longrightarrow
P_\Omega
\longrightarrow
S_{\rm CHSH}=2\sqrt2.
}
$$

Every arrow displayed above is exact finite algebra. The unfinished physical arrows are
now external to that chain: why nature composes two cells by this tensor product, why it
realizes the magic-angle color/spin frame as the microscopic golden bond operator, and why
observed frequencies satisfy the projector-measure hypotheses. Those are narrower and
testable targets; they should not be silently treated as completed.
