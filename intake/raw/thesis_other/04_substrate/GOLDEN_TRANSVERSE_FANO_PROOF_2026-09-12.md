# The golden fold, the transverse plane, and the Fano colour pairs

2026-09-12. Mathematical consequences of the explicitly chosen maps in Tom Blackburn's thesis. Theorems below concern real linear algebra and finite-field incidence. The physical identification of these spaces with a Kerr spacetime is separate.

## 1. Sources and the exact question

Chapter 4 §4.5.2b displays the golden matrix below. Receipt 35, read in full, uses its first three output coordinates and then a view along [111]. Chapter 4 §4.1.8 and receipts 197–198 construct the transverse projector and distinguish it from Fano incidence. Receipt 213 and the Fano shadow controls already verify the finite pairing combinatorics. This note proves how those specified constructions fit together; it does not claim to discover the existing pair count.

The corpus search covered SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis, and PrimeNumberTheoremAnd, with the mathematical terms orthogonalProjection, LinearMap, Submodule, ker_le_ker, range_comp, and liftOfSurjective. Relevant reductions are:

- SpherePacking/Dim8/E8/Basic.lean: the real lattice frame, in particular span_E8Matrix_eq_top.
- Mathlib/LinearAlgebra/Matrix/Rank.lean: rank of composites and full-range composition.
- ClassicalRH/Confluence/CrystalFanoFlow.lean: existing binary-vector Fano labels and a separately constructed flow confined to one quaternion line. That flow is not the real projection proved here.

These are corpus pointers, not claims that the present proofs are Lean-certified. The octonion incidence convention is described in [Baez, The Octonions, §2.1](https://math.ucr.edu/home/baez/octonions/node4.html).

## 2. The actual maps

Put $\varphi=(1+\sqrt5)/2$ and $\lambda=5+\sqrt5=4+2\varphi$. Use precisely the chapter's matrix

$$
R=\begin{pmatrix}
1&\varphi&0&-1&\varphi&0&0&0\\
\varphi&0&1&\varphi&0&-1&0&0\\
0&1&\varphi&0&-1&\varphi&0&0\\
0&0&0&0&0&0&\varphi^2&\varphi^{-1}
\end{pmatrix}.
$$

Let $S=[I_3\mid0]$ retain the first three output coordinates. Let

$$
D=\begin{pmatrix}1&-1&0\\1&1&-2\end{pmatrix},
\qquad n=(1,1,1)^{\mathsf T}.
$$

The two outputs of $D$ are transverse coordinates, not orthonormally normalized coordinates. In particular,

$$
Dn=0,\qquad
DD^{\mathsf T}=\operatorname{diag}(2,6),\qquad
D^{\mathsf T}\operatorname{diag}(1/2,1/6)D
=I_3-\frac{nn^{\mathsf T}}3=:P_\perp.
$$

The kernel of $D$ is exactly the common-axis line: the equations $x-y=0$ and $x+y-2z=0$ imply $x=y=z$.

**Theorem 1.** The specified sequential shadow equals a rank-two direct map:

$$
A=DSR:\mathbb R^8\longrightarrow\mathbb R^2,
$$

with explicit matrix

$$
\boxed{
A=\begin{pmatrix}
1-\varphi&\varphi&-1&-1-\varphi&\varphi&1&0&0\\
1+\varphi&\varphi-2&1-2\varphi&\varphi-1&\varphi+2&-1-2\varphi&0&0
\end{pmatrix}.}
$$

**Proof.** The first row is row 1 of $R$ minus row 2; the second is row 1 plus row 2 minus twice row 3. This proves the formula and, for every input $v$, the equality $Av=D(S(Rv))$.

Using $\varphi^2=\varphi+1$, the rows of $R$ are orthogonal with common squared norm $\lambda$. For example the first norm is $2+2\varphi^2=4+2\varphi$, its inner product with the second row is $\varphi-\varphi=0$, and the last norm is $\varphi^4+\varphi^{-2}=4+2\varphi$. The remaining products give the same result:

$$
RR^{\mathsf T}=\lambda I_4.
$$

Consequently

$$
AA^{\mathsf T}
=DSRR^{\mathsf T}S^{\mathsf T}D^{\mathsf T}
=\lambda\operatorname{diag}(2,6).
$$

Its determinant is $12\lambda^2>0$. Thus $A$ has rank two. This is an identity for every real input, not only the 240 roots. ∎

## 3. The two-dimensional plane really is inside the four-dimensional plane

Define the four-dimensional subspace $W_4=\operatorname{im}R^{\mathsf T}\subset\mathbb R^8$. Define

$$
T=\frac1{\sqrt\lambda}\operatorname{diag}(1/\sqrt2,1/\sqrt6)A.
$$

Then $TT^{\mathsf T}=I_2$. The corresponding operators on the original eight-dimensional space are

$$
\Pi_4=\frac1\lambda R^{\mathsf T}R,\qquad
\Pi_2=T^{\mathsf T}T
=\frac1\lambda R^{\mathsf T}S^{\mathsf T}P_\perp SR.
$$

**Theorem 2.** $\Pi_4$ and $\Pi_2$ are orthogonal projectors of ranks four and two, and

$$
\boxed{\Pi_4\Pi_2=\Pi_2\Pi_4=\Pi_2,\qquad W_2:=\operatorname{im}\Pi_2\subset W_4.}
$$

**Proof.** Both matrices are symmetric. The identities $RR^{\mathsf T}=\lambda I_4$ and $TT^{\mathsf T}=I_2$ imply their idempotence and ranks. Substituting the displayed matrices into either mixed product gives $\Pi_2$. Equivalently, every vector in $W_2$ has the form $R^{\mathsf T}S^{\mathsf T}w$ with $w\perp n$, hence already belongs to $W_4$. ∎

This is more than a count of dimensions: it identifies the nested subspaces and the orthogonal projections onto them.

**Exactly what is removed.** Set

$$
v_n=R^{\mathsf T}(1,1,1,0)^{\mathsf T},
\qquad v_4=R^{\mathsf T}(0,0,0,1)^{\mathsf T}.
$$

Then

$$
\boxed{\ker A=\ker R\ \mathbin{\oplus^\perp}\
\operatorname{span}(v_n)\ \mathbin{\oplus^\perp}\
\operatorname{span}(v_4).}
$$

Indeed $DS$ has kernel spanned by $(1,1,1,0)$ and $(0,0,0,1)$. The right inverse $H=R^{\mathsf T}/\lambda$ lifts that kernel; $\ker R$ is orthogonal to $\operatorname{im}R^{\mathsf T}$, and $v_n\cdot v_4=0$. The dimensions are $4+1+1=6$, as required.

The construction removes the golden perpendicular block, the selected fourth output coordinate, and the common [111] direction. Identifying either removed coordinate with physical time requires additional geometric information.

## 4. When a different direct projection is the same construction

**Theorem 3 (factorisation criterion).** A real linear map $Q:\mathbb R^8\to\mathbb R^2$ factors through this $R$ if and only if

$$
\boxed{\ker R\subseteq\ker Q.}
$$

An equivalent computable condition and the unique factor are

$$
Q(I_8-HR)=0,\qquad F=QH,\qquad Q=FR,
\quad H=\frac{R^{\mathsf T}}{\lambda}.
$$

**Proof.** If $Q=FR$, every vector killed by $R$ is killed by $Q$. Conversely, $RH=I_4$, so $v-HRv\in\ker R$ for every $v$. Kernel inclusion gives $Qv=QHRv$, hence $F=QH$ works. If two factors work, multiply their equality on the right by $H$ to prove uniqueness. ∎

For $Q=A$, the recovered factor is $F=DS$. A map can factor through $R$ while choosing a different two-plane in its output; being the specific transverse shadow further requires $F=DS$, or $F=UDS$ if an invertible change $U$ of the two output coordinates is allowed.

**Counterexample.** Let $Q_0(v)=(v_7,v_8)$ in the displayed eight-coordinate frame. The vector

$$
k=(0,0,0,0,0,0,1,-\varphi^3)^{\mathsf T}
$$

satisfies $Rk=0$, since $\varphi^2-\varphi^{-1}\varphi^3=0$. But $Q_0k=(1,-\varphi^3)\ne0$. Thus this direct rank-two projection does not factor through $R$. This is a coordinate counterexample, not an identification of those last two coordinates with a physical colour.

## 5. Why the transverse map is not one-colour selection

For three **real** channel amplitudes, $D$ uses all three:

$$
De_1=(1,1),\qquad De_2=(-1,1),\qquad De_3=(0,-2).
$$

**Theorem 4.** $D$ cannot be reconstructed from any one real coordinate $c_j$ alone.

**Proof.** If $D=L C_j$, where $C_j(c)=c_j$, then $De_k=0$ for $k\ne j$. All three displayed vectors are nonzero, a contradiction. Also $\operatorname{rank}(LC_j)\le1<2=\operatorname{rank}D$. ∎

The thesis's complex colour pairs require a separate type check. One complex channel has two real components; three real channel amplitudes are not already all of $\mathbb C^3$.

Fix a complex colour frame $(z_1,z_2,z_3)$:

- Selecting one colour is $C_j(z)=z_j$, with real rank two and complex rank one.
- Extending $D$ complex-linearly gives $D_{\mathbb C}:\mathbb C^3\to\mathbb C^2$, with complex rank two and real rank four.
- If instead the chosen spatial coordinates are the real amplitudes, $\widetilde D(z)=D(\operatorname{Re}z)$ has real rank two. It still uses all three colours, and is not complex-linear.

There is a stronger distinction under the last, explicitly stated identification. Its retained real plane is

$$
W=\{(x_1,x_2,x_3)\in\mathbb R^3:x_1+x_2+x_3=0\}\subset\mathbb C^3.
$$

Let $Jz=iz$. Then $W\cap JW=\{0\}$, since $W$ has real coordinates and $JW$ has purely imaginary coordinates. A single complex colour line $L$ instead satisfies $JL=L$. Every complex-linear invertible map, including any $\mathrm{SU}(3)$ transformation, preserves the latter property. Therefore no such transformation sends a complex colour line onto this totally real transverse plane.

This proves distinctness in the specified complex frame. It does not silently identify the Elser–Sloane lattice coordinates with octonion colour coordinates. An arbitrary real change of basis could rename any two-plane as one coordinate pair; that would change the chosen colour interpretation.

## 6. What the Fano plane proves

Let $V=\mathbb F_2^3$. The Fano points are its seven nonzero vectors, and a line is a triple $\{a,b,a+b\}$ for distinct nonzero $a,b$.

**Theorem 5.** For any chosen point $p$, the other six points partition into three pairs

$$
\boxed{\{x,x+p\},\qquad 7=1+2+2+2.}
$$

**Proof.** On $V\setminus\{0,p\}$, the map $x\mapsto x+p$ has no fixed point and squares to the identity. Its six elements therefore form three two-element orbits. Each orbit together with $p$ is one Fano line. Every Fano line through $p$ arises this way. ∎

Equivalently, the quotient $V/\langle p\rangle$ has dimension two **over $\mathbb F_2$**. Its zero coset is $\{0,p\}$ and its three nonzero cosets are the three pairs. This quotient has four elements; it is not a seven-point Fano plane or a real two-dimensional sheet.

In the octonion dictionary, after fixing a compatible multiplication convention, the six imaginary basis directions transverse to $e_p$ form three real two-planes associated with these pairs. Together with $\operatorname{span}_{\mathbb R}\{1,e_p\}$, they give the vector-space count $8=2+2+2+2$. Selecting one pair retains one such two-plane; retaining the full Fano incidence records relations among all pairs. The physical colour and Kerr identifications require their chosen frame and action.

### Why all seven Fano lines cannot be straight lines in the real shadow

There is a precise obstruction to interpreting the drawing as an incidence-preserving real projection.

**Theorem 6.** The Fano incidence pattern cannot be faithfully represented by seven distinct points and seven projective straight lines over $\mathbb R$.

**Proof.** Choose a noncollinear triple with projective coordinates

$$
a=(1,0,0),\quad b=(0,1,0),\quad c=(0,0,1).
$$

By rescaling the three coordinate representatives, the distinct points on $ab$ and $ac$ may be normalized to $d=(1,1,0)$ and $e=(1,0,1)$. The Fano point $g$ on both $cd$ and $be$ is then forced to be $(1,1,1)$. The point $f$ on both $ag$ and $bc$ is forced to be $(0,1,1)$. The seventh Fano line would require $d,e,f$ to be collinear. But

$$
\det\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}=-2\ne0.
$$

Over $\mathbb F_2$ the determinant vanishes, which is exactly why the Fano incidence is consistent there. Over $\mathbb R$ the required representation is impossible. ∎

The familiar curved seventh line is therefore a display of abstract incidence, not a straight Euclidean line produced by the projection. A labelled diagram remains valid; it must not be mistaken for an incidence-preserving real embedding.

## 7. Relation to the Kerr calculations

Theorems 1–3 prove a nested Euclidean projection and give a test for other candidates. Theorems 4–6 distinguish real transverse coordinates, complex colour selection, and finite Fano incidence. None changes the Lorentzian spacetime metric or proves a Kerr dimensional reduction.

In particular, the natural quotient metric from the Euclidean input is positive definite: $RR^{\mathsf T}=\lambda I_4$. This calculation alone does not generate Lorentzian signature. Nor can a nondegenerate eight-dimensional metric be a full pullback $R^*g_4$: any nonzero vector in $\ker R$ would be orthogonal to every vector under that pullback, making it degenerate. A physical reduction can retain extra fields or use a horizontal metric; this observation does not rule those out.

The radial-time $\mathrm{AdS}_2$ limit in [the Kerr proof note](QUEENS_KERR_CELL_DERIVATION_2026-09-12.md) is yet another specified construction. Its coordinates are radial position and time, not the two transverse coordinates above.

## 8. Verification

[The exact Sage receipt](sage/golden_transverse_fano_factorisation_2026_09_12.sage) performs **39 passing checks** over $\mathbb Q(\sqrt5)$, $\mathbb Q$, and $\mathbb F_2$, including the explicit composite, both projectors, the complete kernel, a nonfactorising direct map, the complex-structure distinction, every choice of Fano centre, and the real-incidence determinant obstruction.

[The JSON receipt](sage/_out/golden_transverse_fano_factorisation_2026_09_12.json) records the checks, matrices, kernel basis, Fano pairs, and source hash. The proofs above establish the universal statements; the exact calculations independently check their concrete identities. No floating-point sampling or Lean kernel certification is used.

Run from the repository root:

    DOT_SAGE=/tmp/queens-kerr-sage sage thesis_final/04_substrate/sage/golden_transverse_fano_factorisation_2026_09_12.sage
