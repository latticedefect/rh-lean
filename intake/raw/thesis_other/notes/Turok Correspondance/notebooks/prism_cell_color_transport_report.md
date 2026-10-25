# Prism-cell color transport as the golden pair variable

**Date:** 2026-09-09

**Author of the framework:** Tom Blackburn

**Exact receipt:** `11_qm_brandt_arithmetic/sage/190_prism_cell_color_transport.sage`

**Machine output:** `11_qm_brandt_arithmetic/sage/_out/190_prism_cell_color_transport.json`

## 1. The correction to the field interpretation

Receipt 189 described the variable

$$
\psi\in G\otimes G
$$

as an operator-valued two-cell pair field. Tom Blackburn's prism-cell interpretation makes
that statement more precise. The quantity that passes between cells is the cell's transverse
color/chiral charge. The four-component pair variable is the vectorization of the bond map
that transports this two-component charge from one cell frame to the next:

$$
\boxed{\psi=\operatorname{vec}(T),\qquad T:G_{\rm left}\longrightarrow G_{\rm right}.}
$$

Thus $\psi$ need not be interpreted as an unrelated new onsite particle field. It is a link
transporter. This is why the fundamental unit is a prism cell: the cell has distinguished
channel directions, while a shared boundary must pass the channel data into the neighboring
cell's frame.

The final sentence is a framework interpretation. The exact content proved below is the
equivalence between the pair Ward square and an intercell intertwining cost.

## 2. Exact vectorization identity

For possibly different left and right channel operators define

$$
\Delta_{O_L,O_R}
=O_L\otimes I-I\otimes O_R^T.
$$

With column-major vectorization,

$$
(A\otimes B)\operatorname{vec}(T)
=\operatorname{vec}(BTA^T).
$$

Therefore

$$
\boxed{
\Delta_{O_L,O_R}\operatorname{vec}(T)
=\operatorname{vec}(T O_L^T-O_R^T T).}
$$

The Ward residual is exactly the failure of $T$ to intertwine the source-cell and
target-cell channel operators. It is not merely analogous to a transport defect.

For aligned cell frames, $O_L=O_R=O$, and the condition becomes

$$
TO^T=O^TT.
$$

The receipt verifies this polynomially for a completely general $2\times2$ transporter
$T=((a,b),(c,d))$ and separately for both Brandt-derived golden axes $Z_g$ and $X_g$.

## 3. Both color axes force identity transport

**Correction, 2026-09-09.** The original orientation check tested only $\det I=1$,
which cannot distinguish $I$ from $-I$ in two dimensions. Receipt 190 now tests both
orientation-preserving zero-cost transporters and equality of their normalized rank-one
projectors. Its strengthened run remains 25/25 assertions. The downstream receipts 191
and 192 were rerun and pass 48/48 and 46/46 respectively; the separate
[integration controls](pair_chain_integration_controls.py) pass 12 checks of the CHSH bound,
operator notation, Casimir sign, transporter sign and prime-to-six winding qualification.

The two golden operators obey

$$
Z_g^2=X_g^2=I,
\qquad
Z_gX_g+X_gZ_g=0.
$$

They generate the full local $M_2$ algebra. Hence their common commutant consists only of
scalars. Receipt 190 verifies this directly: the linear map

$$
T\longmapsto([T,Z_g],[T,X_g])
$$

has rank three on the four-dimensional matrix space, so

$$
\boxed{[T,Z_g]=[T,X_g]=0\quad\Longleftrightarrow\quad T=tI.}
$$

For real norm-preserving transport, $T^TT=I$ forces $t=\pm1$. Both $I$ and $-I$
have determinant $+1$, so positive orientation does not select between them. Their normalized
vectorizations differ only by an overall sign and give the same rank-one projector. The
additional convention $\operatorname{tr}T>0$ selects $T=I$, whose normalized vectorization is

$$
\frac{\operatorname{vec}(I)}{\sqrt2}=|\Omega\rangle.
$$

So the Bell/coevaluation ray is the normalized identity channel between two aligned prism
cells. Its entanglement records perfect channel matching across the bond; it is not an
additional stochastic instruction.

## 4. The pair action is a transport action

Under $\psi=\operatorname{vec}(T)$, the action of receipt 189 becomes

$$
\boxed{
S_{\rm link}[T]
=\frac{\kappa}{4}\sum_{i=1}^3
\|TO_i^T-O_i^TT\|_F^2.}
$$

Because vectorization preserves the Frobenius norm, this is identically the earlier pair
action

$$
S_{\rm pair}[\psi]
=\frac{\kappa}{4}\sum_i\|\Delta_{O_i}\psi\|^2.
$$

Its Hessian has rank three and its zero-cost line is $T=tI$. After norm and orientation are
fixed, the zero-cost link is identity transport.

This provides a physical interpretation for why the pair space has four components:
a linear transporter between two two-coordinate color planes is a $2\times2$ matrix.

## 5. Local-frame covariance

Identity transport is correct only when neighboring prism cells use aligned channel frames.
If the target frame is rotated by an orthogonal matrix $Q$, then

$$
O_i^{R}=QO_i^{L}Q^T,
\qquad
T=Q
$$

gives

$$
T O_i^L-O_i^R T=0.
$$

Receipt 190 tests this exactly for the orientation-preserving golden rotation $Q=J$ and both
independent channel axes. Thus the theory does not require color coordinates to remain fixed
in one global basis. It requires the charge to be carried covariantly from one cell frame to
the next.

For an arbitrary two-coordinate transverse charge $q$, the bond law is simply

$$
q_R=Tq_L.
$$

Aligned cells give $q_R=q_L$; rotated cells preserve $\|q\|$ while rotating its coordinates.

## 6. Relation to the existing thesis definitions

The thesis already contains the ingredients of this interpretation, but previously did not
compose them into the displayed link equation:

1. Chapter 4 calls the prism cell the fundamental unit and assigns its traversal to boundary
   transitions.
2. Chapter 4 receipt 198 identifies the $[111]$-transverse two-plane with the golden Brandt
   sector.
3. Chapter 8 identifies color charge with an orbital-chirality/channel label and the color
   dynamics with hops between three channels.
4. Receipt 189 derives the single $S_3/E_8$-invariant stiffness and the normalized map from
   geometric color coordinates to $(Z_g,X_g)$.

Receipt 190 supplies the missing algebraic composition: the four-component pair variable is
the two-by-two link map that passes the two-coordinate imbalance charge across a cell boundary.

## 7. What this closes and what it does not

### Closed exactly

- The pair residual is an intertwining defect.
- The pair action is a Frobenius-norm transport action.
- Preserving both golden axes forces scalar identity transport in aligned frames.
- A rotated target frame determines the corresponding orthogonal transporter up to sign.
- The aligned zero-cost pair ray is uniquely the coevaluation/Bell ray; its matrix representative requires a sign convention.

### Still an identification

- The two golden coordinates are the physical prism cell's transverse color/chiral charge.
- A cell boundary carries the transporter $T$ in the microscopic substrate.

### Still open dynamically

- Derive $T$ from the seven prism-cell boundary transitions rather than declaring a link
  variable.
- Derive $\kappa$ and the coupling of this link sector to the scalar/Maxwell/gravity action.
- Derive the physical composition of separated cells, preparation and detector response.

The rank obstruction from receipt 189 remains important. Reinterpreting $\psi$ as a link
transporter explains its field content; it does not turn the old rank-one scalar residual into
the rank-three link action. A lattice gauge/link extension is still required unless an existing
microscopic prism-boundary variable can be shown to supply $T$.

## 8. Verdict

Tom's statement “it is the cell's color charge, but it passes along” has an exact algebraic
form:

$$
\boxed{
q_R=Tq_L,
\qquad
S_{\rm link}[T]
=\frac{\kappa}{4}\sum_i
\|T(O_i^L)^T-(O_i^R)^T T\|_F^2.}
$$

The charge is the transported two-coordinate color/chiral datum. The pair variable is its
intercell transporter. The zero-cost Bell/coevaluation ray is identity transport between
aligned prism cells. This interpretation removes the need to posit an unrelated pair particle,
but it does not yet derive the link sector from the scalar action.
