# 177 — Does the perfect square select the alpha digits?

## Question and result

Notebook 176 found that the thesis digits uniquely minimize the Euclidean
squared norm over the 40 integer solutions obtained by placing two prescribed
coefficient values in every pair of distinct slots. The question here is whether
the perfect-square structure supplies that norm, rather than merely resembling
a least-norm rule.

There is a stronger result than the original norm test. Two existing
eight-dimensional golden operators both select the thesis digits under
the energy $\|(3I-M)c\|^2$. Their spectrally conjugate squares also obey

$$
(3I-M)^2+(4I+M)^2=27I.
$$

Consequently the equally weighted pair gives exactly $27\|c\|^2$, not an
approximation to it. For the Coxeter construction, either square already
has the thesis vector as its unique minimum over the 40 solutions; every
positive weighting of the pair therefore retains that minimum.

This is an exact finite variational construction. Identifying it with
the original 15-vertex scalar action remains a separate step. The
six corner values and the two depth-derived values remain inputs.

## 1. What was held fixed

The script reconstructs the six corner equations from notebook 176, with
right-hand side $(32,122,-145,-147,28,-125)$. It computes the two additional
values from fresh Brandt matrices:

$$
v_{\rm thermal}=-(\operatorname{tr}(B_2(167)^2)+L_8)=-97,\qquad
v_{\rm electron}=2n_e-240=-26,
$$

where the first trace means $\operatorname{tr}(B_2(167)^2)=50$,
$L_8=47$ comes from the eighth power of the golden companion, and
$n_e=2\operatorname{tr}(B_2(197)^2)+\operatorname{tr}B_2(197)=107$.

The values are placed in all 56 ordered pairs of distinct slots.
Sixteen systems are inconsistent and 40 have integer solutions.
No balanced-digit bound is imposed in comparing their energies.
The reference solution is

$$
c_*=(1,-2,16,-8,-97,113,35,-26),\qquad \|c_*\|^2=24404.
$$

The placement, derivative moments, and measured alpha are not supplied to the
minimization. However, the six corner values and the two value prescriptions
belong to the existing, historically calibrated construction. This is a
conditional selection test, not an independent prediction of CODATA 2018.
The new action tests were devised after the minimum-norm observation.

## 2. The existing golden fold really resolves the norm

Take the four-by-eight matrix $R$ printed in Chapter 4's receipt 46 and
let $R^\sigma$ replace $\sqrt5$ by $-\sqrt5$. Exact arithmetic gives

$$
RR^T=(5+\sqrt5)I_4,\quad
R^\sigma(R^\sigma)^T=(5-\sqrt5)I_4,\quad
R(R^\sigma)^T=0.
$$

Therefore

$$
P=\frac{R^TR}{5+\sqrt5},\qquad
P^\perp=\frac{(R^\sigma)^TR^\sigma}{5-\sqrt5}
$$

are complementary orthogonal rank-four projectors. In particular,

$$
\|c\|^2=
\frac{\|Rc\|^2}{5+\sqrt5}
+\frac{\|R^\sigma c\|^2}{5-\sqrt5}.
$$

This identity holds for every real eight-vector, not only the 240 roots
or the fitted digits. A single fold does not preserve the full norm:
$R^TR$ has rank four. The complementary four-spaces should also not be
confused with the two radial shells seen after projecting the root set
through one fold.

For the 40 solutions, minimizing $\|Pc\|^2$ alone chooses slots $(8,5)$,
not the thesis placement; minimizing $\|P^\perp c\|^2$ chooses $(5,8)$.
Their normalized sum chooses $(5,8)$. Thus retaining both terms matters.

## 3. The golden polynomial supplies the squared operator

There are two already specified constructions to test, without rotating
a basis to improve the answer.

First, the explicit fold supplies

$$
M_R=\sqrt5P-\varphi I.
$$

Second, Chapter 4's Coxeter construction supplies

$$
M_C=C^6+C^{-6},
$$

where $C$ is the ordered product of simple-root reflections given in the
chapter. The script rebuilds that product in its stated Bourbaki coordinates.
Both operators are symmetric and satisfy

$$
M^2+M-I=0.
$$

They are tested separately in their existing coordinate conventions; sharing
a polynomial does not identify their bases or make either matrix the
15-dimensional Brandt operator.

Set $H=3I-M$ and $\widetilde H=4I+M$. The second operator exchanges the
golden spectral values: it uses $M\mapsto-I-M$. This is **spectral
conjugation**, not entrywise Galois conjugation of a rational matrix.

The quadratic relation immediately gives

$$
H^2=10I-7M,\qquad
\widetilde H^2=17I+7M,\qquad
H^2+\widetilde H^2=27I,\qquad
H\widetilde H=11I.
$$

Hence the positive paired action is exactly

$$
S_{\rm pair}(c)=\frac12\left(\|Hc\|^2+
\|\widetilde Hc\|^2\right)=\frac{27}{2}\|c\|^2.
$$

The 27 is already the sum of the squared golden Hamiltonian eigenvalues.
It has not been chosen to reproduce alpha. This is a sum of two positive
squares; equating it to a Lorentzian or Wick-rotated physical action
would still require its field and contour prescription.

## 4. Exhaustive energy comparison

The table reports squared norms, without the common action factor $1/2$.

| metric | minimum slots | minimum energy | next energy |
|---|---|---:|---:|
| Euclidean | $(5,8)$ | 24404 | 29160 |
| explicit-fold $H^2$ | $(5,8)$ | 233722 | 313570 |
| explicit-fold $\widetilde H^2$ | $(8,5)$ | 401898 | 425186 |
| Coxeter $H^2$ | $(5,8)$ | 394092 | 450000 |
| Coxeter $\widetilde H^2$ | $(5,8)$ | 264816 | 307784 |

For both constructions the paired energy at $c_*$ is
$27\cdot24404=658908$. The pair has the same unique minimizer as
the Euclidean norm.

There is useful robustness beyond equal weighting. Write the energy as
$c^T(H^2+t\widetilde H^2)c$:

- For the explicit fold, the thesis vector remains the unique minimum for
  $0<t<919/82$. At $t=919/82$, slots $(8,5)$ tie it.
- For the Coxeter construction, it remains the unique minimum for **every
  $t>0$**, because it minimizes each square separately.

These intervals are obtained by intersecting all 39 linear energy-difference
inequalities, not by sampling weights. The receipt also records the exact
bounds for weighting the complementary projection norms.

## 5. Controls: what the squares do not select

Remove the two prescribed coefficient values and keep only the six corners.
Their integer family is

$$
c=c_*+a(-1,-1,-1,0,1,1,1,0)
       +b(0,-1,-1,-1,0,1,1,1).
$$

All 7645 members satisfying $-120\le c_k<120$ are tested. None of the
following energies selects $c_*$:

| metric | minimizing $(a,b)$ | minimum energy |
|---|---|---:|
| Euclidean, hence also the equally weighted pair | $(12,-27)$ | 21650 |
| explicit-fold $H^2$ | $(4,-23)$ | 200420 |
| Coxeter $H^2$ | $(16,-24)$ | 367676 |
| Coxeter $\widetilde H^2$ | $(12,-30)$ | 213588 |

Thus the square improves the **placement-selection** argument once the
two values are granted. It does not derive those values from the corners.

The Weil construction gives another useful check. Zero-padding the digits
into slots $1,\ldots,8$ of $\mathbb C[\mathbb Z/12]$ and applying the
normalized Fourier transform preserves $\|c\|^2$ exactly. But symmetry
alone does not force that norm: the four commuting parity projectors
of receipt 101, of ranks $6,3,2,1$, admit independently positive weights.
For example, $W=I+9P_{ee}$ is positive and invariant under the same
Weil generators, yet its induced digit norm selects slots $(8,1)$.
Parseval gives the Euclidean form; Weil invariance by itself does not
exclude alternatives.

## 6. The precise remaining connection to the scalar field

For the original Brandt operator, the exact detailed-balance metric in
the Sage matrix convention is

$$
G=\operatorname{diag}(1/w_i),\qquad B^TG=GB,
$$

with $w_i$ the monodromy weights. For $H_B=3I-B$, the positive quadratic
scalar action is $\tfrac12\phi^TH_B^TGH_B\phi$.
Its kernel has rank 14, with the constant Ward mode removed.

If the digits represent fields by $\phi=Jc$, the induced digit metric is

$$
Q_J=J^TH_B^TGH_BJ.
$$

The calculation above has not supplied that $J$. There is also an exact
obstruction to the simplest proposed identification: if $BJ=JM$ for
one of the eight-dimensional golden operators, then

$$
(B^2+B-I)J=0.
$$

The actual golden kernel of $B^2+B-I$ has dimension **two**. Therefore
such a $15$-by-$8$ intertwiner has rank at most two and cannot inject all
eight digit coordinates. This rules out that particular shortcut; it does
not rule out a different field map, additional fields, or a different
operator relationship.

Chapter 6's already exhibited Weil connection identifies the corner Fourier
rows with the discriminant module. That is a real existing construction,
but it is not the field embedding required by this equation.

The next physical question is consequently narrow: does the cell theory
produce an eight-component field with the golden square, or its paired
version, and impose the two depth-derived coefficient values? The tested
finite action then selects the original digits. Without that physical
identification, calling this a derivation from Turok's scalar action would
go beyond the calculation.

## Follow-up: the wider thesis supplies a root-level map

Receipt 178 follows the existing 240 root channels rather than insisting
on one scalar per Brandt vertex. The structure-factor tangent map
$\psi_r=r\cdot c$ has $X^TX=60I_8$; both the existing mirror-momentum
kernel and the root-graph square pull back to multiples of the digit
norm. Averaging to the fifteen cells annihilates these modes. The
rank-two obstruction above therefore applies to the stated Brandt
intertwiner, not to every field space already present in the thesis.
Receipt 178 also identifies the golden exchange with $T_4=B_2^2-2I$
and tests the Ward-corrected square pair. See that notebook for the
exact construction and the remaining amplitude/constraint assumptions.

## Sources, verification, and status

Local sources used:
- Chapter 4, “The golden operator on the cascade,” for the Coxeter construction.
- Chapter 4 receipt 46, for the explicit fold and scalar square.
- Chapter 6, the companion Weil representation subsection.
- Chapter 11 receipts 99 and 101, for the Fourier realization and parity projectors.
- The cell-action lepton audit, for the distinction between scalar and auxiliary actions.
- Correspondence notebooks 175 and 176, for depth inputs and slot enumeration.

The companion Sage script independently rebuilds the operators, Brandt inputs,
40 placements, and 7645 corner-only controls. Its JSON contains exact matrices,
energy comparisons, polynomial controls, and weight intervals. All assertions
passed on 2026-09-08. New finite identities are Sage-verified and should be
ported to Lean; no Lean certification is claimed here.

**Status:** exact algebra and exhaustive finite computation; a conditional
variational selection mechanism, not yet a microscopic physical derivation.
