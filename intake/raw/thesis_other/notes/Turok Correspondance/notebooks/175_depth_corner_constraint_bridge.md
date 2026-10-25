# Depths, corners, and the determinant

2026-09-08. Exact follow-up to notebook 174, prompted by the thermal 47,
electron depth 107, and vacuum level 167. No experimental alpha value enters
this calculation.

[Sage calculation](175_depth_corner_constraint_bridge.sage) ·
[JSON receipt](_out/175_depth_corner_constraint_bridge.json) ·
[Text receipt](_out/175_depth_corner_constraint_bridge.txt)

Run with:

~~~sh
sage -python 175_depth_corner_constraint_bridge.sage
~~~

## Chapter 5 supplies an actual corner determinant

Chapter 5 §5.2.3 displays the Gaussian corner Gram matrix. Up to a permutation
of basis it is two copies of

$$
G_{\rm block}=\begin{pmatrix}2&1\\1&84\end{pmatrix},
\qquad \det G_{\rm block}=167.
$$

The block in §5.5.5 is
$\left(\begin{smallmatrix}84&167\\167&334\end{smallmatrix}\right)$.
These are integrally equivalent: with
$U=\left(\begin{smallmatrix}0&-1\\1&2\end{smallmatrix}\right)$,
$\det U=1$ and $U^T G_{\rm block}U$ is the second block. The full rank-four
Gram determinant is $167^2$, not 167.

Using the thesis's depth identity, the same block can be written

$$
G_{\rm block}=
\begin{pmatrix}
2&1\\
1&n_e-(L_8-1)/2
\end{pmatrix},
\qquad
\det G_{\rm block}=2n_e-L_8=2(107)-47=167.
$$

This was missing from the earlier answer, which discussed only the hopping
determinant -27 and the digit-constraint determinant -768. The equality is
exact. It parametrises the existing level-p Gram block by the proposed
depths; it is not, by itself, an independent physical selection of those depths.

The other Chapter 5 links were checked directly:

- §5.3.8: $2\operatorname{tr}B_2(197)^2+\operatorname{tr}B_2(197)=2(53)+1=107$.
- §5.4.4b: $T_{47}$ acts as $7I$ on the golden two-dimensional subspace
  of the level-167 Brandt module.
- §5.2.3: $Q_b(1)=-47$ and $j(E_{197})\equiv47\pmod{167}$.

These statements concern different operations: a walk trace, a Hecke operator
at prime 47, and a polynomial evaluation/finite-field reduction. They must not
be identified merely because they return the same integers. In particular,
the calculation of $T_{47}$ establishes its scalar value; inertness in the
coefficient field and a Ramanujan bound alone do not select that value.

## The two depth assignments close the corner kernel

Chapter 6 §6.4.3 and script 04 prescribe
$c_5=-(\sigma_2+L_8)=-97$ and
$c_8=-\sigma_1^{(b)}(e_1\sigma_1+1)=-26$.
Chapter 12's compression identity is $2n_e=240-26$, so the latter value also
equals $2n_e-240$. The second equality is a verified compatibility of the
walk and depth prescriptions, not a new microscopic derivation of either.

Retain the six prescribed corner values, replace the two derivative rows
by $c_5=-97$ and $c_8=-26$, and solve. The calculation obtains

$$
c=(1,-2,16,-8,-97,113,35,-26),\qquad
g'(1)=243,\quad g'(-1)=-625.
$$

Neither derivative value is supplied to this solve. The new matrix has
determinant 8; the exact change back to derivative rows has determinant -96:
$\det A=8(-96)=-768$. All determinants refer to the row ordering in the script.

With the six corner values fixed, the exact moment identities are

$$
g'(1)=1719+12(c_5+c_8),\qquad
g'(-1)=-341+4(c_5-c_8).
$$

Writing $T=-c_5-\sigma_2$ and $n=(240+c_8)/2$ gives

$$
p=2n-T=240+\sigma_2+c_5+c_8,\qquad
g'(1)=12p-1761,\quad
g'(-1)=419-4(2n+T),
$$

where $\sigma_2=50$ remains fixed at level 167. These affine constants come
from the granted corner values; they are not independently selected constants.
The moments measure the difference and sum of the two depth magnitudes in
this conditional coordinate system.

## What remains free if only the level is fixed?

Of notebook 174's 7,645 balanced corner-preserving vectors, 101 retain
$T=47$, 30 retain $n=107$, and exactly one retains both. Fixing only
$2n-T=167$ leaves 118 vectors, or 59 if $n$ must also be integral.
For example

$$
(-1,-2,16,-6,-95,113,35,-28)
$$

has $T=45$, $n=106$, hence the same level identity, and moments
$(243,-609)$. Thus the level relation alone closes only one kernel direction.
Both individual depth assignments close the two-dimensional freedom.

This strengthens the earlier scope conclusion: the thesis contains an
arithmetic route to the two moments through its digit-depth prescriptions.
The remaining physical question concerns those prescriptions and the six
corner values, not an absence of an algebraic connection.

## Level controls and status

The actual hopping matrices at levels 47, 107 and 167 have dimensions
5, 10 and 15 and determinants -3, -24 and -27. All three levels have both
CM corner symbols equal to -1. The mirror-odd sector is absent at 47 and
has polynomial $x^2+x-1$ at both 107 and 167. Thus common corner splitting
does not make their hopping spectra identical. At the comparison level 137,
the Gaussian symbol is +1 and the hopping determinant is -21.

All assertions passed. New row-transform/depth-closure identities are
Sage-verified, not Lean-certified; a Lean port has not been performed.
Integrated into letter §§9–10 and Chapters 6 and 12. Notebook 176 extends
the check to a resultant derivation of 768 and a test of slot selection;
notebook 174 now points to this conditional depth closure.
Also keep the signed-depth convention straight: +214 and -47 are separated
by 261; 167 is the difference of the two positive magnitudes 214 and 47.
