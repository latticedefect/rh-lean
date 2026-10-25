# Why 768, and can the depth values select their slots?

2026-09-08. Follow-up to notebook 175. This calculation derives the
constraint determinant from its polynomial interpolation data and tests
the coefficient-placement assumption separately.

[Sage calculation](176_corner_resultants_and_slot_selection.sage) ·
[JSON receipt](_out/176_corner_resultants_and_slot_selection.json) ·
[Text receipt](_out/176_corner_resultants_and_slot_selection.txt)

Run with Sage's Python interface:

~~~sh
sage -python 176_corner_resultants_and_slot_selection.sage
~~~

## 1. A derivation of the determinant, not just its factorisation

Let $g(z)=\sum_{k=1}^8 c_kz^k$. Values and first derivatives at the
two real corners, together with the other corner values, are encoded
by remainders modulo

$$
(z-1)^2,\quad (z+1)^2,\quad z^2+1,\quad z^2+z+1.
$$

Use the basis $(1,z)$ for each two-dimensional remainder. The resulting
eight-by-eight remainder map has determinant 2304. Its pairwise
resultants, in the displayed polynomial order, are

$$
16,\quad4,\quad9,\quad4,\quad1,\quad1,
\qquad 16\cdot4\cdot9\cdot4=2304.
$$

These factors arise from evaluating one corner polynomial on the roots
of another, with the real corners repeated because first derivatives
are included. The script independently constructs the remainder map
and computes every resultant. The resultant convention is documented in
[Sage's polynomial reference](https://doc.sagemath.org/html/en/reference/polynomial_rings/sage/rings/polynomial/polynomial_element.html).

There is one important factor of three. Write $C_0,C_1,C_2$ for the
three mod-three coefficient sums. The cube-root remainder is

$$
(C_0-C_2)+(C_1-C_2)z,
$$

whereas the thesis records $g(1)=C_0+C_1+C_2$ and $C_1,C_2$.
The change from $(g(1),C_1,C_2)$ to
$(g(1),C_0-C_2,C_1-C_2)$ has determinant 3.
At the real corners, converting a remainder to its value and derivative
has determinant one. Reordering those rows into the thesis's order
contributes the negative sign. Thus

$$
\boxed{\det A=-2304/3=-768.}
$$

The script checks the complete identity $R=T A$, not just the determinant:
$\det R=2304$ and $\det T=-3$. Using coefficient slots $0,\ldots,7$
instead of $1,\ldots,8$ leaves the remainder determinant unchanged.

The six-value system has determinant magnitude 8 on its six-dimensional
polynomial domain. Adding the derivative at $+1$ gives magnitude 96;
adding only the derivative at $-1$ gives 32; including both gives 768.
These are separate interpolation domains of dimensions six, seven,
seven and eight, not determinants of the rectangular six-row matrix.

Consequently, the determinant is a genuine arithmetic consequence of
the specified corner/jet structure and its integer normalization.
Its factorisation as $48\cdot16$ does not, by itself, construct a
binary-octahedral action on the constraint space.

One associated source statement needs care: $(\operatorname{tr}B)^2=16$
is the square of the one-step trace. It is not the two-hop closed-walk
count, which is $\operatorname{tr}(B^2)=50$. Both are checked on the actual
level-167 Brandt matrix.

## 2. What the determinant does over the integers

The Smith diagonal is
$(1,1,1,1,2,2,8,24)$, so the integer image of $A$ has index 768.
This quantifies compatibility restrictions on possible integer RHS
vectors; it does not specify a unique RHS vector.

Notebook 175 gives a different useful factorisation:
$\det A=8(-96)$, replacing the derivative rows by the fifth and eighth
coefficient functionals. The independent thermal and electron depth
calculations supply the values in the thesis's prescriptions,

$$
-(\operatorname{tr}(B_2(167)^2)+L_8)=-97,\qquad
2\bigl(2\operatorname{tr}(B_2(197)^2)+
\operatorname{tr}(B_2(197))\bigr)-240=-26.
$$

Here $\operatorname{tr}B^2$ denotes $\operatorname{tr}(B^2)$, not
$(\operatorname{tr}B)^2$. The values are recomputed from the matrices,
not recovered by applying $A$ to the known digit vector.

## 3. Remove the prescribed slots: an exhaustive finite test

Grant the same six numerical corner values, and require that two distinct
coefficients carry -97 and -26. Do not specify which coefficients.
There are $8\cdot7=56$ ordered placements:

- 16 give inconsistent singular systems.
- 40 give full-rank systems and integer solutions.
- Five of those solutions obey the balanced digit bounds.

All integer solutions have sum 32 and therefore lie in the integer
$D_8$ sublattice of $E_8$. The five balanced placements are:

| Slot carrying -97 | Slot carrying -26 | $g'(1)$ | $g'(-1)$ | Squared digit norm |
|---:|---:|---:|---:|---:|
| 5 | 7 | -489 | -381 | 32578 |
| **5** | **8** | **243** | **-625** | **24404** |
| 8 | 1 | -285 | -233 | 29160 |
| 8 | 5 | 243 | -57 | 33208 |
| 8 | 7 | -489 | -301 | 33818 |

Thus the two scalar values, corner values, integrality, and balanced
bounds do not uniquely select their slots.

## 4. An additional selection hypothesis that does work

The Euclidean norm provides a sharper result: among **all 40 integer
solutions**, without imposing the balanced bounds, the thesis's placement
$(5,8)$ is the unique minimum of $\sum_k c_k^2$.
The minimum is 24404; the next two values are 29160 and 30524.

This gives a finite conditional selection rule:

> Given the six corner values and the requirement that two coefficients
> carry the depth-derived values -97 and -26, choose the least-norm
> integer coefficient vector.

It selects the original digits and moments without supplying their
positions, the derivative values, or alpha to the algorithm.

**Status:** the norm criterion is an exploratory additional hypothesis,
checked after inspecting the placement results. No claim of preregistration
or independent physical prediction is made. The checked thesis passages
record the digit norm and lattice membership but do not derive this
particular minimization principle from a physical action.

This is not in conflict with notebook 174: minimum norm with only the
six corner values gives 21650, not 24404. Requiring the two depth-derived
coefficient values is essential. The remaining question is whether a
physical state/action imposes those values and minimizes this norm in
the digit basis, as opposed to merely permitting that construction.

## 5. Calibration and verification boundaries

The user identifies CODATA 2018, not 2022, as the alpha fit target.
Recovering an already calibrated vector by these identities is a
consistency/selection result; it must not be reported as an independent
prediction of that same alpha measurement.

All assertions passed. The calculations are exact over the rationals
and integers. No Lean certification is claimed. The primary source
inputs were Chapter 5's operator/walk constructions, Chapter 6's
corner and walk-polynomial prescriptions, Chapter 12's depth identities,
and notebooks 174–175.
