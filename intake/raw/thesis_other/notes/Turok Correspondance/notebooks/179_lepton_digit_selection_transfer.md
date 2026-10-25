# 179 — Does alpha's digit-selection test extend to the leptons?

## Result

**Yes, conditionally:** the same placement-selection test selects the
original muon and tau mass arrays, and their separate frustration arrays,
when their six corner values and the two values belonging to positions
5 and 8 are granted. Each has 40 integer candidate placements; every
tested energy selects the original placement uniquely.

**No, not as an arbitrary-anchor rule:** replacing those two values by
other existing cross-particle references can lose the selection. The
corners alone also admit lower-energy balanced vectors.

This advances the lepton-digit task but does not close its physical
input-selection problem. The test ranks candidates without fitting a
mass; its corner data are computed from the known arrays and granted,
not independently derived here.

## 1. The existing source chain

Chapter 7 §7.2.7 was read in full. It already specifies the zero-sum
frustration arrays and their named coefficient formulas. Chapter 7
§7.3.1c and receipt 89 then reconstruct the actual mass digits:

$$
g(z)=a z(1+z)^k+f(z),\qquad f(1)=0.
$$

For the muon, the polynomial backbone is $-z$; for the tau it is
$-37z(1+z)^2$. These polynomial backbones are not the depth backbones
$144/13$ and $305/18$ of the mass equation.

| object | coefficient vector |
|---|---|
| muon mass digits | $(0,-1,-22,35,9,-85,-53,116)$ |
| muon frustration | $(1,-1,-22,35,9,-85,-53,116)$ |
| tau mass digits | $(0,-21,-34,-49,89,-103,-116,86)$ |
| tau frustration | $(37,53,3,-49,89,-103,-116,86)$ |

Receipt 89 was read in full; it already checks both reconstructions.
The present calculation repeats the exact coefficient identities,
rather than proposing this decomposition as new work.

The fifth/eighth values have existing thesis prescriptions:

$$
\begin{array}{lll}
\mu:&9=h^\vee_{F_4},&116=\sigma_1 H(349)=4\cdot29,\\
\tau:&89=F_{11},&86=2(Z_B^2+b_{\rm geom})=2(36+7).
\end{array}
$$

Here $b_{\rm geom}=7$ is the geometric frustration count, not the
particle's depth backbone. The script freshly checks the Brandt
dimension and trace and the numerical expressions for 116, 89 and 86;
9 is the named dual Coxeter number specified in Chapter 7.

The electron two-walk trace is also checked afresh:
$\operatorname{tr}(B_2(197)^2)=53$, giving the existing references
$f_{\mu,7}=-53$ and $f_{\tau,2}=53$.

The source review also distinguishes the actual Banach engine from the
summary spectrum script. Step 9 of receipt 15 assigns its displayed
lepton masses from its supplied reference values; it is not an
independent root calculation. The engine and receipt 89, not that
summary assignment, are the relevant sources for the arrays.

## 2. What the transfer test grants

The eight-by-eight corner/moment matrix is exactly the one used in
receipts 174–178, with determinant $-768$. Retain only the six
non-derivative rows, in the order

$$
g(1),\quad g(-1),\quad \operatorname{Re}g(i),\quad
\operatorname{Im}g(i),\quad C_1,\quad C_2.
$$

For each known array, the resulting corner values are:

| object | six retained values |
|---|---|
| muon digits | $(-1,131,237,84,-18,124)$ |
| tau digits | $(-148,-26,161,239,-165,154)$ |
| muon frustration | $(0,130,237,85,-17,124)$ |
| tau frustration | $(0,-26,87,239,-128,228)$ |

These are **inherited conditions**, not new predictions. We grant them
and the respective pair $(9,116)$ or $(89,86)$, then place that pair
in all 56 ordered pairs of distinct slots. Positions 5 and 8 are not
imposed on the candidate solutions. In each primary test, 16 systems
are inconsistent and 40 have integer solutions; none is a consistent
singular family. No balanced-digit bound is used to obtain the minimum.

The metrics are fixed by receipt 177 before the lepton comparison:

- Euclidean norm, hence the positive-multiple root-channel actions of 178.
- $(3I-M)^2$ for the explicit fold.
- $75I+8M$ for its Ward-corrected pair.
- The same two metrics for the existing Coxeter construction.

No rotation, weight or measured mass is optimized to improve the result.

## 3. The primary transfer succeeds

| object | Euclidean minimum | selected slots | tested metrics selecting uniquely |
|---|---:|---|---:|
| alpha control | 24404 | $(5,8)$ | 5/5 |
| muon digits | 25281 | $(5,8)$ | 5/5 |
| tau digits | 43380 | $(5,8)$ | 5/5 |
| muon frustration | 25282 | $(5,8)$ | 5/5 |
| tau frustration | 45970 | $(5,8)$ | 5/5 |

The script asserts uniqueness, not just that the original energy
ties the minimum. The selected mass-digit vectors imply derivative
moments $(164,-948)$ for the muon and $(-637,-301)$ for the tau.
Those derivative values were not supplied to the ranking.

The distinction between full digits and frustration matters for the
lattice reading. The muon digit sum is $-1$, so that integral vector
is **not** in the standard $E_8$ lattice in these coordinates.
Its frustration vector has sum zero and is in $D_8\subset E_8$.
The tau digits sum to $-148$, and its frustration sums to zero;
both meet that lattice condition. The root-field map of 178 acts
on any real eight-vector, so the odd muon sum does not invalidate
the quadratic field-map identity. It does invalidate calling that
particular full digit vector an $E_8$ lattice vector without a shift.

## 4. Countertests prevent a universal-selection claim

First, drop the two coefficient values and retain only the six
corners. The complete integer corner-preserving directions are

$$
v_1=(-1,-1,-1,0,1,1,1,0),\qquad
v_2=(0,-1,-1,-1,0,1,1,1).
$$

The script checks the nearby points $c+a v_1+b v_2$ for
$-2\le a,b\le2$. Every object and every tested metric has a
strictly lower-energy balanced neighbor. These are sufficient
counterexamples; this local scan does not claim to find global minima.
For example, the muon digit norm falls from 25281 to 24801 at
$(a,b)=(2,2)$, and the tau digit norm from 43380 to 43044.

Second, use other references explicitly named in Chapter 7:

**Muon frustration:** grant $35$ and $-53$, originally at slots 4 and 7.
There are again 40 integer solutions and 16 inconsistent systems.
The Euclidean norm prefers

$$
(-25,-1,-22,61,35,-85,-53,90),
$$

with norm 24190 rather than 25282. This vector is balanced and
zero-sum and preserves the six corners. The single Coxeter square
still selects the original, but the other four tested metrics do not.

**Tau frustration:** grant $53$ and $-116$, originally at slots 2 and 7.
Here 40 systems have a unique integer solution, 14 are inconsistent,
and **two are consistent singular families**. They must not be
silently dropped from an exhaustive claim. In particular, the
original slot pair fixes only $a+b=0$ in the corner-preserving family.
Even without moving those anchors, the balanced vector

$$
f_\tau+(v_1-v_2)
=(36,53,3,-48,90,-103,-116,85)
$$

has squared norm $45808<45970$. The full family has norm
$45970-166a+4a^2$ at $b=-a$, exhibiting the remaining freedom directly.

The JSON lists full-rank candidates separately from these singular
systems and records balanced anchor-preserving counterexamples.
Full-rank energy rankings are not presented as an optimization over
the singular families. A lower-energy witness already suffices to
disprove selection of the original.

## 5. What this adds to the task list

The direct transfer question now has a positive answer with a clear
scope: the fifth/eighth value prescriptions and the corner data,
together with the tested actions, select the original muon and tau
arrays. This holds before and after removing their polynomial
backbones.

The sharper next question is **why those corner data and those two
coefficient values are imposed**. Merely observing that other
coefficients refer to other particles does not make every pair a
successful selector. The failed alternatives identify a distinction
the physical mechanism has to explain.

This is not yet evidence of statistical rarity: no random-array
baseline or family-wide significance test is claimed. Nor does it
select particle levels, stiffness integers, or magnetic-moment
corrections. Those remain separate entries in the task list.

## Verification

The companion script runs with Sage in Python mode and reads the
golden-matrix receipt from notebook 177. It reconstructs the corner
matrix, validates the old alpha control, checks the source array
decomposition and electron trace, enumerates every ordered anchor
placement, and records the counterexamples.

All assertions passed on 2026-09-08. New finite identities and tests are
Sage-verified; a Lean port has not been performed. Neither historical
input selection nor the physical field interpretation is certified
by these checks.

