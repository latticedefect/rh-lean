# The 50/50 color walk, the $A_2$ hexagon and confinement energy

**Date:** 2026-09-09

**Author of the framework:** Tom Blackburn

**Exact receipt:** `11_qm_brandt_arithmetic/sage/191_a2_color_walk_and_confinement_energy.sage`

**Machine output:** `11_qm_brandt_arithmetic/sage/_out/191_a2_color_walk_and_confinement_energy.json`

## 1. Tom's rule

Tom Blackburn's proposed local prism-cell rule is:

> If the neighboring cell is red, the continuing color channel is green or blue with
> equal weight. The same rule holds cyclically for all three colors.

Together with permutation symmetry, absence of a same-color hop and normalization, this rule
forces one matrix:

$$
\boxed{
P_{\rm color}
=\frac12
\begin{pmatrix}
0&1&1\\
1&0&1\\
1&1&0
\end{pmatrix}.}
$$

It is the normalized adjacency of the three-cycle. If an $S_3$-invariant matrix is written
$aI+b\mathbf1\mathbf1^T$, then zero diagonal gives $a+b=0$ and row sum one gives
$a+3b=1$. The unique solution is $a=-1/2$, $b=1/2$.

## 2. Balanced and color-charged sectors

Let

$$
P_{111}=\frac13\mathbf1\mathbf1^T,
\qquad
Q_{111}=I-P_{111}.
$$

Then

$$
\boxed{P_{\rm color}=P_{111}-\frac12Q_{111}.}
$$

The balanced RGB line $\mathbb R(1,1,1)$ has eigenvalue $1$. The complete color-imbalance
plane perpendicular to $[111]$ has the double eigenvalue $-1/2$. Therefore

$$
P_{\rm color}^n=P_{111}+\left(-\frac12\right)^nQ_{111}.
$$

The sign alternation is the stepwise color flip; the magnitude $2^{-n}$ is the mixing of an
unresolved walk toward equal color balance.

This stochastic statement must not be confused with unitary time evolution. It is the exact
normalized channel walk. A physical amplitude-level rule still requires the phase carried by
each transition.

## 3. Why the $(111)$ slice is a hexagon

The directed color changes are

$$
e_j-e_i,
\qquad i\ne j.
$$

There are six. Every one satisfies

$$
(e_j-e_i)\cdot(1,1,1)=0,
\qquad
\|e_j-e_i\|^2=2.
$$

In cyclic order they are

$$
e_1-e_2,
\quad e_1-e_3,
\quad e_2-e_3,
\quad e_2-e_1,
\quad e_3-e_1,
\quad e_3-e_2.
$$

Successive vectors have inner product $1$, hence meet at $60^\circ$; opposite nodes are
negatives. They are exactly the six roots of $A_2$, forming the regular hexagon in the plane
orthogonal to $[111]$.

The 50/50 rule chooses two outgoing directed roots from each source color. In the stationary
balanced ensemble, every one of the six directed transitions has weight $1/6$. Their second
moment is

$$
\boxed{
\frac16\sum_{i\ne j}(e_j-e_i)(e_j-e_i)^T=Q_{111}.}
$$

This is the same transverse tight-frame identity used by the magic-angle Ward derivation. The
magic-angle frame and the color-hop rule are two descriptions of the same $A_2$ transverse
resolution.

## 4. The exact local color-energy form

The normalized color Laplacian is

$$
L_{\rm color}=I-P_{\rm color}=\frac32Q_{111}.
$$

For a color amplitude $c=(r,g,b)$,

$$
\boxed{
c^TL_{\rm color}c
=\frac12\left[(r-g)^2+(g-b)^2+(b-r)^2\right].}
$$

Its spectrum is

$$
0,\frac32,\frac32.
$$

Thus:

- exact RGB balance is the unique zero-energy line;
- every nonzero transverse color imbalance has positive energy;
- pure red, pure green and pure blue defects have the same unit local energy in this
  normalization.

If the microscopic action contains $\kappa c_x^TL_{\rm color}c_x$ on each cell of a defect
path and a unit pure-color defect must persist for $N$ cells, additivity gives

$$
E_N=N\kappa.
$$

That is a linear confinement law under the stated persistence and locality assumptions. The
linear algebra alone does not prove that the substrate action imposes those assumptions.

## 5. Energy patterns on the hexagon

Treating the six directed transition nodes in cyclic order gives the hexagon graph $C_6$. Its
graph Laplacian has exact spectrum

$$
\boxed{0,1,1,3,3,4.}
$$

Writing the six cyclic nodes as $m=0,\ldots,5$, the exact Fourier patterns are

$$
f_k(m)=e^{2\pi ikm/6},
\qquad
E_k=2-e^{2\pi ik/6}-e^{-2\pi ik/6}
=4\sin^2\frac{\pi k}{6}.
$$

In winding order $k=0,\ldots,5$ the energies are

$$
\boxed{0,1,3,4,3,1.}
$$

Reflection sends $k\leftrightarrow6-k$, producing the two conjugate/chiral pairs
$(1,5)$ and $(2,4)$; $k=0$ and $k=3$ are self-conjugate. These are the six discrete
phase/winding energy patterns available on the $(111)$ slice. The constant pattern is the
unique zero mode and $k=3$ is the alternating mode.

This makes Tom's proposed classification precise in one direction: color balance and the
hexagonal phase pattern provide independent labels. It does not yet prove which observed
particle occupies which hexagon mode. That assignment must be matched to the actual Brandt
eigenvalue, chirality, generation depth and continuum charge.

## 6. Relation to prism-cell transport

Receipt 190 identifies the four-component golden pair variable as

$$
\psi=\operatorname{vec}(T),
$$

where $T$ carries the two-coordinate transverse color charge between neighboring prism-cell
frames. The present result supplies the microscopic channel data being carried:

$$
c=c_{\parallel}+c_{\perp},
\qquad
c_{\parallel}=P_{111}c,
\qquad
c_{\perp}=Q_{111}c.
$$

The balanced component is the singlet. The $A_2$ hexagon is the set of allowed directed
changes of the transverse color datum. The link transporter passes that datum to the next
cell; the Ward square penalizes failure to preserve its full two-axis operator structure.

## 7. What is exact and what remains open

### Exact

- $S_3$ symmetry, no self-hop and normalization uniquely yield 50/50 hopping to the other
  two colors.
- The walk splits as $P_{111}-Q_{111}/2$.
- The six directed transitions are the $A_2$ root hexagon in the $(111)$ plane.
- Their stationary second moment is $Q_{111}$.
- The local imbalance energy is the sum of three squared color differences.
- The hexagon Laplacian spectrum is $0,1,1,3,3,4$.
- Its ordered winding energies are $0,1,3,4,3,1$, with reflection pairing
  $k\leftrightarrow6-k$.

### Conditional

- A color defect maintained over $N$ cells has linear energy $N\kappa$ if the local
  imbalance cost is additive.
- This linear cost is the microscopic confinement string energy.

### Open

- Derive the color Laplacian term and its coefficient from the full prism-cell action.
- Determine the amplitude phases, rather than only the normalized 50/50 transition weights.
- Map the hexagon modes, Brandt energies, chirality and generation data to each observed
  particle without fitting labels after the fact.

## 8. Verdict

The statement “red forces a 50/50 green-or-blue continuation, and a $(111)$ slice is
hexagonal” is exact and mutually consistent:

$$
\boxed{
P_{\rm color}=P_{111}-\frac12Q_{111},
\qquad
\frac16\sum_{A_2\ {m roots}}\alpha\alpha^T=Q_{111},
\qquad
E_{\rm color}=\frac12\sum_{i<j}(c_i-c_j)^2.}
$$

Balance gives the cost-free singlet. Imbalance gives the two-dimensional color-charged
sector. The $A_2$ hexagon records the six oriented ways that charge can pass between channels.
Persistent imbalance has a linear additive cost, which is the precise confinement candidate.

**Subsequent prime selector (receipt 192).** At a prime,
$r_{A_2}(2p)=6(1+\chi_3(p))$ selects zero, one or two hexagons in the inert, ramified
and split cases, while Frobenius preserves or reverses the winding orientation. Thus the
hexagon patterns are not all arithmetically available at every level; the prime supplies
their shell and chirality selector. Chapters 4 and 7 already provide the independent Brandt
level, electron depth and generation data. Receipt 192 composes with those assignments; the
remaining gap is their microscopic dynamical coupling, not a missing electron-depth rule.
