# 178 — The root-level field map already suggested by the thesis

## What the wider search changes

Notebook 177 compared eight digit coordinates to a single scalar on the
15 Brandt vertices. Its obstruction to an injective golden intertwiner
in that space is correct, but too narrow to exhaust the thesis's field
content. Chapter 4 also keeps **240 root channels, grouped into fifteen
sets of sixteen**. Chapters 6 and 8 already supply their structure factor.
Those channels provide a concrete alternative field map.

The new calculation constructs that map and obtains an exactly Euclidean
digit metric from both the existing mirror-momentum kernel and a square
of the root-graph Laplacian. It also shows precisely why the map cannot
be recovered by simply averaging the sixteen channels into one scalar.

The second discovery is that the golden spectral exchange used in 177 is
already the restriction of the two-step Hecke operator. Its Ward
normalization needs care; the corrected operator still selects the
thesis digits in the finite placement test.

These are source-based extensions, not an assertion that every physical
identification is now proved.

## 1. Relevant material found in the thesis

- **Chapter 8 §8.3.7**, read as a complete subsection: the root structure
  factor, its isotropic quadratic term, and the moment tensor with
  diagonal entries 60.
- **Chapter 6 receipt 06**, read in full: constructs that structure
  factor and connects the root count to the digit encoding.
- **Chapter 4 receipt 20**, read in full: the greedy partition into
  fifteen independent sets of sixteen and its inter-block adjacency.
  Its legacy Brandt constructor is not reused; the new test constructs
  the level-167 matrix directly.
- **The earlier field-norm attachment**: specifies the 240 roots as
  proposed momentum channels and the exact mirror product 16.
- **Chapter 10's orbit-a kinetic-zero discussion**: the polynomial
  $B_2^2-2I$ exchanges the golden eigenvalues.
- **Chapters 7 and 11's icosian-unit discussions**: the lattice is
  organized as a rank-four module over the quadratic integer ring,
  not a single two-dimensional copy. Sharing the quadratic field
  is therefore not limited to embedding eight coordinates into
  one golden pair.
- **Chapter 6's later limitations**: the digit vector is not itself
  a root on one of the golden shells, and its positional encoding
  is distinct from a spectral resolvent.

This is a targeted search and reading of those passages and scripts,
not a claim to have read every chapter in this pass.

## 2. The field map and its normalization

Put the 240 roots $r$ into the rows of a $240$-by-$8$ matrix $X$.
Define the root-channel amplitudes by

$$
\psi=Xc,\qquad \psi_r=r\cdot c.
$$

This is not a matrix chosen by whitening a desired energy. It is the
linearization of the already used mode family:

$$
\left.\frac{d}{d\epsilon}e^{\epsilon r\cdot c}
\right|_{\epsilon=0}=r\cdot c.
$$

The full moment identity, including its off-diagonal entries, is

$$
X^TX=\sum_{r\in\Phi(E_8)}rr^T=60I_8.
$$

Thus $X$ has rank eight and $\|\psi\|^2=60\|c\|^2$. The existing
structure-factor coefficient 30 is exactly half this Hessian.
No alpha value or slot assignment is used to construct $X$.

**Physical assumption:** a field is being restricted to these eight
linearized root-channel amplitudes, and the digit vector is identified
with their coefficients. The structure factor supplies this natural
map, but does not by itself impose the restriction dynamically on an
arbitrary field with 240 amplitudes. The tangent interpretation is
local at the uniform mode family; it is not a claim that
$e^{r\cdot c}=1+r\cdot c$ at the finite digit vector.

## 3. Pull back the existing mirror-momentum kernel

The earlier correspondence already proposes the momentum reading

$$
k_r=\|Rr\|^2\|R^\sigma r\|^2=16
\quad\hbox{for every root }r.
$$

That identity is recomputed in exact $\mathbb Q(\sqrt5)$. If the positive
quadratic mode action uses this kernel, then

$$
S_{\rm mirror}[\psi]=\frac12\sum_r k_r|\psi_r|^2,
\qquad
X^T\operatorname{diag}(k_r)X=960I_8,
$$

and consequently

$$
S_{\rm mirror}[Xc]=480\|c\|^2.
$$

This is a concrete field-space origin for a multiple of the digit norm,
conditional on the thesis's momentum/kernel identification and the
amplitude restriction just stated. It is not the same operator as the
15-vertex Brandt square.

The unprojected root momenta give the same selection: each root has
$r^2=2$, so the fourth-order momentum kernel $(r^2)^2=4$ pulls back
to $240I_8$. This illustrates the limitation as well as the robustness:
the Euclidean metric follows from the isotropic root second moment.
Its occurrence does not uniquely distinguish a mirror mechanism or
a particular interacting action.

The fixed root set contains no zero-momentum root. Its constant diagonal
momentum kernel must not be confused with a graph Laplacian acting on
the constant vector of mode labels.

## 4. An actual graph square gives the same metric

Use the existing root adjacency $A_{rs}=1$ when $r\cdot s=1$.
The graph is 56-regular. Exact multiplication gives

$$
AX=28X.
$$

For the root-graph Laplacian $L=56I_{240}-A$,

$$
LX=28X,\qquad X^TL^2X=60\cdot28^2I_8=47040I_8.
$$

Therefore the ordinary positive graph-square action restricted to these
amplitudes is

$$
S_{\rm graph}[Xc]=\frac12\|LXc\|^2=23520\|c\|^2.
$$

Here the Ward constant is genuinely present: $L\mathbf1=0$, while
$X^T\mathbf1=0$. The eight coordinate modes lie in the nonconstant
sector. This is an explicit squared-Laplacian construction using
the thesis root graph, not a derivation equating that graph with
the Brandt graph or with the continuum scalar dynamics.

## 5. Why the fifteen-cell average misses the map

Rebuild the precise greedy partition of Chapter 4 receipt 20.
Let $Z$ be its $240$-by-$15$ class-indicator matrix and
$C=Z^T/16$ its averaging map. The calculation gives

$$
CX=0.
$$

Every class has zero root-vector sum. The linear root-channel amplitudes
therefore have zero mean within every cell. They are internal
nonconstant modes, invisible to one averaged scalar per cell.

The adjacency quotient is also computed:

$$
CAZ=4(\mathbf1_{15\times15}-I_{15}).
$$

It is not $B_2(167)$: its diagonal and trace vanish, whereas the Brandt
trace is four. The distinction was already the point of the old
partition test. Counting $240=15\cdot16$ does not make the two hopping
operators identical.

The conclusion is narrower and more useful than “there is no field
map”: the explicit root-field map exists, but the scalar average
discards it. This result concerns the existing greedy partition,
not every conceivable grouping of roots.

## 6. The golden conjugate is already a two-step operator

For the actual Brandt module, the script verifies

$$
T_4=B_2^2-2I.
$$

On its golden sector, $B_2^2+B_2-I=0$, hence

$$
T_4=-I-B_2.
$$

This is the exchange used in notebook 177. It is already present in
the Chapter 10 kinetic-zero calculation, rather than an unrelated
second operator that must be invented.

There is a normalization distinction that cannot be skipped.
The one-step matrix has row sum three; $T_4$ has row sum seven.
Using the same shift three gives the attractive identity

$$
(3I-M)^2+(3I-(-I-M))^2=27I,
$$

but $3I-T_4$ sends the Brandt constant vector to $-4\mathbf1$:
it is not a Ward-zero two-step operator. The Ward-correct choice is

$$
H_4=7I-T_4,\qquad
H_4|_{\rm golden}=8I+M.
$$

The corrected pair is therefore

$$
(3I-M)^2+(8I+M)^2=75I+8M,
$$

not $27I$. Testing it on the same 40 candidate vectors gives:

| eight-dimensional realization | minimum slots | minimum energy | next energy |
|---|---|---:|---:|
| explicit fold | $(5,8)$ | 1842092 | 2132072 |
| Coxeter construction | $(5,8)$ | 1658812 | 1972216 |

The selection survives the correction. These are again digit-space
tests of the golden realizations, not an eight-dimensional subspace
of a single 15-dimensional golden sector.

$T_4$ here is the prime-square Hecke operator. The literal
non-backtracking length-two adjacency count on a degree-three graph
subtracts $3I$, not $2I$; the two should not be conflated.

## 7. What is now closed, and what remains

The thesis supplies substantially more than the comparison made in 177:

1. A concrete rank-eight map into the 240 existing root channels.
2. Exact pullbacks of both a proposed momentum kernel and a graph
   square to multiples of the Euclidean digit metric.
3. An explanation of why fifteen-cell scalar averaging loses those modes.
4. An existing two-step origin for the golden spectral exchange, with
   a Ward-corrected square that still selects the original placement.

All positive multiples of the norm retain notebook 176's unique
$(5,8)$ solution among the 40 candidates. No new experimental input
enters these calculations.

The remaining assumptions are now specific. The theory must identify
the digits with this amplitude sector, choose its physical kinetic
kernel and constraints, and impose the six corner values and the two
depth-derived values. Removing those two values leaves the
corner-only counterexample from 177 unchanged. The root identities
also do not derive the interacting scalar term or a continuum limit.

## Verification

The companion script reconstructs all 240 roots, every adjacency entry,
the greedy partition, both Brandt Hecke operators, and the exact
pullback identities. For candidate comparisons it reads the existing
176 placement receipt and the 177 golden matrices; those two notebooks
are prerequisites. No source files or historical receipts are rewritten.

All assertions passed on 2026-09-08. These are exact Sage computations;
new identities should be ported to Lean, but no Lean certification is
claimed. The action and amplitude identifications are explicitly
conditional throughout.

