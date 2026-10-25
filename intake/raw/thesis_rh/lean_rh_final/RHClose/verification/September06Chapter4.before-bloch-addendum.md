# Chapter 4 — The Substrate

> *"The universe is a crystal of extremal 8D Kerr black holes packed on the $E_8$
> lattice. Gravity is the Fuller jitterbug — one continuous motion that compresses
> the high-dimensional bulk down the exceptional cascade $24 \to 16 \to 8 \to 3+1$,
> freezing roots (shear, EM, matter structure) in as the descent proceeds."*
>
> — synthesis statement

---

## 4.0 The question {#sec:ch4-the-question}

What is space made of?

Not "what fields live on space" — the prior question. Before we can ask what the
Standard Model fields are, or why the fine-structure constant takes the value it
does, we have to ask what the **substrate** is: the thing whose excitations are the
fields, whose geometry is the spacetime, whose discrete arithmetic (we will argue
in Chapter 5) is the operator $B_2(167)$.

Most approaches to fundamental physics take spacetime as given — a smooth Lorentzian
manifold on which fields propagate — and ask what fields and what symmetries. The
framework inverts this. It proposes that spacetime is the **frozen floor** of a
dimensional-reduction cascade, the 3+1-dimensional residue of a higher-dimensional
crystalline bulk that gravity has compressed down. The substrate is not spacetime;
spacetime is what the substrate looks like after the compression.

This chapter develops the substrate in five layers, each forced rather than chosen:

1. **The cell.** The fundamental unit is an extremal 8-dimensional Myers-Perry Kerr
   black hole — a rotating black hole in 8D with three equal spins. We will show
   that $d = 8$ is *forced* (it is the unique even dimension where the extremality
   ratio $r_+/a$ is golden), that the three spins are *forced* (the rank of the
   relevant rotation group is 3), and that the three spins are the three QCD colors.

2. **The matter unit.** The cell's matter content is the $E_8$ A₂-triangle plaquette
   — three $E_8$ roots with pairwise inner product $+1$, forming a regular
   tetrahedron of edge $\sqrt{2}$. There are exactly $60480 = Z_A \cdot 7! = 12 \cdot 5040$
   of these in $E_8$ (formalized in `lean/Framework/Substrate/PlaquetteCount.lean`).

3. **The FCC and the jitterbug.** The cell's 3D spatial slice is the FCC
   cuboctahedron — twelve vertices (the kissing number $Z_A = 12$), fourteen faces
   (eight triangles + six squares), twenty-four edges, formalized in
   `lean/Framework/Substrate/FCCCuboctahedron.lean`. The Fuller jitterbug is the
   one-parameter motion that runs the cuboctahedron through the icosahedron (golden
   inflation) on one side and the octahedron (full compression) on the other.

4. **The dimensional tower.** The cells stack $8 \to 16 \to 24$ — the only even
   unimodular lattice dimensions, the only crystallographic-restriction dimensions,
   the string-critical dimensions. The spin and vertex counts of the $d = 8k$ Kerr
   cells produce the framework's foundational integers $\{3, 7, 11\}$ (spins) and
   $\{4, 8, 12\}$ (vertices), formalized in
   `lean/Framework/Cascade/DimensionalTower.lean`.

5. **The arrow.** Gravity is the dimension-reducing force; it runs top-down from
   the 24D Leech (molten, rootless) to the 3+1 FCC (frozen floor), freezing roots
   in as the descent proceeds. The bulk's preferred spin chirality, cast along the
   $[111]$ body diagonal, is simultaneously the ABC stacking sense, the flow of
   time, the gravity/compression axis, and the photon mode — one axis, four readings.

By the end of the chapter we have the geometric substrate; Chapter 5 supplies the
discrete arithmetic operator $B_2(167)$ that lives on its 2D horizon.

### A note on tier discipline

Much of this chapter is *identification-grade*: the framework reads geometric
structures (the cuboctahedron, the jitterbug, the dimensional cascade) as physical
objects (flat spacetime, gravity, the dimensional reduction). The *theorem-grade*
content is the geometric and Lie-theoretic facts (the rank formulas, the kissing
numbers, the $E_8$ root counts), which we have formalized in Lean. We mark each
claim's tier as we go, in the discipline of Appendix C §C.5.

---

## 4.1 The cell — extremal 8D Kerr {#sec:the-cell}

### 4.1.1 Picture first

Imagine a rotating black hole. In our familiar 3+1 dimensions, a rotating black hole
(the Kerr solution) has one spin axis and a characteristic ratio between its horizon
radius $r_+$ and its spin parameter $a$. As you increase the spin, the horizon
shrinks; at the **extremal** limit, the horizon is as small as it can be while still
hiding the singularity — the black hole is "maximally spinning."

Now lift this picture to higher dimensions. In $d$ spacetime dimensions, a rotating
black hole (the Myers-Perry solution) can spin in multiple independent planes
simultaneously. The number of independent spin planes is the rank of the rotation
group $\mathrm{SO}(d-1)$ acting on the spatial sphere. The framework's cell is such
a black hole in $d = 8$ dimensions, spinning **equally in three planes**, at the
**extremal** limit.

The framework's claim *[identification]*: this 8D extremal three-spin Kerr cell is
the fundamental unit of the substrate. The three spin planes are the three QCD
colors; the extremal ratio is golden; the leftover spatial axis is the time
direction.

**Prior art — the universe inside a rotating black hole (Popławski).** That physics
might live inside a black hole, with the rotation axis setting the arrow of time, is a
published precedent. In classical GR a black-hole interior is a regular Einstein-Rosen
bridge with complete geodesics and finite energy $Mc^2$ [@poplawski2010b]; in
Einstein-Cartan-Kibble-Sciama gravity a torsion bounce makes a collapsing star's interior
a new universe that, born from a **rotating** hole, inherits a preferred axis carrying the
Kerr radius $a = M/(mc)$, identified with the cosmic arrow of time [@poplawski2010]. The
convergence with the framework is real on three points — physics-inside-a-Kerr-hole, the
rotation axis as the time arrow (his unidirectional horizon infall ↔ the framework's $[111]$
collective spin), and no initial singularity — but the objects differ: Popławski has *one*
macroscopic $3+1$-dimensional rotating hole that is the whole universe, reached through
wormhole machinery; the framework has a Planck-scale lattice of *8-dimensional* extremal
Kerr cells. A rhyme the framework re-purposes at a different scale and dimension, not a
derivation it inherits — and Popławski explicitly defers the *Kerr* regular-interior to
future work, which is exactly the framework's rotating case. *[identification]*
(The dynamical-bounce vs. ontological-discreteness contrast, and the torsion-baryogenesis
convergence, are developed in Chapter 12 §12.5.1 / §12.8.)

### 4.1.2 The formal anchor — why $d = 8$

The Myers-Perry black hole in $d$ dimensions has rotation group $\mathrm{SO}(d-1)$
acting on the spatial $S^{d-2}$, with rank $\lfloor (d-1)/2 \rfloor$ — this is the
number of independent spin parameters. The extremality condition relates the horizon
radius to the spin:

$$\frac{r_+}{a} = \frac{1}{\sqrt{d-3}} \label{eq:extremality-ratio}$$

for the equal-spin Myers-Perry solution. We ask: for which $d$ is this ratio
**golden** — that is, expressible via the golden ratio $\varphi = (1+\sqrt{5})/2$?

$$\frac{1}{\sqrt{d-3}} = \frac{1}{\sqrt{5}} = \frac{1}{\varphi + 1/\varphi}
\quad \Longleftrightarrow \quad d - 3 = 5 \quad \Longleftrightarrow \quad d = 8
\label{eq:golden-extremality-d8}$$

since $\varphi + 1/\varphi = \sqrt{5}$ exactly. **Only at $d = 8$ is the extremality
ratio the golden $1/\sqrt{5}$.** *[theorem]* (elementary algebra; the golden
identity $\varphi + 1/\varphi = \sqrt{5}$ is classical).

**The comparison across the cascade.** The forcing is sharper than "$d = 8$ works": *only*
$d = 8$ works among the dimensions the framework uses. Writing the extremality discriminant
$D(d) = d - 3$ (so $(r_+/a)^2 = 1/D$), the cascade and its neighbours give
(`lean/Framework/Substrate/KerrExtremalityGolden.lean`):

| $d$ | $D = d-3$ | $r_+/a$ | reading |
|---|---|---|---|
| $5$ | $2$ | $1/\sqrt2$ | the Koide/Hashimoto $\sqrt2$ (8-fold crystallographic frustration, spin-½) — *not* golden |
| $\mathbf{8}$ | $\mathbf{5}$ | $\mathbf{1/\sqrt5}$ | **golden — the physical cell** |
| $16$ | $13$ | $1/\sqrt{13}$ | heterotic two-cell rung — not golden |
| $24$ | $21$ | $1/\sqrt{21}$ | three-generation / Leech rung — not golden |
| $32$ | $29$ | $1/\sqrt{29}$ | the spin-count echo ($15 = n_c\,S$) — not golden |

*Precision (2026-09-05, receipt `11_qm_brandt_arithmetic/sage/114`): the formula $(r_+/a)^2 = 1/(d-3)$ is the
extremal equal-spin Myers–Perry condition for **even** $d$ only, where the $(d-2)/2$ spins give $X = (r^2+a^2)^{(d-2)/2}
- 2Mr$ and extremality forces $a^2 = (d-3)\,r_0^2$. For odd $d$ the horizon function is $(r^2+a^2)^{(d-1)/2} - 2Mr^2$
and extremality gives $a^2 = \tfrac{d-3}{2}\,r_0^2$, so the $d = 5$ row should read $r_+/a = 1$ (not $1/\sqrt2$), $d = 7$
gives $1/\sqrt2$ and $d = 9$ gives $1/\sqrt3$. Every even rung of the cascade — $8, 16, 24, 32$ — is unaffected, and the
statement that $d = 8$ is the unique golden rung stands; the odd-$d$ entries and the Lean file's all-$d$ formula are
to be corrected to the parity-split form.* The golden discriminant $D = 5$ is achieved *uniquely* at $d = 8$ (theorem
`golden_only_at_d8`), and this is the deepest reason the cell is eight-dimensional: $d = 8$ is
the one rung where Kerr extremality coincides with the golden ($H_4$/icosahedral) fold of the
jitterbug ladder (§4.5.1). The two simplest crystallographic-restriction irrationals both
appear in the table — $\sqrt5$ at $d = 8$ (the golden, the 5-fold/matter frustration) and
$\sqrt2$ at $d = 5$ (the Koide $\sqrt q$, the 8-fold frustration, Chapter 11 §11.6.2). The
spin-axis count $(d-2)/2$ runs $\{3, 7, 11, 15\} = \{n_c, b, \beta_0, n_c S\}$ across the rungs
(theorem `spin_axis_tower`), with the $d = 32$ value $15 = n_c \cdot S$ a true *echo* of the
$15$ supersingular curves — an echo, not the cell, precisely because $d = 32$ is not golden.

This is the framework's first forcing: $d = 8$ is selected by the demand that the
cell's extremality be golden, which ties the substrate's geometry to the golden
sector of $B_2(167)$ (the orbit-a eigenvalues $\{1/\varphi, -\varphi\}$, Chapter 5
§5.3.3). The golden ratio enters the framework at the substrate level, through the
extremality of the 8D cell, *before* any arithmetic; it then reappears as the orbit-a
eigenvalues of the Brandt operator and as the lepton mass-tower base $\varphi^n$.

**The finite-spin mechanism — why the spin tower generates the framework constants.**
The Arkani-Hamed-Huang-O'Connell result [@aho2020] (§4.1.9) establishes that the
minimally coupled spinning particle's amplitude exponentiates in the large-spin limit
$S \to \infty$: $(1 + q \cdot a/(2S))^{2S} \to e^{q \cdot a}$, producing the
Newman-Janis complex shift $z \to z + ia$ that generates the Kerr geometry. At the
framework's **finite** spin $S = n_c = 3$, the exponentiation base is $2S = Z_B = 6$
and the leading correction is a Gaussian $e^{-x^2/Z_A}$ at scale $Z_A = 4S = 12$:

$$(1 + x/Z_B)^{Z_B} = e^x \cdot e^{-x^2/Z_A + \ldots}
\label{eq:finite-spin-ahh-correction}$$

This connects the spin tower $\{3, 7, 11, 15\}$ to the framework's central constants:
$Z_B = 2S = 6$ (the AHH exponentiation base = the FCC face-diagonal kissing), $Z_A =
4S = 12$ (the Gaussian correction denominator = the FCC nearest-neighbor kissing), and
the backbone subtraction $\alpha^{-1} = Z_A^2 - S_{16} = 144 - 7 = 137$ (this rung's
cavity minus the next rung's spin count, Chapter 6 §6.2). The kissing number IS the
AHH correction scale: $Z_A = \sigma_1 \cdot n_c = (\text{matter Fano lines}) \times
(\text{gauge Fano lines})$ — the product of the two pieces of the Fano partition
$b = n_c + \sigma_1 = 3 + 4 = 7$ (Chapter 8 §8.5.2). The Bekenstein entropy
coefficient $1/\sigma_1 = 1/4$ (Chapter 12 §12.4.1) is one over the number of
**dimensionally-frustrated spin directions** — the 4 Fano matter lines that would be
spin planes at $d = 16$ but are frozen out at $d = 8$. Entropy counts what is
dimensionally absent. The Minkowski signature (1,3) emerges because the Wick rotation
from the AHH amplitude's (2,2) to the observed (1,3) is controlled by $\det(\text{Block}_1)
= -q = -2$, the isogeny prime with the sign of the incomplete rotation (Chapter 10 §10.3.3).
*[theorem]* for the binomial expansion and the AHH exponentiation; *[identification]* for the
framework readings. (Sage `04_substrate/sage/01_extremality_golden.sage`, `02_ahh_finite_spin.sage`.)

### 4.1.3 Why three spins

At $d = 8$, the rotation group is $\mathrm{SO}(7)$ with rank $\lfloor 7/2 \rfloor = 3$.
So the 8D Myers-Perry cell has exactly **three independent spin planes** — the
maximum number of equal spins consistent with a leftover axis. *[theorem]* (rank of
$\mathrm{SO}(2n+1) = n$; here $\mathrm{SO}(7)$ has rank 3).

This is the framework's second forcing, and the more striking one *[identification]*:
**the three spins are the three QCD colors.** Not by analogy — the three spin planes of the 8D Kerr cell are the three
Miller planes $\{110\}, \{101\}, \{011\}$ of the FCC lattice; these pairwise meet at
$60°$; their normals sum to the $[111]$ body diagonal; and $\cos^2([111], [110]) =
2/3$ is the universal QCD/color projection. The number 3 is not assumed — it is the
spin count of the cell at the forced dimension $d = 8$.

**The GR anchor: $\mathrm{SU}(3)$ from isometry enhancement.** Setting $n = 3$ angular
momenta equal in the Myers-Perry solution enhances the isometry from $U(1)^3$ to
$U(3) = U(1) \times \mathrm{SU}(3)$ (Emparan-Reall 2008 [@emparanreall2008] §4.3;
Gibbons-Lü-Page-Pope 2005 [@gibbons2005]). This is a **GR theorem**, independent of the
framework: the equal-spin condition that forced $d = 8$ in §4.1.2 *also* produces
$\mathrm{SU}(3)$ as the non-abelian part of the isometry group. The framework's reading
"three spins = three colors" is therefore not only an algebraic identification (the
octonion-automorphism stabilizer $\mathrm{Stab}_{G_2}(e_{[111]}) = \mathrm{SU}(3)$,
Chapter 8 §8.1) but a consequence of the cell's own GR symmetry: the isometry
enhancement at equal spins IS the color group. Two independent routes — GR isometry and
octonion algebra — converge on $\mathrm{SU}(3)$. *[theorem]* for the enhancement;
*[identification]* for "= QCD." \label{insight:su3-two-independent-routes}

The leftover axis (the 4th, since $\lfloor 7/2 \rfloor = 3$ spins use 6 of the 7
spatial dimensions, leaving one) is the **time axis** $\mu_4$. The substrate's time
direction is the leftover spatial dimension after the three color-spins are
accounted for — a fact we develop in §4.6.

**The exact spin-axis/time geometry — the two times.** There are in fact *two* candidate
time directions in the cell, and the framework keeps them distinct because the three spins
relate to each one differently (Sage `04_substrate/sage/03_spin_axis_time_geometry.sage`;
Lean `Framework/Substrate/SpinAxisTimeGeometry.lean`). The three rotation $2$-planes are
mutually perpendicular (the coordinate planes of the 3D slice), so they carry *two*
distinguished triples of directions — their normals (the spin axes proper) and their
in-plane face diagonals (the color directions) — and the two triples sit at complementary
angles to the body diagonal:

- **The leftover axis $\mu_4$** is the one spatial direction the three rotation $2$-planes
  do not touch; **every individual spin axis is orthogonal to it** ($\cos = 0$). This is the
  proper / local $(3{+}1)$ time direction.
- **The body diagonal $[111]$** is the sum of the three spin-plane normals. Each
  *individual* spin axis (a rotation-plane normal $e_i$) sits at the **magic angle**
  $\arccos(1/\sqrt3) = 54.74°$ to it ($\cos^2 = 1/3$; theorem `magic_angle_cos_sq`), while
  the *in-plane color/face-diagonal* directions $[110], [101], [011]$ sit at $\cos^2 = 2/3$
  (theorem `color_time_cos_sq_two_thirds`; the $1/3$ and $2/3$ are complementary because a
  face diagonal is the sum of two spin-axis normals). The **collective spin** — the vector
  sum of the three spin axes — is **exactly parallel** to $[111]$ ($e_1 + e_2 + e_3 = [111]$,
  theorem `collective_spin_eq_time`) and orthogonal to $\mu_4$.

So the slogan "the spin axis aligns with, or is orthogonal to, time" is literally true once
the two times are separated: each individual spin axis is orthogonal to $\mu_4$ and at the
magic angle to $[111]$; the collective spin is parallel to $[111]$ and orthogonal to $\mu_4$.
Projected perpendicular to $[111]$, the three spin axes fall at azimuths $30°, 150°, 270°$ —
spacing exactly $120° = 2\pi/3$. That $2\pi/3$ spacing is the spin-imposed $C_3$ ordering of
the three colors around $[111]$; it reappears in Chapter 11 (§11.6.1) as the Sakaguchi phase
lag whose *sign* is the arrow of time — the chirality, not the synchronization, carries the
arrow (Kuramoto synchronization on the symmetrized graph is time-reversal symmetric,
$\Omega = 0$; the directed asymmetry $\|B - B^\top\| = 3.16$ of $B_2(167)$ is what supplies
the arrow, §4.6.2). The substrate carries two time directions — $\mu_4$ (proper/local time,
orthogonal to every spin) and $[111]$ (the collective-spin / color-chiral time, around which
the arrow rotates) — and the magic angle $\cos^2 = 1/3$ is exactly what ties each individual
color-spin to the chiral-time axis. *[identification]* for the time readings; *[theorem]* for
the angle and parallelism facts.

**The $120°$ contact angle.** The three color directions meet at $60°$ in the full 3D lattice
(the angle between cube face diagonals; theorem `color_pairwise_cos_half`, $\cos = 1/2$), but
*viewed along $[111]$* — projected onto the plane perpendicular to the time axis — they meet at
exactly $120° = \arccos(-1/2)$ (theorem `projected_color_cos_neg_half`: the projected color
vectors have $\cos = -1/2$). This is not approximate; it is exact. Three objects at $120°$ fit
exactly $360°/120° = 3$ around a common junction — the substrate's tightest reading of *why
three colors*: read each spin's equatorial (ergosphere) bulge as one of the objects meeting at
a junction, and the $120°$ projected contact angle admits exactly three. The same $120°$ then
forces *three spatial dimensions*: three objects at $120°$ define a 2D arrangement, and
continuing the packing requires stacking perpendicular to the junction plane — along $[111]$,
the ABC-chiral time axis — giving $3+1$. **Open problem:** whether the extremal-Kerr ergosphere geometry
*forces* the $120°$ junction from the metric (rather than reading it off the established FCC
projection) is not yet computed; if it holds, the Standard Model's two independent "threes" —
three colors and three spatial dimensions — would be one angle in one metric. *[theorem]* for
the $120°$ projection; *[identification, open]* for the Kerr-ergosphere origin.

**The four load-bearing directions, and color-neutrality as time-alignment.** The kinematic
structure of the substrate is four Miller directions of one FCC crystal — three color planes
plus the time axis:

| direction | Miller | role |
|---|---|---|
| $[110]$ | face diagonal | color R (close-packed $xy$ plane) |
| $[101]$ | face diagonal | color G (close-packed $xz$ plane) |
| $[011]$ | face diagonal | color B (close-packed $yz$ plane) |
| $[111]$ | body diagonal | time (ABC-stacking chirality) |

The three colors *sum to twice the time direction*: $[110] + [101] + [011] = (2,2,2) = 2\,[111]$
(theorem `color_sum_eq_two_time`). So **color-neutrality is alignment with the time axis**: only
color-neutral combinations point along $[111]$, and only $[111]$-aligned excitations carry the
full ABC chirality that constitutes forward-in-time propagation. A single colored excitation is
not $[111]$-aligned and so cannot propagate as a free forward-in-time state; only the
color-singlet does — **confinement stated as pure geometry** (developed dynamically in
Chapter 9, and via the $6\pi$ color braid in §4.6.3). *[theorem]* for the vector identity;
*[identification]* for the confinement reading.

The spin/vertex relationship $\text{vertices} = \text{spins} + 1$ at each cascade
rung (the spins use $2 \times \text{rank}$ dimensions, leaving one leftover axis)
is formalized in `lean/Framework/Cascade/DimensionalTower.lean`'s
`vertex_eq_spin_plus_one` theorem.

### 4.1.3b The cell is grown, not given — the cascade builds the rotation planes {#sec:cell-grown-cascade}

The 8D Kerr cell with its 15 supersingular modes (Chapter 5 §5.2) is not a static
object that springs into existence at $p = 167$. The golden-$\varphi$ cascade (Chapter 5
§5.4.4b, receipt `160`) reveals that **the cell's rotation-plane structure is built
triangularly through a sequence of golden-φ primes**, each rung adding one SO($k$) shell
of independent rotation planes until the $\mathbb{CP}^3$ base of the ambient $\mathbb C^4$ fills at $p = 167$.

The triangular numbers $T_k = k(k+1)/2$ count the independent rotation 2-planes in
$(k+1)$-dimensional space — the dimension of $\mathfrak{so}(k+1)$. The cascade dimensions
ARE these rotation-plane counts:

| rung | $p$ | dim $B_2(p)$ | $= T_k = \dim\mathfrak{so}(k{+}1)$ | step | structural content |
|---|---|---|---|---|---|
| 1 | $23 = H(263)$ | $3 = T_2$ | $\mathfrak{so}(3)$ | — | the 3 color-spin planes (the seed) |
| 2 | $67$ | $6 = T_3$ | $\mathfrak{so}(4)$ | $+3 = n_c$ | adds the Lorentzian boost planes |
| 3 | $107 = n_e$ | $10 = T_4$ | $\mathfrak{so}(5)$ | $+4 = \sigma_1$ | adds the BPT orbit planes |
| 4 | **$167 = p_\alpha$** | **$15 = T_5$** | **$\mathfrak{so}(6) \cong \mathfrak{su}(4)$** | $+5 = S$ | **completes the $\mathfrak{su}(4)$ adjoint** |

The step sizes after the seed are $\{n_c, \sigma_1, S\} = \{3, 4, 5\}$ — **the Pythagorean
triple**, one leg per rung. The cell's rotation-plane content is assembled from the
$(3,4,5)$ triangle through the cascade. The final rung's $T_5 = 15 = \dim\mathrm{SU}(4)_{\text{adj}}$
is the $\mathbb{CP}^3$ base of the Hopf fibration $S^1 \to S^7 \to \mathbb{CP}^3$ of the ambient $\mathbb C^4$ — the
full $\mathbb{CP}^3$ mode count (not a horizon count: the $d = 8$ horizon is $S^6$, §4.1.4c). The cascade terminates HERE because $\mathrm{SO}(6) \cong \mathrm{SU}(4)$
is the cell's isometry group; the next triangular number $T_6 = 21$ would be $\mathrm{SO}(7)$,
which is the ambient rotation group of the 8D cell, not a horizon mode — and no golden-φ
prime has dim 21.

**The invariant core $\{3, \varphi, -1/\varphi\}$** (Eisenstein + golden pair) embeds
EXACTLY into every rung — verified to $\Delta < 10^{-6}$ at every pair (receipt `160`).
The three color-spin planes at $p = 23$ are literally INSIDE the 15-mode spectrum at
$p = 167$. Each rung inherits the full eigenvalue content of all lower rungs and adds
new eigenvalues in the gaps. The golden eigenvalue at 167 is not invented there — it is
**carried from $p = 23$**, the smallest prime whose Brandt module supports the golden
pair.

**The $a_5$ ramification collapse — 167 is unique in the cascade (2026-06-22).** The
golden eigenform's Hecke eigenvalue $a_\ell(f)$ at the ramified prime $\ell = 5$ (the
discriminant of $T^2 + T - 1$) measures how the pentagonal frustration acts on the
chirality carrier. At every golden-cascade prime, both golden eigenvectors of $T_2$ are
also eigenvectors of $T_5$ (Hecke commutativity), and $T_5$'s eigenvalue on the golden
eigenspace is the $a_5$ of the golden newform. Computing $a_5$ on both golden
eigenvectors at each cascade rung
(`experiments/sage/ch14_number_theory/256_hecke_a5_collapse.sage`):

| rung | $p$ | $a_5$ on golden eigenvectors | collapsed? |
|---|---|---|---|
| 1 | $23$ (seed) | $\{1/\varphi^2,\, -\varphi^2\} = \{0.382,\, -2.618\}$ | no — irrational ($\in \mathbb{Q}(\sqrt{5}) \setminus \mathbb{Q}$) |
| 2 | $67$ (spacetime) | $\{2+\varphi^2,\, 2-1/\varphi^2\} = \{4.618,\, 1.382\}$ | no — irrational |
| 3 | $107 = n_e$ (electron depth) | $\{-\varphi^2,\, -1/\varphi^2\} = \{-2.618,\, -0.382\}$ | no — irrational |
| 4 | **$167$ (vacuum)** | **$\{-1,\, -1\}$** | **YES — both collapse to $-1 \in \mathbb{Z}$** |

**$p = 167$ is the unique cascade prime where $a_5$ collapses to a rational integer on
BOTH golden eigenvectors.** At every other rung, $a_5$ remains irrational (a
$\varphi$-power), carrying the golden-ratio information through the cascade. Only at the
vacuum does the pentagonal Frobenius force both values to the same integer $-1$. (A
caveat: $p = 199$ also has rational $a_5 = 3$, but there the golden component is a
*rational newform* — all Hecke eigenvalues in $\mathbb{Q}$, a CM-like phenomenon. Among
golden primes with genuinely irrational coefficient field $\mathbb{Q}(\sqrt{5})$, $p = 167$
is unique for $a_5$ collapse; receipt `258`.)

The mechanism is Yin's (arXiv:2605.25917, §2): $5$ ramifies in $\mathbb{Q}(\sqrt{5})$
(discriminant $= 5 = S$), so the Frobenius at $\ell = 5$ acts as a scalar on the
coefficient field, forcing $a_5 \in \mathbb{Z}$. The same ramification collapse that
drives Yin's proof of Sylvester's conjecture at $\mathbb{Q}(\sqrt{-3})$ operates here at
$\mathbb{Q}(\sqrt{5})$, and the specific collapsed value $a_5 = -1$ is the
**crystallographic closure** — the algebraic statement that the 5-fold
(pentagonal/icosahedral) symmetry has been fully absorbed at the vacuum level. The
pentagon can't tile; the $a_5 = -1$ records that the golden sector has been
arithmetically locked at $p = 167$, so that the remaining physics runs on the
crystallographic $\{2, 3, 4, 6\}$-fold symmetries of the FCC.

This connects to the Gram defects of the two CM cells (§5.2.3): the $j = 0$ Eisenstein
defect (12 $= Z_A$ minimal vectors, hexagonal) and the $j = 1728$ Gaussian defect
(4 $= \sigma_1$ minimal vectors, square) are the crystallographic geometries that SURVIVE
after the pentagonal direction collapses. The Gram matrix's minimal-vector counts
$\{Z_A, \sigma_1\} = \{12, 4\}$ are the local geometry the Ricci flow sees, and the $a_5$
collapse means the pentagonal direction has become a scalar ($-1$, the sign flip of the
crystallographic restriction) rather than a direction ($\varphi$, the quasicrystal
inflation). *[computation]* for the $a_5$ values at each rung; *[identification]* for the
crystallographic-closure reading. The same $a_5 = -1$ is receipt `159`'s first
$\varphi$-closure prime; the new result is the **uniqueness within the cascade**.

**The cascade Krein signatures walk the Pythagorean squares (2026-06-25).** The eigenvalue
signature $(n_+, n_-)$ of $B_2(p)$ at each cascade prime
(`experiments/sage/ch12_cosmology/krein_full_cascade.sage`):

| cascade prime | $H(p)$ | $(n_+, n_-)$ | index | $n_+ \times n_-$ | product ID |
|---|---|---|---|---|---|
| $23$ (seed) | $3$ | $(2, 1)$ | $+1$ | $2$ | $\sigma_1^{(b)}$ |
| $67$ (spacetime) | $6$ | $(3, 3)$ | $0$ | $9$ | $n_c^2 = h^\vee(F_4)$ |
| $107 = n_e$ (electron depth) | $10$ | $(5, 5)$ | $0$ | $25$ | $S^2$ |
| $167$ (vacuum) | $15$ | $(8, 7)$ | $+1$ | $56$ | $\dim(E_7\,\text{fund})$ |

The Krein products are $\{2, 9, 25, 56\}$ — the first three are **perfect squares of the
Pythagorean triple**: $\sigma_1^{(b)}$, $n_c^2$, $S^2$. The cascade walks through the
$(3, 4, 5)$ triple at the Krein product level: seed $\to n_c^2 \to S^2 \to$ vacuum. The
middle two primes ($67, 107$) have Krein index **zero** — they are spectrally balanced,
carrying no net time direction. Time exists only at the cascade endpoints: the seed ($+1$)
and the vacuum ($+1$). The spacetime prime 67 is literally **timeless** in the Krein sense.

**The seven-prime Hecke trace chord gives $\dim(G_2)$.** Summing $\operatorname{Tr}(T_2
\big|_{W=\pm 1})$ across ALL seven framework primes $\{23, 67, 107, 167, 197, 263, 349\}$:

$$\sum_{p \in \text{all 7}} \operatorname{Tr}(T_2\big|_{W=+1,\,p}) = 42 = n_c \cdot \dim(G_2)
= \dim(\text{BrandtModule}(167, 2))$$

$$\sum_{p \in \text{all 7}} \operatorname{Tr}(T_2\big|_{W=-1,\,p}) = -28 = -\sigma_1 \cdot b
= -\dim(\mathrm{SO}(8))$$

$$42 + (-28) = 14 = \dim(G_2) = \operatorname{genus}(X_0(167))$$

**The gauge group dimension emerges from the full seven-prime tower** — not from 167 alone.
The time-symmetric content (42) minus the time-antisymmetric content (28) across the entire
cascade + particle tower gives the $G_2$ adjoint dimension. *[computation]*

**The Hartnoll-Yang primon gas grows through the cascade.** Theorem 1.6.K (Chapter 5
§5.5.5) identifies $B_2(167)$'s Ihara zeta with the HY conformal primon gas. The cascade
shows this gas is not a 15-mode object that appears at 167 — it BUILDS from a 3-mode gas
at $p = 23$ through the golden-eigenvalue inheritance. At each rung, new oscillator modes
enter the gas, and the golden pair carries the chirality structure forward. The root numbers
(receipt `159`: $\varepsilon = -1$ for the golden pair, $\varepsilon = +1$ for all 12 wild
forms) give the gas its thermodynamic structure: the golden sector contributes zero at $s=1$
(rank 1, forced vanishing — these are the MATTER modes, the trapped states), while the wild
sector contributes bounded nonzero $L(f,1) = 0.8827$ (these are the BINDING modes, the
photon-coupling constants).

**The cosmohedron correspondence.** The cosmohedron of Ardila-Mantilla and Arkani-Hamed
(2025) — the polytope on the $(n+2)$-gon built by chiseling the associahedron — encodes
Myers-Perry dimensional folding. Its Catalan numbers at cascade dimensions (receipt `137`)
land on framework constants: $C_3 = 5 = S$ (pentagon triangulations = the coplanar count),
$C_4 = 14 = \dim G_2 = \text{genus}(X_0(167))$, $C_7 = 429 = n_c \cdot 143$ (the photon
closure count). The cosmohedron's face lattice IS the cascade's figurate structure — the same
folding/unfolding that the jitterbug performs geometrically (§4.3.2), the associahedron
performs combinatorially, and the Brandt dimensions perform spectrally. Three representations
of one growth process.

**After 167: the pentagonal excess IS the matter spectrum.** The cascade transitions from
triangular to generalized pentagonal at $p = 167$ (§5.4.4b). Post-167 golden-φ primes have
dims $\{17, 22, 33, 39, 42, 57, \ldots\}$ — all BEYOND $T_5 = 15$. The extra modes beyond
the $\mathrm{SU}(4)$ adjoint count are what OVERFLOWS the $\mathbb{CP}^3$ horizon — they
don't fit in the crystalline ground state. **Those excess modes ARE the particle spectrum.**
The vacuum fills the CP³ (15 modes, triangular, crystalline stacking). Particles are the
eigenvalues that don't fit in the $\mathrm{SU}(4)$ adjoint — the pentagonal surplus, the
quasicrystal defects. This is the spectral face of "light is what closes, mass is what
doesn't" (§4.3.4): the 15 closing modes are the vacuum; the surplus modes are matter.

**Bekenstein's spectrum vs the cascade's spectrum.** Bekenstein (1974) proposed discrete
Kerr mass spectrum $M_n = m_{\mathrm{Pl}}\sqrt{n}$; Chapter 4 §4.1.9 showed no framework
particle sits on it (mass-squared ratios are transcendental $\varphi^{\text{rational}}$).
The cascade provides a DIFFERENT discrete spectrum — triangular, not square-root:
$T_k = 1 + 2 + \cdots + k$, cumulative stacking of rotation planes. The cell doesn't have
$\sqrt{n}$ area levels; it has $T_k$ mode-acquisition levels. The cascade quantization IS
the framework's replacement for Bekenstein's area quantization, and it terminates at
$T_5 = 15$ (the CP³ fills) rather than continuing to $T_\infty$. *[computation]* for the
cascade dims (receipt `160`); *[identification]* for the SO($k$)/rotation-plane, HY,
cosmohedron, and Bekenstein readings.

**The framework constants weave through every rung.** Each cascade rung carries its own
walk counts, cavity number, and determinant — and the framework's vocabulary appears at
EVERY rung, not only at 167 (Sage `ch04_substrate/cascade_rung_walk_counts.sage`):

| | $p = 23$ (seed) | $p = 67$ (spacetime) | $p = 107$ (electron) | $p = 167$ (vacuum) |
|---|---|---|---|---|
| dim | $3 = T_2$ | $6 = T_3$ | $10 = T_4$ | $15 = T_5$ |
| $\sigma_1$ | $2 = \sigma_1^{(b)}$ | $1$ | $1$ | $4 = \sigma_1$ |
| $\sigma_2$ | $12 = Z_A$ | $23 = H(263)$ | $33$ | $50 = \sigma_2$ |
| $\sigma_3$ | $23 = p$ | $13 = N_+$ | $13 = N_+$ | $34 = \sigma_3$ |
| $\det$ | $-3 = -n_c$ | $-6 = -Z_B$ | $-24 = -2Z_A$ | $-27 = -n_c^3$ |
| $N_{B_6}$ | $131$ | $127 = 2^b - 1$ | $113$ | $144 = Z_A^2$ |
| $N_{B_6} - 11$ | $120 = |2I|$ | $116$ | $102 = \beta_1$ | $133 = \dim E_7$ |
| $\sigma_4 - 5$ | $83 = b^2 + \sigma_3$ | $146$ | $180$ | $273 = m_\pi/m_e$ |

The golden primes weave through: the seed's $\sigma_3 = 23 = p$ itself (the 3-walk count IS
the prime); the seed's $\sigma_2 + 47 = 59$ (the Monster binding prime, $a_{59}(E_{197}) = 0$);
the spacetime rung's $\sigma_2 = 23 = H(263)$ (the muon class number IS the 2-walk at
$p = 67$); the electron-depth prime's $\sigma_3 = 13 = N_+$ (the Atkin-Lehner bosonic count); the
electron-depth prime's $N_{B_6} - 11 = 102 = \beta_1$ (the QCD two-loop coefficient). The
determinants trace the coordination: $\{-n_c, -Z_B, -2Z_A, -n_c^3\}$ — color, interface,
doubled kissing, color cubed. The cavity $N_{B_6}$ only locks at $Z_A^2 = 144$ at the vacuum
rung — earlier rungs have different cavities, and the proton/pion backbones ($\sigma_3 \cdot 54$
and $\sigma_4 - 5$) match PDG only at $p = 167$. **The hadrons are vacuum excitations; the
cascade rungs below 167 are the structure the vacuum is built FROM.** *[computation]*

**Quarks see lower rungs.** A quark confined to one Miller plane (Chapter 7 §7.7.1) has the
in-plane bridge formula $2\sigma_1^2 = 32$ at the vacuum level. At the cascade seed $p = 23$:
$2\sigma_1(23)^2 = 2 \cdot 4 = 8 = \operatorname{rank}(E_8)$. At the spacetime rung $p = 67$:
$2\sigma_1(67)^2 = 2$. The quark's single-plane constraint might be the quark accessing a
LOWER cascade rung rather than the full vacuum — seeing 3 or 6 rotation planes rather than
all 15. A baryon (three quarks closing the $6\pi$ braid, §4.6.3) accesses the full $p = 167$
walk-count structure; a single quark accesses only its color-plane's rung. **Open Problem
\ref{open:quark-cascade-rung}**: derive which cascade rung each quark flavor sees from
the confinement mechanism. *[identification]*

**Leptons orbit the cascade without landing.** The lepton levels $\{197, 263, 349\}$ do NOT
have the golden eigenvalue $\varphi$ — the orbit-a polynomial $T^2 + T - 1$ does NOT divide
their charpolys (Sage-verified, remainder nonzero at all three). They are not on the cascade.
They ORBIT it — the toroidal closure of §4.6.3 ("the electron is a defective photon with
toroidal topology") is the Möbius picture: the lepton wraps around the golden closure it
cannot reach. The charpoly remainder GROWS with mass (Chapter 7 §7.3.1: electron $\sim 100$,
muon $\sim 400$, tau $\sim 60000$). **Mass IS the winding displacement from golden closure** —
the heavier the lepton, the further its orbit from the cascade's golden core.
*[computation]* for the remainders; *[identification]* for the Möbius/winding reading.

### 4.1.4 The cell's other forced properties

For completeness, we record the cell's further geometric properties
(Sage `04_substrate/sage/04_cell_properties.sage`;
Lean `Framework/Substrate/CP3LaplaceSpectrum.lean`, `SU4BranchingU3.lean`):

- **Horizon topology, and the ambient $S^7$** *(relabelled 2026-09-05, §4.1.4c)*. At $d = 8$ the horizon is
  six-dimensional, topologically $S^6$, with isometry $\mathrm U(3)$ at equal spins. The squashed $S^7$ with Hopf
  fibration $S^1 \to S^7 \to \mathbb{CP}^3$ and isometry group $\mathrm{SU}(4)$ is the unit sphere of the cell's ambient
  $\mathbb R^8 = \mathbb C^4$, the $E_8$ space (§4.1.8) — not the horizon; $\dim \mathrm{SU}(4) = 15$.
  The 15 here is the same 15 as the supersingular curve count at level 167 — the
  $\mathrm{SU}(4) \cong \mathrm{SO}(6)$ adjoint dimension and the CP³ Laplace first
  non-trivial mode (Chapter 5 §5.2.4). This is the bridge between the cell's
  continuous ambient geometry and the discrete Brandt spectrum. Under the equal-spin
  isometry enhancement $U(1)^3 \to U(3) \subset \mathrm{SU}(4)$ (§4.1.3), the adjoint
  15 branches as $1 + 8 + 3 + \bar 3 = 1 + 14$ — the singlet is the photon, and the
  non-singlet 14 = $\dim(G_2) = \operatorname{genus}(X_0(167))$ is the cuspidal space
  (Chapter 5 §5.2.4, Sage-verified via Weyl branching). The genus identity is
  representation theory of the cell's own isometry.

- **Ricci-flatness.** The metric is Ricci-flat to $1.2 \times 10^{-7}$ in the
  framework's numerical check, with a deliberate control test: a broken metric gives
  $0.83$. The control validates that the check detects curvature; the cell is a
  genuine vacuum solution. *[computation]*

- **Horizon shadow.** $\xi/a = 6/5 = Z_B / S$ (the backbone geometry), validated
  against the exact Kerr critical impact parameter $b_c = 2M$ in the appropriate
  limit. *[computation]*

- **Kerr/CFT of the cell (2026-09-05; receipt `11_qm_brandt_arithmetic/sage/114`, Lu–Mei–Pope 2008).** The
  extremal Kerr horizon carries one Virasoro algebra per rotation plane (Guica–Hartman–Song–Strominger; Lu–Mei–Pope
  in diverse dimensions). Computed from the cell's own metric, flat space, three equal spins: the extremal horizon
  sits at $r_0/a = 1/\sqrt5$ (the golden extremality of §4.1.2 reproduced from $X(r) = (r^2+a^2)^3 - 2Mr$), the
  Frolov–Thorne temperature of each plane's CFT is $T_i = 3\sqrt5/(2\pi)$ — the golden field's $\sqrt5 = \varphi +
  1/\varphi$ again, against $1/(2\pi)$ for four-dimensional Kerr — and the Cardy relation $S_{BH} = \tfrac{\pi^2}{3}
  c_i T_i$ gives the central charge per plane $c_i = \tfrac45\,J_i$. The same computation returns $c = 12J$ in four
  dimensions and $c = 6J$ in five, the latter matching Lu–Mei–Pope's explicit eq. 3.13, so the calibration is exact;
  the table across $d = 4, \ldots, 9$ (equal spins) is $c_i/J_i = 12, 6, 2, 2, \tfrac45, 1$. Two things follow. The
  Chapter 12 §12.1.3 statement "$c_L = 12J/\hbar = 12 = Z_A$ at $J = \hbar$" is the four-dimensional formula; the
  cell's own charge is $\tfrac45 J_i$ per plane, and $c_i = 12 = Z_A$ holds exactly when each plane carries $J_i = 15
  = H(167)$, the supersingular count and the dimension of the cell's horizon isometry above — an observation, not a
  derivation, recorded as such. *[computation on the cited Cardy relation, which Lu–Mei–Pope verify explicitly for
  $d \le 7$ and which is the standard Kerr/CFT assumption at $d = 8$; identification for the $J_i = 15$ reading]*
  Derivation, calibration, and the three closed forms $S_{\mathrm{BH}} = 2\pi J_i (r_0/a)$, $2\pi T_i = n_s (a/r_0)$,
  $c_i = 12 J_i (r_0/a)^2/n_s$ (receipt 115, exact $d \le 16$): §4.1.4d.

These are the cell's "fingerprints" — the geometric properties that distinguish the
8D extremal three-spin Kerr from any other black hole solution. The framework's
reading is that the substrate is built from copies of this specific cell, packed on
the $E_8$ lattice.

### 4.1.4c The parity of $d$ — singularity structure, the leftover axis, and one open inconsistency {#sec:parity-of-d}

*Added 2026-08-29. Receipts: `04_substrate/sage/60_design_strength_gegenbauer_index_krein_signature.sage`,
`05_brandt_hamiltonian/sage/20_brandt_dimension_parity_mod24.sage`, with raw output under the
respective `_out/`. This subsection records verified results and flags one internal
inconsistency; it does not revise any prior claim.*

**The singularity structure of the Myers-Perry family depends only on the parity of $d$.**
Emparan and Reall [@emparanreall2008] state it directly: for **even** $d$ with all spin
parameters non-vanishing, the solution carries a curvature singularity where $F = 0$, which is
the boundary of a $(d-2)$-ball at $r = 0$ — the higher-dimensional generalisation of the Kerr
ring. For **odd** $d$ with all $a_i \neq 0$, *there is no curvature singularity at any*
$r^2 \geq 0$. If one $a_i = 0$ then $r = 0$ itself is singular; if more than one vanishes,
likewise. The singularity is therefore not a multiplicity — there is one, of growing dimension
$S^{d-3}$ — and it is precisely what appears when rotation fails to fill the spatial directions:

| $d$ | singularity $S^{d-3}$ |
|---|---|
| $4$ | $S^1$ — the Kerr ring |
| $8$ | $S^5$ |
| $16$ | $S^{13}$ |
| $24$ | $S^{21}$ |

*[theorem]* (cited: [@emparanreall2008], quoting [@myersperry1986]). Two caveats belong with
it: the extension to $r^2 < 0$ does contain singularities, and odd-$d$ solutions with negative
$\mu$ carry naked closed causal curves.

**The leftover axis obeys the same parity.** With $S = \lfloor (d-1)/2 \rfloor$ rotation planes
consuming $2S$ of the $d-1$ spatial directions, the leftover count is
$$(d-1) - 2\left\lfloor \tfrac{d-1}{2} \right\rfloor = \begin{cases} 1 & d \text{ even} \\ 0 & d \text{ odd}\end{cases}$$
*[theorem]* (arithmetic). §4.1.3 identifies that leftover direction as the proper time axis
$\mu_4$. So at even $d$ the cell has one time direction and an $S^{d-3}$ singularity; at odd $d$
it has neither. The cascade rungs $d = 8k$ are all even, so every rung carries exactly one time
axis. **What is *not* established** is that these two parity facts share a mechanism: the
singularity result follows from where $F$ and $\Pi$ vanish in the metric, the leftover count from
dimension bookkeeping. They agree on parity; no common cause has been shown. *[identification]*
for any reading that links them.

#### A naming inconsistency — the "$S^7$ horizon" — resolved 2026-09-05 {#sec:s7-horizon-mislabel}
*(The relabelling this subsection asks for was applied on 2026-09-05 to §4.1.3b, §4.1.4, §4.1.7, the §4.8 bridge paragraph,
Chapter 3 §3.7 and Chapter 5 §5.2.4–§5.2.5; the reasoning below is kept as the record of why.)*

The parity result above can only be applied once the cell's dimension is unambiguous, and two
statements in the thesis, read literally, describe black holes of different dimension.

- §4.1.2 and §4.1.3 (and Chapter 3 §3.7) fix $d = 8$ **spacetime** dimensions: the rotation group
  is $\mathrm{SO}(7)$, rank $3$, giving $S = n_c = 3$ spin planes, extremality
  $r_+/a = 1/\sqrt{d-3} = 1/\sqrt5$, and the equal-spin enhancement $U(1)^3 \to U(3)$. This is
  the reading that makes three spins the three colours.
- §4.1.4 (and Chapter 3 §3.7) state the horizon is a squashed $S^7$ with Hopf fibration
  $S^1 \to S^7 \to \mathbb{CP}^3$, isometry $\mathrm{SU}(4)$, dimension $15$.

A $d$-dimensional black hole has a $(d-2)$-dimensional horizon. At $d = 8$ that is
six-dimensional, topologically $S^6$; $S^7$ is seven-dimensional. The squashed
$S^7 \to \mathbb{CP}^3$ horizon with $U(4)$ isometry is the equal-spin Myers-Perry horizon at
$d = 9$ (odd $d = 2N+1$ with $N = 4$ gives horizon $S^{2N-1} = S^7$), which would mean four
rotation planes rather than three. Taken at face value the two statements are not compatible.
They are, however, resolved by the chapter's own definitions rather than by a choice between
them.

**What is already fixed, and is not in question.** §4.1.3 settles the decomposition: with
$\lfloor 7/2 \rfloor = 3$ spins consuming $6$ of the $7$ spatial dimensions, $d = 8$ reads as
$$8 = \underbrace{6}_{\text{three rotation 2-planes}} + \underbrace{2}_{\text{two times}},$$
the two time directions being $\mu_4$ (proper/local time — the leftover spatial direction, to
which every individual spin axis is orthogonal) and $[111]$ (the collective-spin / colour-chiral
time, to which each spin axis sits at the magic angle $\arccos(1/\sqrt3)$, and around which the
arrow rotates). The $d = 8$ spacetime convention, the rank-$3$ rotation group $\mathrm{SO}(7)$,
$S = n_c = 3$, and $r_+/a = 1/\sqrt{d-3} = 1/\sqrt5$ all stand. *[theorem]* for the angle and
parallelism facts; *[identification]* for the two time readings (§4.1.3).

**The open item is narrower than the dimension of the cell — it is the word "horizon."** The
$S^7 \to \mathbb{CP}^3$ structure cannot be the $d = 8$ horizon, which is six-dimensional. §4.1.8
gives the reading that fits: "the 8D Kerr cell is $\mathbb{C}^4$; its Hopf fibration
$S^1 \to S^7 \to \mathbb{CP}^3$ gives six observable real dimensions and the $S^1$ fibre over
$[111]$ as time" — i.e. $S^7$ is the unit sphere of $\mathbb{R}^8 = \mathbb{C}^4$, the $E_8$
ambient space, and $\mathbb{CP}^3$ carries the six observable dimensions, matching the $6$ of the
$6+2$ split. Under that reading nothing substantive changes: the $\mathrm{SU}(4)$ branching
$15 \to 1 + 14$ is representation theory of $\mathbb{C}^4$, not horizon topology, and survives
intact. What needs correcting is only the labelling in §4.1.4 and Chapter 3 §3.7, where $S^7$ is
called the horizon.

**The consequence for the parity result.** Because $d = 8$ is even and stands, the cell sits on
the singular side of the parity split: one leftover axis, and an $S^5$ curvature singularity at
$r = 0$ in the continuum solution. §12.1.6's position — that the framework removes the singularity
*ontologically*, a finite discrete substrate having no $r = 0$ — is therefore doing real work
here and is not made redundant by the geometry. The odd-$d$ branch, where the singularity is
absent for metric rather than substrate reasons, is **not** the framework's cell. Recorded so
that the odd-$d$ smoothness result above is not mistakenly read as applying to it.
*[resolved 2026-09-05]* `open:s7-horizon-mislabel-ch4-ch3` — relabelling applied throughout.

#### Verified: spherical design strength at the cascade rungs

Venkov's theorem (1984) states that for an extremal even unimodular lattice of dimension $n$, the
minimal vectors form a spherical $t$-design with $t = 11$ if $n \equiv 0$, $t = 7$ if
$n \equiv 8$, and $t = 3$ if $n \equiv 16 \pmod{24}$. **The complete set of attainable design
strengths is therefore $\{3, 7, 11\} = \{n_c, b, \beta_0\}$ — the spin tower of §4.4.2.** Venkov
is not currently cited in the thesis; the $E_8$ $7$-design enters only via Bannai-Sloane.

Design strength was measured rather than assumed, by building each lattice's minimal vectors and
computing the normalised Gegenbauer sums
$N_k = \sum_{x,y \in X} C_k^{(\lambda)}(\langle x,y\rangle) / (|X|^2 C_k^{(\lambda)}(1))$ with
$\lambda = (n-2)/2$, which vanish exactly on the $k$-design condition *[computation]*:

| lattice | $n$ | $n \bmod 24$ | $|X|$ | measured $t$ | first failure | Venkov | match |
|---|---|---|---|---|---|---|---|
| $E_8$ | $8$ | $8$ | $240$ | $\mathbf{7}$ | $N_8 = 3/143$ | $7$ | yes |
| $E_8 \oplus E_8$ | $16$ | $16$ | $480$ | $\mathbf{3}$ | $N_4 = 1/85$ | $3$ | yes |
| $D_{16}^+$ | $16$ | $16$ | $480$ | $\mathbf{3}$ | $N_4 = 1/85$ | $3$ | yes |
| Leech | $24$ | $0$ | $196560$ | $\mathbf{11}$ | $N_{12} = 19/747968$ | $11$ | yes |

Two internal checks confirm the measurement rather than merely agreeing with it. First, $E_8$
fails at $k = 8$ but passes again at $k = 10$ ($N_{10} = 0$) — forced, because the $E_8$
Weyl-invariant degrees are $2, 8, 12, 14, 18, 20, 24, 30$: the first harmonic invariant is at
degree $8 = \operatorname{rank}(E_8)$ and there is none at degree $10$. This is the measured form
of the framework's standing claim that isotropy holds through degree $7 = b$ with first
anisotropy at $8$. Second, $E_8 \oplus E_8$ and $D_{16}^+$ return identical profiles — they are
Milnor's isospectral pair. The Leech construction (from the extended Golay code) self-validates
at $|X| = 196560$.

#### The golden operator on the cascade (2026-09-04)

Design strength does not distinguish $E_8 \oplus E_8$ from $D_{16}^+$, and neither does the theta
series — that is what isospectral means, though the two are of course trivially non-isometric by their
root systems. This subsection constructs the operator that produces the Elser-Sloane fold at $d = 8$,
shows what it is sensitive to, and follows it to the top of the cascade. The construction, its verification, and its failure modes are given in full; every number
quoted is printed by the receipts named at the end.

**The construction.** Build $E_8$ in Bourbaki coordinates: the $112$ vectors $\pm e_i \pm e_j$ and the
$128$ vectors $\tfrac12(\pm 1, \ldots, \pm 1)$ with an even number of minus signs, $240$ in all, each of
norm$^2$ $2$ and closed under negation *[computation]*. The simple roots
$\alpha_1 = \tfrac12(1,-1,-1,-1,-1,-1,-1,1)$, $\alpha_2 = (1,1,0,\ldots,0)$, and
$\alpha_{k+3} = -e_k + e_{k+1}$ for $k = 0,\ldots,5$ give Cartan determinant $1$, and the Coxeter element
$C = \prod_i s_{\alpha_i}$ is verified orthogonal, of order exactly $30$, with

$$\operatorname{charpoly}(C) = \Phi_{30}(x) = x^8 + x^7 - x^5 - x^4 - x^3 + x + 1$$

*[computation, exact over $\mathbb{Q}$]*. The eigenvalues are therefore $\zeta_{30}^{m}$ for the eight
$E_8$ exponents $m \in \{1, 7, 11, 13, 17, 19, 23, 29\}$, all coprime to $30$.

Now set

$$M := C^6 + C^{-6}.$$

Since $C^6$ has eigenvalues $\zeta_{30}^{6m} = \zeta_5^{m}$, the eigenvalues of $M$ are
$\zeta_5^m + \zeta_5^{-m} = 2\cos(2\pi m/5)$, which takes exactly two values:

$$2\cos(2\pi/5) = 1/\varphi \quad (m \equiv \pm 1 \bmod 5), \qquad
  2\cos(4\pi/5) = -\varphi \quad (m \equiv \pm 2 \bmod 5).$$

The $E_8$ exponents split accordingly: $\{1, 11, 19, 29\} \equiv \pm 1$ and
$\{7, 13, 17, 23\} \equiv \pm 2 \pmod 5$ — four each. Both values are roots of $x^2 + x - 1$, so

$$M^2 + M - I = 0,$$

and this is verified to hold **exactly over $\mathbb{Q}$**, with
$\operatorname{charpoly}(M) = (x^2 + x - 1)^4$ *[computation]*. That polynomial is the **orbit-$a$
factor of $B_2(167)$** (§5.3.3): the fold of the lattice and the golden sector of the Brandt operator
satisfy one and the same quadratic.

Because the two eigenvalues differ by $1/\varphi - (-\varphi) = \sqrt5$, the projector onto the
$1/\varphi$ eigenspace has the closed form

$$P = \frac{M + \varphi I}{\sqrt5},$$

with no orthogonalisation required. Measured: $\|P^2 - P\| = 9.3 \times 10^{-43}$ and $P = P^{\mathsf T}$
exactly, $\operatorname{tr} P = 4.0000000$ *[computation at $140$-bit precision]*. So **the fold is not a
choice of projection**; it is the eigenspace splitting of a canonical operator, and the parallel space
is the $1/\varphi$ eigenspace.

**What the fold does to the roots, at $d = 8$.** For each of the $240$ roots write
$x_\| = Px$ and $x_\perp = (I-P)x$. Two invariants are measured over the whole root system, at
$300$-bit precision *[computation]*:

| invariant | value | spread over $240$ roots |
|---|---|---|
| $\|x_\|\|^2 + \|x_\perp\|^2$ | $2$ | $1.65 \times 10^{-88}$ |
| $\|x_\|\|^2 \cdot \|x_\perp\|^2$ | $4/5$ | $9.13 \times 10^{-89}$ |

The first is Pythagoras and carries no information: $P$ is an orthogonal projection and every root has
norm$^2$ $2$. **The second is the content.** Both invariants are rational, so every $\|x_\|\|^2$ is a
root of one fixed quadratic over $\mathbb{Q}$,

$$y^2 - 2y + \tfrac45 = 0, \qquad \text{discriminant } \tfrac45, \qquad
  y = 1 \mp \tfrac{1}{\sqrt5},$$

which is where $\sqrt5$ enters — not by assumption but as the discriminant of an invariant. Numerically
the two shells sit at $0.552786404500042061$ and $1.44721359549995794$, with multiplicities
$\mathbf{120}$ and $\mathbf{120}$, and their ratio is $\varphi^2 = 2.61803398874989485$ exactly. Each
shell is a $600$-cell: normalised inner products with a fixed member take the nine values
$\{-1, -0.809017, -0.5, -0.309017, 0, 0.309017, 0.5, 0.809017, 1\}$ with multiplicities
$\{1, 12, 20, 12, 30, 12, 20, 12, 1\}$ — twelve neighbours at $\cos\theta = \varphi/2$.

**Nothing is lost on the slice.** The minimum of $\|x_\||$ over all $240$ roots is
$0.743496068920368980 > 0$ *[computation]*, so no root projects into the kernel: the parallel projection
is injective on the root system. Combined with the constancy of the product, this is the precise
content of calling the cut-and-project fold a bulk/boundary encoding — given $\|x_\|\|^2$, the value of
$\|x_\perp\|^2$ is **forced** as the second root of the same rational quadratic, i.e. as the Galois
conjugate under $\sqrt5 \mapsto -\sqrt5$. The window is not independent information; it is the slice
datum read at the other real place of $\mathbb{Q}(\sqrt5)$. *[computation for the two invariants and the
injectivity; identification for the holographic reading]*

**The rung at $d = 16$, where the cascade bifurcates.** Dimension $16$ carries exactly two even
unimodular lattices, and the operator distinguishes them.

For $E_8 \oplus E_8$ the Coxeter element is the direct sum, $M$ is the direct sum of the two copies, and
no new construction is needed. Verified: $M^2 + M - I = 0$ exactly,
$\operatorname{charpoly}(M) = (x^2+x-1)^8$, $\operatorname{tr} P = 8.0000000$, and over all $480$ roots the
trace is $2$ and the product is $4/5$ with the same spreads as above *[computation]*.

For $D_{16}^+$ the same recipe fails, and the failure is exact rather than numerical. Its $480$ roots are
the $\pm e_i \pm e_j$; the simple roots $e_k - e_{k+1}$ ($k = 1,\ldots,15$) together with $e_{15} + e_{16}$
give a Coxeter element of order $30$ — the same order as $E_8$'s. But its exponents are
$\{1, 3, 5, \ldots, 29\}$ with $15$ repeated, so the eigenvalues are primitive $d$-th roots for
$d \in \{30, 10, 6, 2\}$ with multiplicities $8, 4, 2, 2$, and

$$\operatorname{charpoly}(C_{D_{16}}) = (x+1)^2 \, \Phi_6 \, \Phi_{10} \, \Phi_{30}
  \qquad (\text{degrees } 2 + 2 + 4 + 8 = 16),$$

**reducible**, against $E_8$'s irreducible $\Phi_{30}$. Building $M = C^6 + C^{-6}$ anyway gives an
integral matrix with

$$M^2 + M - I \neq 0 \qquad (\text{largest entry of the residual: } 5), \qquad
  \operatorname{minpoly}(M) = (x-2)(x^2+x-1)$$

*[computation]*. The golden polynomial **divides** the minimal polynomial but does not exhaust it: the
leftover factor $(x-2)$ is a rational eigenvalue with no golden partner, so no splitting of the space can
pair every direction. An exhaustive search confirms this independently. The Coxeter element's eigenplanes
form the eight conjugate pairs $(1,29), (3,27), (5,25), (7,23), (9,21), (11,19), (13,17), (15,15)$; of the
$\mathbf{70}$ unions of these pairs having rank $8$, **none** yields a constant product over the $480$
roots, while $E_8 \oplus E_8$ yields $4/5$ *[computation]*.

**The criterion, stated correctly.** It is *not* irreducibility of the Coxeter characteristic polynomial —
$E_8 \oplus E_8$ has $\operatorname{charpoly}(C) = \Phi_{30}^2$, which is reducible, and the fold works there.
The condition is that the charpoly be a **power of $\Phi_{30}$**, so that every eigenvalue of $C$ is a
*primitive* $30$th root of unity and hence every eigenvalue of $C^6$ is a primitive $5$th root, leaving
$M = C^6 + C^{-6}$ with eigenvalues in $\{1/\varphi, -\varphi\}$ alone. $D_{16}$ fails exactly here: its
$\Phi_2$ factor sends $C^6$ to the eigenvalue $1$ and hence $M$ to $2$ — which is the measured $(x-2)$ in its
minimal polynomial, not a coincidence but the same fact seen twice. *[theorem]*

**And the criterion is octonionic.** $E_8$ is the unique irreducible root system with Coxeter number $30$ and
all exponents coprime to $30$, so "charpoly is a power of $\Phi_{30}$" is equivalent to "the root system is a
sum of copies of $E_8$" — and $E_8$ *is* the ring of integral octonions (§8.5; verified: $240$ units closed
under all $57600$ products, $\det(\mathrm{Gram}) = 1$). Measuring the root systems directly:
$E_8 \oplus E_8$ has two irreducible components of $240$ roots each, $D_{16}^+$ has one of $480$
*[computation]*. So the golden operator exists exactly when the lattice decomposes into **octavian rings** —
two of them at $E_8 \oplus E_8$, none at $D_{16}^+$.

A caution that belongs with this, because it is easy to over-read: the fold's *existence* tracks the octavian
decomposition, but the fold itself is **blind to octonion multiplication**. Measured on the $240$ units in the
octavians' own coordinates, the two shells split every natural octonionic subset exactly in half (basis units
$\pm e_i$: $8/8$; half-integer units: $112/112$) and products land in either shell at $49/100$ against
$51/100$ — chance. The octonionic structure (the Fano plane, the $168$ non-associative triples, $G_2 =
\operatorname{Aut}(\mathbb{O})$) and the golden structure ($\mathbb{Z}[\varphi]$, $T^2+T-1$) are two
independent structures on the same $240$ points *[computation]*.

**On Milnor's pair, with the claim kept small.** $E_8 \oplus E_8$ and $D_{16}^+$ are the original example
(Milnor 1964) of non-isometric lattices with the same theta series: since
$\dim M_8(\mathrm{SL}_2(\mathbb{Z})) = 1$, every even unimodular rank-$16$ lattice has
$\theta = E_4^2 = 1 + 480q + 61920q^2 + \cdots$, so no count of vectors at any norm distinguishes them, and
neither does design strength or the Gegenbauer profile tabulated above *[theorem]*. The golden operator does
distinguish them — but **this should not be read as a new invariant solving a hard problem.** The two lattices
are trivially non-isometric by their root systems ($E_8 + E_8$ reducible, $D_{16}$ irreducible), which any
lattice theorist sees immediately; the golden operator detects exactly that decomposition, by a longer route.
What it adds is not the separation but the *reason*: the decomposition it detects is the decomposition into
**octavian rings**, and the operator that detects it satisfies the orbit-$a$ polynomial of $B_2(167)$. The
isospectrality is worth stating only because it shows the theta series is the wrong instrument here, not
because the separation is difficult. *[computation for the operator; the non-isometry is elementary]*

So $d = 16$ acquires a computable meaning rather than a positional one: it is the unique rung carrying more
than one even unimodular lattice, and the golden operator continues on exactly one of them.

**The rung at $d = 24$: the operator continues, the pairing does not.** Leech is rootless, so it has no
reflection group, no Coxeter element, and $M = C^6 + C^{-6}$ cannot be built at all. The substitute uses an
automorphism directly: if $\sigma \in \operatorname{Aut}(\Lambda_{24}) = \operatorname{Co}_0$ has order $5$,
then $M = \sigma + \sigma^{-1}$ has eigenvalues $2\cos(2\pi k/5) \in \{1/\varphi, -\varphi\}$ and satisfies
$M^2 + M - I = 0$ **precisely when $\sigma$ is fixed-point-free** — equivalently when no eigenvalue is $1$,
equivalently when $\operatorname{tr}\sigma = 6 \cdot (-1) = -6$, the four primitive fifth roots each
occurring with multiplicity $6$.

No coordinate permutation can serve. An order-$5$ permutation of $24$ points has cycle type $5^a 1^b$ with
$5a + b = 24$, forcing $b \equiv 4 \pmod 5$, so at least four fixed points always remain
($a = 0,1,2,3,4$ give $b = 24, 19, 14, 9, 4$) *[computation]*. Adjoining sign changes does not help: a
monomial element of odd order must carry $+1$ on its fixed coordinates. The required $\sigma$ therefore acts
non-monomially, and must be found inside $\operatorname{Co}_0$ proper.

It was. The lattice is built in the integral model of minimal norm $32$, with membership
$x \in \mathbb{Z}^{24}$, all $x_i \equiv m \pmod 2$, $\{i : x_i \equiv m+2 \bmod 4\}$ a Golay codeword, and
$\sum x_i \equiv 4m \pmod 8$. From the extended binary Golay code $[24, 12, 8]$ — $4096$ codewords, weight
enumerator $\{0{:}1,\, 8{:}759,\, 12{:}2576,\, 16{:}759,\, 24{:}1\}$ — the three minimal-vector families give

$$\underbrace{1104}_{(\pm 4^2, 0^{22})} + \underbrace{97152}_{(\pm 2^8 \text{ on an octad, even sign count})}
  + \underbrace{98304}_{(\mp 3, \pm 1^{23})} = 196560,$$

all distinct, all of norm $32$, membership verified; a $\mathbb{Z}$-basis extracted from them has rank $24$
and $\det(\mathrm{Gram}) = 8^{24}$ exactly *[computation]*. Seven automorphisms are constructed and each is
checked to map minimal vectors to minimal vectors: three Golay sign-changes, three $M_{24}$ coordinate
permutations (with $|{\operatorname{Aut}(\text{Golay})}| = 244823040 = |M_{24}|$), and Conway's tetrad map
$\xi$, built from $\eta = (2I_4 - J_4)/2$ — an orthogonal involution — applied blockwise to a sextet. The
sign twist matters and was determined empirically: $\xi$ **fails** to preserve $\Lambda_{24}$ without a sign
flip on one tetrad and **succeeds** with it *[computation]*.

Searching random words in these generators, taking $n = \operatorname{ord}(g)$ and $\sigma = g^{n/5}$ whenever
$5 \mid n$, order-$5$ elements appear with traces $-6$, $-1$ and $4$; a trace $-6$ element is found within
$50$ words. For it:

$$M = \sigma + \sigma^{-1}, \qquad M^2 + M - I = 0 \ \text{ exactly}, \qquad
  \operatorname{charpoly}(M) = (x^2 + x - 1)^{12},$$

with $P = (M + \varphi I)/\sqrt5$ idempotent to $1.6 \times 10^{-36}$ and of rank $12.00000000$
*[computation]*. **The golden operator therefore continues to the top rung**, carrying the orbit-$a$
polynomial to the twelfth power.

**The pairing, however, does not.** Evaluating $\|x_\|\|^2$ over all $196560$ minimal vectors gives
**three** values, not two (norm-$32$ model; the rescaling to minimal norm $4$ divides lengths by $8$):

| $\|x_\|\|^2$ (norm-$32$) | rescaled | multiplicity | $\|x_\|\|^2 \, \|x_\perp\|^2$ (rescaled) |
|---|---|---|---|
| $8.844582$ | $2 - 2/\sqrt5 = 1.1055728090$ | $37800$ | $16/5$ |
| $16.0$ | $\mathbf{2}$ — rational, Galois **self-conjugate** | $\mathbf{120960}$ | $4$ |
| $23.155418$ | $2 + 2/\sqrt5 = 2.8944271910$ | $37800$ | $16/5$ |

with $37800 + 120960 + 37800 = 196560$, and the product ranging over $[204.8,\ 256]$ rather than being
constant. The three multiplicities are in the exact ratio

$$37800 : 120960 : 37800 \;=\; 5 : 16 : 5 \qquad (\text{common factor } 7560,\ \ 5 + 16 + 5 = 26),$$

so the conjugate pair carries $10/26 = \mathbf{5/13}$ of the minimal vectors and the self-conjugate shell
carries $16/26 = \mathbf{8/13}$. The result is identical under three independent random seeds, each finding a different trace-$(-6)$
element *[computation]*.

Two things follow, and they should be kept apart. First, the conjugate pair predicted by the $d = 8, 16$
pattern **is present and exact** — the shells $2 \mp 2/\sqrt5$ and the product $16/5$ are precisely the
values obtained by scaling the $d = 8$ result from norm $2$ to norm $4$ — but it accounts for only $75600$ of
the minimal vectors. Second, the remaining $120960$ sit at $\|x_\|\|^2 = \|x_\perp\|^2 = 16$: the
**Galois-fixed** point, where the parallel and perpendicular data coincide and $\sqrt5 \mapsto -\sqrt5$ acts
trivially. So the product is **not** constant at $d = 24$, and the fold is not a clean two-sheet pairing there.

Read structurally: at $d = 8$ and $d = 16$ the minimal vectors form a single Galois orbit — a pure conjugate
pair with nothing fixed by the involution. At $d = 24$ they split into a conjugate pair **plus a self-mirror
majority**, so a configuration that is its own image under the involution first exists at the top rung
*[identification]*. This threshold coincides with the other $d = 24$ threshold recorded above — the first
cuspidal freedom in the theta series, $\dim S_{12} = 1$ — reached by an entirely independent computation. The
multiplicities are consistent with orbits of the icosian automorphism group,
$|2.J_2| = 1209600 = 10 \times 120960$ and $|J_2| = 604800 = 16 \times 37800$, and with $2.J_2$ failing to act
transitively on $196560$ (the ratio $1209600/196560$ is not an integer), which is why a single Galois value
was never available at this rung.

**Summary of the cascade.**

| rung | lattice | golden operator | $\operatorname{charpoly}(M)$ | minimal vectors under the fold |
|---|---|---|---|---|
| $d = 8$ | $E_8$ | $C^6 + C^{-6}$ ✓ | $(x^2+x-1)^4$ | $120 + 120$; product $4/5$ constant |
| $d = 16$ | $E_8 \oplus E_8$ | $C^6 + C^{-6}$ ✓ | $(x^2+x-1)^8$ | product $4/5$ constant on $480$ |
| $d = 16$ | $D_{16}^+$ | **none exists** | $\operatorname{minpoly} = (x-2)(x^2+x-1)$ | no constant value; $0$ of $70$ splittings |
| $d = 24$ | Leech | $\sigma + \sigma^{-1}$ ✓ | $(x^2+x-1)^{12}$ | $37800 + 120960 + 37800$; product **not** constant |

The operator is the same object at every rung where it exists, always satisfying $T^2 + T - 1$ — the
orbit-$a$ factor of $B_2(167)$ — to the power $d/2$. What changes along the cascade is not the operator but
what the lattice's minimal vectors do under it: a clean Galois pair at $8$ and $16$, and a pair plus a
self-conjugate majority at $24$.

Receipts: `11_qm_brandt_arithmetic/sage/71_fold_holography_rigorous.sage` (the $d=8$ invariants, shells and
injectivity at $300$ bits), `72_cascade_fold_at_16.sage` (the $70$-way scan on $D_{16}^+$),
`73_golden_operator_on_the_cascade.sage` ($M = C^6 + C^{-6}$ at $d = 8, 16$),
`74_leech_golden_operator_obstruction.sage` (the permutation obstruction and the Leech families),
`75_leech_build_and_order5.sage` (the lattice, $\det(\mathrm{Gram}) = 8^{24}$, and the generators), and
`76_leech_order5_and_fold.sage` (the order-$5$ search, the operator, and the three shells).

#### Three programmes on one modular curve (2026-09-04)

Hartnoll-Yang's BKL billiard is a *domain*, not a metaphor for one, and that places all three programmes on a
single object at three different levels.

**The domain and its corners.** They state that for four-dimensional gravity "the billiard domain is half of
the fundamental domain of $PSL(2,\mathbb{Z})$ acting on the hyperbolic plane $\mathcal{H}^2$" (their §1;
De Clerck-Hartnoll-Yang §1.1 repeat it). The fundamental domain of $\Gamma(1)$ has exactly two orbifold
corners — the elliptic points $\tau = i$ of order $2$ and $\tau = \rho = e^{i\pi/3}$ of order $3$, with
$\nu_2 = \nu_3 = 1$ and $j(i) = 1728$, $j(\rho) = 0$ *[theorem]*.

**Turok's cosmologies are points of that domain.** His scale factor
$a(\eta) = \alpha\,\mathrm{sn}(\beta\eta, m)$ is a meromorphic function on the elliptic curve
$y^2 = (1-x^2)(1-mx^2)$, so each solution *is* a point of $X(1)$. Solving his own modulus equation
$(1+m)^2/m = x$ at his two distinguished values gives $m = -1$ (flat) and $m = e^{\pm i\pi/3}$ ($x = 3$),
whose period ratios are $\tau = i$ and $\tau = \rho$, i.e. $j = 1728$ and $j = 0$ *[computation]*. So

$$\text{Turok's two special cosmologies} \;=\; \text{the two corners of the Hartnoll-Yang billiard.}$$

**This is one condition read twice, not a coincidence.** $j = 0$ and $j = 1728$ are the only elliptic curves
with **extra automorphisms**, and an elliptic point of $X(1)$ is by definition a point with extra
automorphisms — the fixed points of the finite-order elements of the modular group, which are exactly the
corners of the fundamental domain. Turok singles those two out as the CM cosmologies of his family; the
billiard has corners there because the same automorphisms are its symmetry group's finite-order fixed points.
Two programmes that do not cite one another select the same two curves for the same underlying reason.
*[theorem for the equivalence; identification for reading it as significant]*

**This framework is the cover on which those corners unfold.** $X_0(167)$ is a degree-$(p+1) = 168$ cover of
$X(1)$, and $\Gamma_0(167)$ has $\nu_2 = \nu_3 = 0$ — no elliptic points at all — because
$167 \equiv 11 \pmod{12}$, which is Condition 1 of the level argument (§5.5, Chapter 5) reached
independently. Both corners therefore become ordinary points upstairs, and by Deuring both reduce mod $167$
to supersingular $j$-invariants, $1728 \mapsto 58$ and $0 \mapsto 0$ — the two cells with extra automorphisms
($|\mathrm{Aut}| = 4$ and $6$) of §4.5 *[computation]*:

| programme | object | level |
|---|---|---|
| Turok | two **points**, $j = 1728$ and $j = 0$ | $X(1)$ |
| Hartnoll-Yang | the **domain** (half of it, as a billiard) | $X(1)$ |
| this framework | the degree-$168$ **cover**, where those points unfold into cells | $X_0(167)$ |

**What it does not give.** No dynamics passes between the three. Hartnoll-Yang's waveforms are weight-zero
**Maaß** forms on the base with the Ramanujan bound *assumed* (their eq. 12); ours are weight-$2$
*holomorphic* forms on the cover with Deligne's theorem, and covering does not relate the two. Nor is it
claimed that Turok's cosmologies sitting at the billiard's corners — the finite-order fixed points of a
chaotic dynamics — means anything physically. That is the question the alignment raises, not one it settles.
*[open]* Receipt `11_qm_brandt_arithmetic/sage/80_three_programmes_on_one_curve.sage`.

##### Following the corners into the spectrum

The alignment above is a statement about *where* three programmes sit. This subsection follows it one step
further, into what the corners *do*, and stops at the point where the argument stops being supported.

**The corners are fixed points of finite-order elements — that is what "elliptic" means.** An elliptic
element of $PSL(2,\mathbb{Z})$ is by definition one with a fixed point *inside* $\mathcal{H}$ (hyperbolic and
parabolic elements fix points on the boundary instead). The finite-order elements and their fixed points are,
verified explicitly:

| element | order in $PSL(2,\mathbb{Z})$ | fixed point | $j$ | cone angle |
|---|---|---|---|---|
| $S = \begin{psmallmatrix}0&-1\\1&0\end{psmallmatrix}$ | $2$ | $\tau = i$ | $1728$ | $\pi$ |
| $TS$ | $3$ | $\tau = e^{i\pi/3}$ | $0$ | $2\pi/3$ |
| $ST$ | $3$ | $\tau = e^{2i\pi/3}$ | $0$ | $2\pi/3$ |

*[computation; $j(i) = 1728.000000$ and $|j(e^{i\pi/3})| = 2.4 \times 10^{-124}$ at $140$-bit precision]*. So
Turok's two special cosmologies are not merely *at* the corners — they are the two configurations left
invariant by the order-$2$ and order-$3$ symmetries of the modular group, and the corners are conical
singularities of the quotient with cone angles $\pi$ and $2\pi/3$.

**Those are exactly the points that carry the elliptic term of the Selberg trace formula.** The trace formula
that computes the spectrum of the billiard decomposes as identity $+$ elliptic $+$ hyperbolic $+$ parabolic,
and the elliptic contribution is a sum over the elliptic conjugacy classes — i.e. over precisely these fixed
points, weighted by their orders. Whether that term is present at a given level is a congruence condition:

$$\nu_2 = 0 \iff \left(\tfrac{-1}{p}\right) = -1 \iff p \equiv 3 \pmod 4, \qquad
  \nu_3 = 0 \iff \left(\tfrac{-3}{p}\right) = -1 \iff p \equiv 2 \pmod 3,$$

so both vanish exactly when $p \equiv 11 \pmod{12}$. Measured across the framework levels and their
neighbours *[computation]*:

| $p$ | $p \bmod 12$ | $\nu_2$ | $\nu_3$ | elliptic term |
|---|---|---|---|---|
| $23$ | $11$ | $0$ | $0$ | **vanishes identically** |
| $67$ | $7$ | $0$ | $2$ | present |
| $107$ | $11$ | $0$ | $0$ | **vanishes identically** |
| $\mathbf{167}$ | $\mathbf{11}$ | $\mathbf{0}$ | $\mathbf{0}$ | **vanishes identically** |
| $173$ | $5$ | $2$ | $0$ | present |
| $181$ | $1$ | $2$ | $2$ | present |
| $197$ | $5$ | $2$ | $0$ | present |
| $263$ | $11$ | $0$ | $0$ | **vanishes identically** |
| $349$ | $1$ | $2$ | $2$ | present |

At $167$ the covering has index $168$, genus $14$, and $\nu_2 = \nu_3 = 0$, so the Selberg trace formula there
carries identity, hyperbolic and parabolic terms and **no elliptic term at all**. The two points that are
Turok's cosmologies, and that supply the elliptic contribution to the spectrum of Hartnoll-Yang's billiard,
contribute nothing at this level.

**This is not a new selection condition — it is §5.5's Condition 1, read on the other programme's side.**
The temptation is to call the vanishing a seventh condition. It is not, and saying so would be an error: the
congruence $p \equiv 11 \pmod{12}$ *is* Condition 1, and the $\bmod\ 12$ column already appears in the
Condition 6 table that separates $\{167, 173, 181\}$. The two statements coincide because they are the same
Legendre symbol, and that identity is the content:

| | Condition 1 (§5.5), arithmetic side | the elliptic term, spectral side |
|---|---|---|
| order $2$ | $j = 1728$ supersingular mod $p$ | $\nu_2(\Gamma_0(p)) = 0$ |
| criterion | $\left(\tfrac{-1}{p}\right) = -1$ | $\left(\tfrac{-1}{p}\right) = -1$ |
| order $3$ | $j = 0$ supersingular mod $p$ | $\nu_3(\Gamma_0(p)) = 0$ |
| criterion | $\left(\tfrac{-3}{p}\right) = -1$ | $\left(\tfrac{-3}{p}\right) = -1$ |

Both columns say one thing: **the CM field is nonsplit at $p$**. On Deuring's side, $\mathbb{Q}(\sqrt{-3})$
nonsplit at $p$ means the order-$3$ automorphism of $j = 0$ has no ordinary lift there, so the reduction is
supersingular. On Selberg's side, the same nonsplitting means $\Gamma_0(p)$ acquires no elliptic point of
order $3$, so that conjugacy class contributes nothing to the trace formula. Verified level by level in both
directions at $p \in \{23, 67, 101, 107, 163, 167, 173, 181, 197, 227, 263, 349\}$ — the equivalence holds at
all twelve, with no exceptions and no near-misses *[computation]*.

So Condition 1 was already doing this work; what is new is what it *means*. The thesis derived
$p \equiv 11 \pmod{12}$ from a requirement internal to the framework — that both distinguished $j$-invariants
land in the supersingular set, giving the two special cells of §4. The same congruence, arrived at from
Hartnoll-Yang's side, says: **at this level the billiard's two conical singularities stop contributing to the
spectrum.** One congruence, two derivations, from programmes that do not cite each other — and the mechanism
joining them is not a coincidence of small numbers but the splitting behaviour of a single quadratic field.

Among the genus-$14$ primes this reads as: $173 \equiv 5$ and $181 \equiv 1 \pmod{12}$, so both keep an
elliptic term ($\nu_2 = 2$ at $173$; $\nu_2 = \nu_3 = 2$ at $181$) while $167$ alone kills both
*[computation]*. Receipt `11_qm_brandt_arithmetic/sage/82_deuring_equals_elliptic_count.sage`.

##### The seam: one trace formula, four terms, three programmes (2026-09-04)

The corners were the first stitch. Read from Hartnoll-Yang's and De Clerck-Hartnoll-Yang's own
text rather than from our digests of them, and from Boyle-Turok's, it is one instance of a
structure that runs the whole length of the three programmes: **they sit on one moduli space,
they each compute a trace formula on it, and each programme's physics is one of that formula's
four terms.** Everything in this subsection is either a theorem about $X(1)$ and its cover, a
computation with a named receipt, or a reading marked as one. Receipts
`11_qm_brandt_arithmetic/sage/83_seam_walls_corners_cusps.sage`,
`84_seam_numerics.sage`, `85_maass_parity_is_root_number.sage`.

**(i) Turok's whole real family lies on the walls of Hartnoll's billiard.** *[theorem]*. The
$j$-invariant is real exactly on the fixed set of $\tau \mapsto -\bar\tau$, which is the boundary
of the standard fundamental domain, and $\tau \mapsto -\bar\tau$ is precisely Hartnoll-Yang's
parity $x \to -x$ (their eq. 8). Turok's modulus equation gives $j(x) = 256(x-3)^3/(x-4)$, real
for real $x$; so every real-parameter cosmology of the two-sheeted family is a point on the
billiard's boundary, not merely the two CM ones. Receipt 83 §1 confirms $j$ real to $10^{-40}$
along all three walls and complex at a generic interior point, and §2 traces the family:

| $x = (3\kappa)^2/(\lambda r)$ | $j$ | wall | Hartnoll-Yang eq. (3) | Turok's case |
|---|---|---|---|---|
| $x < 0$ | $> 1728$ | $\operatorname{Re}\tau = 0$ | $\beta_1 = 0$ (curvature wall) | $\lambda r < 0$ |
| $x = 0$ | $1728$ | corner $\tau = i$ | $\beta_1 = 0,\ \beta_2 = \beta_3$ | flat |
| $0 < x < 3$ | $(0, 1728)$ | $\lvert\tau\rvert = 1$ | $\beta_2 = \beta_3$ (symmetry wall) | close-to-flat |
| $x = 3$ | $0$ | corner $\tau = \rho$ | $\beta_1 = \beta_2 = \beta_3$ **isotropic** | $j = 0$ |
| $3 < x < 4$ | $< 0$ | $\operatorname{Re}\tau = \tfrac12$ | $\beta_1 = \beta_2$ (symmetry wall) | close-to-flat |
| $x = 4$ | $\infty$ | cusp | volume $\to 0$ | Einstein static |
| $x > 4$ | $\geq 1728$ | $\operatorname{Re}\tau = 0$ | $\beta_1 = 0$ | far-from-flat, recollapsing |
| $x = 9/2$ | $1728$ | corner $\tau = i$ again | | the second $D = -4$ root |

The third column is exact: $dj/dx = 256(x-3)^2(2x-9)/(x-4)^2$, so $j$ decreases from $+\infty$
through $1728$ to $0$ on $x < 3$, is negative on $(3,4)$, and on $x > 4$ falls from $+\infty$ to
its minimum $1728$ at $x = 9/2$ and rises again. The fourth column is Hartnoll-Yang's own change
of variables, their eq. (3): $\beta_1 = e^\tau x/(\sqrt2 y)$, $\beta_2 = e^\tau(1-x)/(\sqrt2 y)$,
$\beta_3 = e^\tau(x(x-1)+y^2)/(\sqrt2 y)$, from which $\beta_1 = \beta_2 \iff x = \tfrac12$,
$\beta_2 = \beta_3 \iff x^2 + y^2 = 1$, $\beta_1 = 0 \iff x = 0$ (receipt 83 §3, symbolic). So
the two symmetry walls of the BKL billiard — two scale factors equal — are the unit circle and
the line $\operatorname{Re}\tau = \tfrac12$, and their intersection, the order-3 corner
$\rho = e^{i\pi/3}$, is the **isotropic configuration** $\beta_1 = \beta_2 = \beta_3$, the only
one in the billiard. That is Turok's $j = 0$ universe, $x = 3$. The order-2 corner $\tau = i$ is
$\beta_1 = 0$ with $\beta_2 = \beta_3$: the curvature wall meeting one symmetry wall.

**Consequently Hartnoll-Yang's BKL wavefunctions vanish identically on every real-parameter
Turok cosmology.** *[theorem, on the moduli space]*. Their eigenmodes are odd Maass forms with
Dirichlet conditions on the walls (their eqs. 5–8); the walls are the real locus; the real
locus is where Turok's family lives. This is the reconciliation of "the free boundary excludes
BKL" (Tzanavaris-Boyle-Turok) with "BKL is the near-singularity dynamics" (Hartnoll-Yang), and
it is not dynamical: the free boundary selects the real locus, and the BKL sector is odd under
the reflection that fixes it. Turok's universes are the nodal set of the end-of-time states.

*The one step that is physics, stated so it is not lost.* Turok's $\tau$ is the period ratio
of the torus on which $a(\eta)$ is doubly periodic — a modulus of complex **time**. Hartnoll's
$\tau = x + iy$ is the conformal shape of the spatial three-metric at one point — a modulus of
**space**. That both are points of $X(1)$ is a theorem; that they are the *same* point for a
given universe is an identification, and it is exactly the identification this chapter already
makes when it reads the golden fold as the Wick rotation (§4.5.2c): the exchange of a time
modulus for a space modulus. The theorem-grade content is the geometry of the moduli space; the
physics rides on that one identification — **and item (x) below dissolves it**: the two moduli are
two numbers, not one, both are cells, and the identification that remains is only that cells are
moduli. *[identification]* as stated here; superseded by (x).

**(ii) Hartnoll's parity is the root number, which is our sheet swap, which is Turok's CPT
sign.** For level-1 Maass forms the parity under $\tau \mapsto -\bar\tau$ equals the sign of
the functional equation $\Lambda(s) = \pm\Lambda(1-s)$; Hartnoll-Yang state the odd case as
their eq. (18), $\xi(s) = -\xi(1-s)$. Receipt 85 reads the sign off the data rather than
assuming it: for the first odd and first even Maass forms of $\mathrm{SL}(2,\mathbb{Z})$
(LMFDB 1.1, $r = 9.5336952613\ldots$, and 1.3, $r = 13.7797513518\ldots$, a thousand rigorous
coefficients each), the completed $L$-function is tested against all four hypotheses
$(\text{parity}, \varepsilon)$ with Dokchitser's functional-equation residual at 40 digits:

*On the cover, parity and root number are two labels (2026-09-05; receipt
`11_qm_brandt_arithmetic/sage/107_maass_spectrum_on_the_cover_vs_2adic.sage`).* At level 1 the parity of a Maass
form is its root number (receipt 85), which is what lets the BKL sector be "root-number-odd on all three sides"
above. At level $N > 1$ the root number of a Maass form is the parity sign *times* the Fricke sign, and LMFDB's
tables at the two cascade rungs it reaches show the two labels independent: among the first fifty forms the
parity $\times$ Fricke table is $12/15/13/10$ at level 23 and $7/14/15/8$ at level 67. So on a cover the
Dirichlet label (parity) and the sheet-swap label (Fricke, our $U$) separate; the module carries only the second
— the first is the sign of the modular symbol, invisible on the Brandt side. Hartnoll's "BKL states = odd" and
our "arrow sector = root-number-odd" are therefore the same statement only at level 1; at level 167 they are two
different sectors, and which of the four parity–Fricke classes is the BKL Hilbert space of the *cover* is
Hartnoll's to say (question 33). *[computation for the tables; the reading is ours]*

| form | parity | $(d, \varepsilon)$ consistent | residual | next-best residual | $L(\tfrac12)$ |
|---|---|---|---|---|---|
| 1.1 | odd | $(1, -1)$ | $1.0 \times 10^{-18}$ | $5.9 \times 10^{10}$ times larger | $0$ |
| 1.3 | even | $(0, +1)$ | $4.6 \times 10^{-23}$ | $3.5 \times 10^{12}$ times larger | $3.4120898171$ |

*[theorem; computation for the check]*. So Hartnoll's BKL sector is root-number $-1$
throughout, and its $L$-functions all vanish at the centre. Our $U$ is the root number
($U_p = a_p = \varepsilon = -w_p$ at weight 2, §4.5.6 convention note; $L(f_6, 1) = 0$
receipted in §5.3.3). The root-number-$(-1)$ sector on our object is the golden pair at 167,
and $N_- = 2, 6, 5, 11$ across the tower, sum $24$, the Golay code of §12.4.1b. **On our object
the BKL-selected sector is the golden pair** — the scale-factor, inflation and chirality
carrier — and Turok's decomposition $e = a\,\tilde e$ (physical tetrad odd, conformal tetrad
even, the odd scale factor between them; 2021 §"tetrad") is the split $15 = 2 \oplus 13$: the
golden pair is $a$, the thirteen are $\tilde e$. *[identification, standing on the two theorems]*.
What is shared across the three programmes is the sign in $s \leftrightarrow 1 - s$; on
Hartnoll's side it is reached through the reflection (a level-1 Maass theorem), on ours
through Fricke (Atkin-Lehner-Li), on Turok's through the tetrad condition. Three mechanisms,
one sign.

**(iii) What Hartnoll's wall removes is the photon, and that is where $\zeta$ lives.** Their
own sentence (§2.2): the Eisenstein series "does not obey the Dirichlet boundary condition at
$x = 0$." Chapter 14 §14.5.2 puts $\zeta$ in the Eisenstein eigenvalue $\sigma_1$,
$L(E_2, s) = \zeta(s)\zeta(s-1)$. So the end-of-time gas is $\zeta$-free by construction —
which is why every function in their paper is an automorphic $L(f, s)$ and never $\zeta$ —
and the mode they exclude is the one this framework calls the photon, identity-protected at
$q + 1$ above the Ramanujan ceiling. Turok's "massless fields see no Bogoliubov mixing through
the bang" (2018) is the same sector seen from his side: the photon is root-number even at
every level of the tower (§12.1.3b). All three programmes put the massless mode in the even
sector; only ours keeps it in the same finite space as the odd one. *[theorem]* for both halves;
*[identification]* for "photon".

**(iv) The four terms, one per programme.** Selberg's trace formula on $X(1)$ for the
Laplacian and the Eichler-Selberg trace formula on $X_0(167)$ for the Hecke operators have the
same anatomy — identity, elliptic, hyperbolic, parabolic — and the three programmes read the
terms differently:

| term | Hartnoll-Yang on $X(1)$ | this framework on $X_0(167)$ | receipt |
|---|---|---|---|
| identity | the area of the domain | the index $[\Gamma(1):\Gamma_0(167)] = 168 = p + 1$ | 80 |
| elliptic | the two corners — Turok's CM cosmologies | $\operatorname{tr} B_n = \sum_s H_{167}(4n - s^2)$ | 83 §6 |
| hyperbolic | periodic BKL orbits (closed geodesics) | closed non-backtracking walks; $N_{B_6} = 144$ | 83 §7 |
| parabolic | the cusp, Eisenstein, $\zeta$ — **removed** | the photon, $\sigma_1$, $\zeta$ — **kept** | Ch14 §14.5.2 |

*The elliptic row is an identity, not a reading.* Eichler's trace formula for the Brandt
matrices says $\operatorname{tr} B_n(p) = \sum_{s^2 < 4n} H_p(4n - s^2)$ for non-square $n$,
where $H_p(N)$ is the Hurwitz class number of $N$ restricted to the orders $-N/f^2$ in which $p$
does not split — i.e. a class-number-weighted count of CM points that reduce to supersingular
curves. Receipt 83 §6 checks it against `hecke_matrix(n).trace()` at every $n \leq 15$:

| $n$ | 2 | 3 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\operatorname{tr} B_n$ | 4 | 6 | 8 | 4 | 14 | 18 | 16 | 12 | 30 | 18 | 22 | 22 |
| $\sum_s H_{167}(4n-s^2)$ | 4 | 6 | 8 | 4 | 14 | 18 | 16 | 12 | 30 | 18 | 22 | 22 |

exact at all twelve non-square $n$ (the squares $1, 4, 9$ carry the identity term as well, as
they must). At $n = 2$: $H(8) + 2H(7) + 2H(4) = 1 + 2 + 1 = 4$, the discriminants $-8, -7, -4$
all inert at 167 — the "cuspidal self-loop carried by the small CM discriminants" of §5.5. So on
the definite side the trace formula has **only** the elliptic term: the algebra is compact at
$\infty$, so it has no hyperbolic elements, and for non-square $n$ the Brandt trace is entirely a
sum over CM points (the identity term appears for square $n$ alone, which is why $n = 1, 4, 9$
differ). Since Moore's attractor count is $N(D) = h(D)$ (§4.1, item 4 of the chain), every
Brandt trace is a sum over BPS attractor configurations.
Turok's two cosmologies are the two summands with extra automorphisms, weights $\tfrac12$ and
$\tfrac13$. *[theorem]*.

*The hyperbolic row is a theorem about the zeta and a computation about the number.* The Ihara
zeta of the graph is its Selberg zeta (Ihara 1966; Bass 1992): an Euler product over primitive
closed non-backtracking cycles, the graph's prime geodesics, whose log-coefficients are the
cycle counts. Receipt 83 §7 reproduces §14.6.3's $N_{B_6} = \sigma_6 - 10\sigma_4 + 24\sigma_2
- 8H = 144$ from the walk power sums $\sigma_k = \operatorname{tr}B^k = 4, 50, 34, 278, 284,
1844$. So $\alpha^{-1} = 144 - 7$ is a **hyperbolic-term quantity**, with the place stated correctly:
the graph is the level-167 quotient of the Bruhat-Tits tree of $\mathrm{PGL}_2(\mathbb{Q}_2)$
(Serre; Pizer), so its closed non-backtracking walks are the $2$-adic hyperbolic conjugacy
classes — prime geodesics at the place $q = 2$, the electromagnetic frequency, not at $167$.
On Hartnoll's side of the seam $N_{B_6}$ is a count of periodic orbits of length six of the
$2$-adic billiard at level 167. (A first draft of this paragraph said "$167$-adic"; corrected
2026-09-04.) *[theorem]* for the position; *[identification]* for the reading.

**(v) Two cusps, two sheets, and the mirror surface has eleven cells.** $X_0(167)$ has two
cusps, $0$ and $\infty$, exchanged by the Fricke involution $\tau \mapsto -1/(167\tau)$; $X(1)$
has one (receipt 83 §4). Turok's two sheets $a \gtrless 0$, exchanged by an isometry, and
Hartnoll's single end of time are the two-cusp cover and its one-cusp base. The fixed points of
the Fricke involution on $X_0(p)$ are the CM points by $\sqrt{-p}$, which reduce to the
$\mathbb{F}_p$-rational supersingular curves; at $p = 167 \equiv 7 \pmod 8$, $h(-4p) = h(-p)$
and there are $(h(-167) + h(-668))/2 = 11$ of them, which is $\operatorname{tr} U_{167} = 11$
and the class number $h(\mathbb{Q}(\sqrt{-167}))$ of §5.5 Condition 2. So the fixed locus of
the sheet swap — the gluing surface, the bang in Turok's picture — is the eleven rational cells,
and the matter prime $\beta_0 = 11$ is their count. *[theorem]* for the count;
*[identification]* for "bang".

**(vi) Each corner lives at exactly one place, and the archimedean place of our object is
compact.** Receipt 83 §5, twelve levels: $\nu_2/2 + [\,j = 1728 \text{ supersingular at } p\,]
= 1$ and $\nu_3/2 + [\,j = 0 \text{ supersingular at } p\,] = 1$, always. An orbifold point is
either at $\infty$ (an elliptic point of $\Gamma_0(p)$) or at $p$ (a vertex of the graph with
extra automorphisms, Eichler weight $\tfrac12$ or $\tfrac13$), never both and never neither. At
167 both are at $p$ and none at $\infty$. This is the shape of the "global adelic character"
Hartnoll-Yang say they cannot write (their §7.1, below eq. 117): the elliptic data trades
between their $\Gamma_\infty$ and $\Gamma_p$, and at our level all of it is finite. The deeper
reason our object is finite where theirs is not: the definite quaternion algebra ramified at
$\{167, \infty\}$ is **compact** at the real place, so its archimedean factor is a
finite-dimensional representation of $\mathrm{SU}(2)$, trivial at weight 2, while
$\mathrm{GL}_2(\mathbb{R})$ is non-compact and carries the principal series $\Delta = \tfrac12 +
i\varepsilon$ with infinitely many $\varepsilon_k$. Jacquet-Langlands identifies the two
cuspidal spectra on the discrete-series side. **The limit, kept sharp:** Maass forms are
principal series at $\infty$ and do not transfer to the definite algebra; only holomorphic forms
do. Hartnoll's states have no image on our object and ours have none on his. The seam is
geometric and arithmetic — one curve, one trace formula, one Hecke algebra, one limiting
measure — not spectral. *[theorem]* throughout.

**(vii) Hartnoll's own account of how Einstein's equation emerges is this chapter's Ricci
flow, and his measure is the graph's spectral law.** Their §7.3, in their words: each spatial
point has its own automorphic states, the full theory tensors them into a many-body CQM,
"Planck scale graininess and stringy effects should ultimately discretise the number of
independent 'points'", and "Einstein's equation emerges as a renormalisation group flow away
from the CQM", the non-interacting CQM being "directly the UV fixed point of the bulk
dynamics." On this object: fifteen cells coupled by isogeny, the Ollivier-Ricci flow of §4.6.6
(Friedan: the one-loop RG of a sigma model) running to the cuboctahedron, arithmetic in the UV
and geometry in the IR — the same direction as theirs, unlike Boyle-Turok-Vaibhav's UV fixed
point (§4.5.6 point 1). *[identification]*. And De Clerck-Hartnoll-Yang's closing paragraph asks
whether the Kesten-McKay law "encodes combinatorial information on closed walks in large random
graphs", suggesting "a graph-theoretic interpretation of a typical near-singularity quantum
state." Receipt 84 §1 answers with the graph in hand. Hartnoll-Yang's eq. (88) at $p = 2$,
$\mu_2(x) = 3\sqrt{4 - x^2}\,/\,2\pi(\tfrac92 - x^2)$ on $|x| \leq 2$, against the cuspidal
spectrum of $B_2(N)$ rescaled by $1/\sqrt2$:

| $N$ | $\dim$ | Kolmogorov-Smirnov distance to $\mu_2$ |
|---|---|---|
| 1009 | 83 | $0.0420$ |
| 2003 | 167 | $0.0242$ |
| 4001 | 333 | $0.0162$ |
| 8011 | 667 | $0.0118$ |

falling monotonically (Serre 1997 and Sarnak 1987 are one theorem: both measures are the
Plancherel measure of $\mathrm{PGL}_2(\mathbb{Q}_p)$ on the $(p+1)$-regular tree). And their
eq. (91), the averaged logarithm of the local factor,
$-\int \mu_p(x)\log(1 - xp^{-s} + p^{-2s})\,dx = \tfrac{p-1}{2}\log(1 - p^{-(2s+1)})$, holds at
$p = 2$ to $10^{-9}$ as an integral identity and is realised on the graph as the per-mode
average of $-\log(1 - c\,2^{-s} + 2^{-2s})$ over the cuspidal eigenvalues:

| $s$ | Kesten-McKay integral | $\tfrac12\log(1 - 2^{-(2s+1)})$ | graph average, $N = 8011$ | $N = 1009$ |
|---|---|---|---|---|
| 1.00 | $-0.066765697$ | $-0.066765696$ | $-0.066927931$ | $-0.083595$ |
| 1.50 | $-0.032269260$ | $-0.032269261$ | $-0.032369342$ | $-0.043388$ |
| 2.00 | $-0.015874349$ | $-0.015874349$ | $-0.015930012$ | $-0.023330$ |
| 3.00 | $-0.003921589$ | $-0.003921589$ | $-0.003937230$ | $-0.007391$ |

So the "measure on the space of primon gas theories" (their §6.2) is the spectral measure of
this graph's universal cover, and their averaged conformal primon gas — the Witten index of a
fermionic gas with degeneracy $\tfrac{p-1}{2}$ — is, in the large-level limit, the cuspidal
Ihara determinant of the Brandt graph per mode. *[theorem]* for the measure and the limit;
*[computation]* for the rates and the values.

**(viii) The ladder's quaternionic rung is golden, and it was built in 2009.** De
Clerck-Hartnoll-Yang name as their next step "the quaternionic modular symmetry associated to
seven dimensional cosmological billiards", with non-commutative prime factorisation as the
obstacle. The modular group of that rung exists: Feingold-Kleinschmidt-Nicolai 2009 (0805.3018,
Table 1; `Refs/papers/fkn2009.txt`, read today in the relevant sections) realise the even Weyl
group of $A_4^{++}$ — the over-extension whose billiard is pure gravity in seven dimensions — as
$\mathrm{PSL}_2(\mathbb{I})$ over the **icosians**, with "appropriate choices of field $F =
\mathbb{Q}(\sqrt5)$" (their §2), the other rank-6 cases ($B_4, C_4, D_4, F_4$) going to the
Hurwitz integers. Their matrix action on $A_4^{++}$ (eqs. 5.64–5.65) is built from the pair
$(a, a^*)$ where $*$ is "the conjugation in $\sqrt5$", which "amounts to interchanging $\tau$
and $\sigma$ everywhere" and is "an involutive automorphism of the ring $\mathbb{I}$ of icosians
\ldots outer due to the conjugation in $\sqrt5$." That is the Galois involution
$\sqrt5 \to -\sqrt5$ this chapter calls the Wick rotation (§4.5.2c) and Chapter 12 calls the
time mirror's arithmetic face, written into the modular group of the seven-dimensional
billiard. And their §5.9 realises $E_8$ inside the icosians: simple roots (5.69) in
$\mathbb{I} \cup \tau\mathbb{I}$ with the inner product $(a, b)_\tau := x$ where
$a\bar b + b\bar a = x + \tau y$ — the rational part of a $\mathbb{Z}[\tau]$-valued form —
"$a_4, a_5, a_6, a_7$ belong to $\tau\mathbb{I}$ constituting the second half of the 240 $E_8$
roots." Receipt 84 §2 builds it: their eight simple roots give the $E_8$ Cartan matrix under
$(\cdot,\cdot)_\tau$, reflections generate exactly $240$ roots with $(a, a)_\tau = 2$ for all of
them, and the quaternion norms $a\bar a \in \mathbb{Z}[\tau]$ split as

$$120 \text{ roots with } N(a) = 1 \quad\text{and}\quad 120 \text{ roots with } N(a) = \tau^2 = \tau + 1,$$

ratio $\varphi^2$ — **the two shells of the Elser-Sloane fold of §4.5.2c, in Feingold-
Kleinschmidt-Nicolai's coordinates.** Their involution $*$ maps the $N = 1$ shell to itself
($120/120$) and the $N = \tau^2$ shell entirely out of the root set ($0/120$, to
$N = \sigma^2$): the Galois face lives on the norm field, not on the lattice, exactly as found
for the conjugate projection $\bar R$ in §4.5.6 point 5. So the rung De Clerck-Hartnoll-Yang
name as next is $\mathbb{Q}(\sqrt5)$-arithmetic, its group carries our Galois involution as an
outer automorphism, and its authors' own $E_8$ is our fold. *[theorem]* for FKN's table and for
the shell split; *[identification]* for the match with the framework's reading of the fold.
Two honest limits. First, the "non-commutative prime factorisation" they name as the obstacle
is what Brandt's groupoid (1943) was invented for, and the Brandt matrices are its Hecke
operators — but *our* object is the ideal-class set of a definite order, which is
Jacquet-Langlands-dual to $\mathrm{GL}_2(\mathbb{Q})$, i.e. to the $\mathcal{H}^2$ rung, not to
$\mathcal{H}^5$; the object nobody has built is $\mathrm{PSL}_2(\mathcal{O}_{167,\infty})$
acting on $\mathcal{H}^5$. Second, FKN construct the group and the domain; the Wheeler-DeWitt
quantisation on $\mathcal{H}^5/\mathrm{PSL}_2(\mathbb{I})$ — the odd Maass forms, the
$L$-functions, the primon gas — is what De Clerck-Hartnoll-Yang call the next step and is
undone. The correction to the ladder paragraph of §4.5.5 is made below.

**(x) Two corners, one universe — and the three cells the flow sheds (receipt 86).**
Hartnoll-Yang's eq. (3) solved for $\beta_1 = \beta_2 = \beta_3$ gives $x = \tfrac12$,
$y = \tfrac{\sqrt3}{2}$ and nothing else: **every isotropic universe has shape modulus $\rho$,
$j = 0$, whatever its $(\kappa, \lambda, r)$** *[theorem, symbolic]*. So a Turok cosmology carries
two $j$-invariants — $j = 0$ from its spatial shape, and $j(x)$ from the torus of its time
dependence — and for the flat universe, $x = 0$, the second is $1728$. The two corners of the
billiard are the two moduli of **one** universe, the flat radiation-dominated CPT-symmetric
universe of Boyle-Finn-Turok 2018: $\rho$ from space, $i$ from time. And the extra automorphism
at each corner is a named operation. At $\tau = i$ it is multiplication by $i$ on the time lattice
$\mathbb{Z}[i]$, $\eta \mapsto i\eta$, the Wick rotation: the flat universe is the *only* one
whose complex-time torus the Wick rotation maps to itself, which is the structural form of
Boyle-Turok-Vaibhav's insistence that the correct continuation is the conformal one. At
$\tau = \rho$ the stabiliser in $\mathrm{PGL}_2(\mathbb{Z})$ is generated by the two symmetry-wall
reflections, and receipt 86 shows them acting on Hartnoll's variables as $\beta_1 \leftrightarrow
\beta_2$ (reflection in $\operatorname{Re}\tau = \tfrac12$) and $\beta_2 \leftrightarrow \beta_3$
(reflection in $|\tau| = 1$): the group $S_3$ permuting the three scale factors, the Weyl group of
$A_2$. Isotropy's residual symmetry is the permutation of the three axes. That is the same
enhancement as the first link of §4.1's chain — three equal spins give $U(3)$ — read on the
billiard: three equal scale factors give the Weyl group of $\mathrm{SU}(3)$ as the stabiliser of
the corner, and the framework's colour $C_3 \subset S_3$ is its cyclic part. *[theorem]* for the
moduli and the stabiliser; *[identification]* for colour.

*So the identification that (i) rested on dissolves.* Turok's time modulus and Hartnoll's shape
modulus need not be one number; they are two numbers, and the framework's two special cells are
exactly those two: vertex 0 ($j = 1728$, $|\mathrm{Aut}| = 4$, Eichler weight 2) is the time
modulus of the flat universe and vertex 11 ($j = 0$, $|\mathrm{Aut}| = 6$, weight 3) is its space
modulus. What remains an identification is only that the cells *are* the moduli — the reading the
chapter has carried since §4.1.

*The shed three.* Receipt `experiments/sage/ch04_substrate/236i_surgery_decomposition.sage`, rerun
today: the normalised Ricci flow collapses the pendant edges $(0,1)$, $(2,11)$, $(9,12)$ and the
triangle edge $(7,8)$, leaving a twelve-vertex core (determinant $21$, one self-loop at vertex 14)
and three isolated vertices $\{0, 11, 12\}$. Receipt 86 identifies the four distinguished vertices
by their $T_2$ self-loop count and Eichler weight against the $2$-isogeny graph built directly on
$j$-invariants over $\mathbb{F}_{167^2}$ with the explicit level-2 modular polynomial
($\Phi_2(1728, 1728) = 0$ and $\Phi_2(1728, 287496) = 0$ as checks); each of the four
(loops, weight) pairs occurs once, so the matching is forced:

| vertex | $T_2$ loops | weight | $j \bmod 167$ | $j$ | CM order | Turok $x$ | where on the billiard |
|---|---|---|---|---|---|---|---|
| 0 | 1 | 2 | 58 | 1728 | $\mathbb{Z}[i]$, $D = -4$ | $0$ (flat) | corner $i$ — the time modulus |
| 11 | 0 | 3 | 0 | 0 | $\mathbb{Z}[\omega]$, $D = -3$ | $3$ | corner $\rho$ — the space modulus |
| 12 | 2 | 1 | 132 | $-3375$ | $D = -7$ | $63/16$ | wall $\operatorname{Re}\tau = \tfrac12$, $\beta_1 = \beta_2$ |
| 14 | 1 | 1 | 151 | 8000 | $\mathbb{Z}[\sqrt{-2}]$, $D = -8$ | $8$ | stays in the core |

with $\operatorname{tr} B_2 = 1 + 0 + 2 + 1 = 4 = H(8) + 2H(7) + 2H(4)$ as in (iv). **The three
cells the flow sheds are Turok's three smallest-discriminant CM cosmologies** — the two corners,
which are the space and time moduli of his flat universe, and the $D = -7$ universe on the
$\beta_1 = \beta_2$ wall. The surgery $15 = 12 + 3$ of §4.6.6 now reads: the geometry keeps
twelve cells and sheds the three CM universes; the $D = -8$ cell, with one loop, stays.
*[computation]* for every entry; the reading of the shed three as "the CM universes" is, again,
only the identification that cells are moduli.

*And the third shed cell carries the golden sector's Frobenius (receipt 87).* The golden pair
has trace $t = -1$, so its sector Frobenius polynomial at $q = 2$ is $X^2 - tX + q = X^2 + X + 2$,
of discriminant $-7$ — §14.6.2's $\Delta_{\mathrm{Hash}}$ — with roots $(-1 \pm \sqrt{-7})/2$ of
norm $2$ in the maximal order $\mathbb{Z}[(1+\sqrt{-7})/2]$. Up to sign those are the *only*
elements of norm $2$ in that order: the two degree-2 endomorphisms of the $D = -7$ curve, hence the
two $T_2$ self-loops of vertex 12, $B_2(167)_{12,12} = 2$. So the electromagnetic-frequency
Frobenius of the chirality sector lives in the endomorphism ring of the third shed cell, Turok's
$D = -7$ universe on the $\beta_1 = \beta_2$ wall, and the frustration $b = 7 = |\Delta_{\mathrm{Hash}}|$
of §4.5 is that cell's discriminant. The three shed cells are then: the time modulus of the flat
universe, its space modulus, and the cell whose endomorphisms are the golden pair's Frobenius.
*[theorem]* for the polynomial identity and the loop count; *[identification]* for the reading.

**(xi) The two Wick faces have disjoint support — and the odd sector vanishes at the corners on
both sides (receipt 89).** The framework has two operations it has called the Wick rotation: the
Galois conjugation $\sqrt5 \to -\sqrt5$ on the golden pair (§4.5.2c), and now, from (x), the
automorphism $\eta \mapsto i\eta$ of the time cell. Are they one involution on the module or two?
The golden eigenvectors, exact in $\mathbb{Q}(\sqrt5)^{15}$:

$$v_{1/\varphi} = (0,0,0,0,\ 1,\ 0,\ -1,\ -\tfrac{1}{\varphi},\ \tfrac{1}{\varphi},\ 0,0,0,0,0,0), \qquad
  v_{-\varphi} = (0,0,0,0,\ 1,\ 0,\ -1,\ \varphi,\ -\varphi,\ 0,0,0,0,0,0),$$

Galois conjugates of each other, **supported on exactly four cells $\{4, 6, 7, 8\}$** and zero on all
four CM cells — the time cell $0$, the space cell $11$, the $D = -7$ cell $12$ and the $D = -8$ cell
$14$. The sheet swap $U$ is a signed permutation fixing every rational cell, $U_{00} = U_{11,11} =
U_{12,12} = U_{14,14} = 1$. So $\eta \mapsto i\eta$ acts where the golden pair is zero, and
$\sqrt5 \to -\sqrt5$ acts where the time cell is absent: **two faces, disjoint supports, not one
involution.** *[computation, exact]*. Two further facts the vectors carry. The chirality sector is a
four-cell excitation, $\sigma_1 = 4$ cells, with amplitudes $\pm 1$ and $\pm\varphi$, and the two
cells carrying $\pm\varphi$ are $7$ and $8$ — the endpoints of the one triangle edge the Ricci flow
kills. And the statement "the root-number-odd sector vanishes at the CM cells" is, on Hartnoll's
side, his Dirichlet condition: the odd Maass forms vanish on the walls and hence at the elliptic
points. On the cover at 167 the elliptic points have become the CM cells, and the root-number-odd
sector — the golden pair — vanishes there exactly. **The odd sector vanishes at the orbifold points
on both sides of the seam**: a theorem on $X(1)$, a computation on the graph. For the photon the
right eigenvector is $\mathbf{1}$ on every cell and the stationary measure of $P = B/3$ is $1/w$,
putting mass $\tfrac12$ and $\tfrac13$ — that is, $2/|\mathrm{Aut}|$ — on the corners. *[theorem]*
for Hartnoll's side; *[computation]* for ours; *[identification]* for reading the two as one
statement.

**(xii) The quaternionic rung, scoped from the source (receipt 90; FKN §5.8 read in full).** The
even Weyl group of $A_4^{++}$ is $\mathrm{PSL}_2^{(0)}(\mathbb{I})$ over the icosians; its Dynkin
diagram (their fig. 13) is the affine pentagon $0\!-\!1\!-\!2\!-\!3\!-\!4\!-\!0$ with the
over-extension node $-1$ attached to node $0$: six simple reflections, six walls of the
seven-dimensional BKL billiard in $\mathcal{H}^5$, five of them the affine $A_4$ pentagon. The finite
Weyl group $W(A_4) = S_5$ is realised by $\mathrm{diag}(\varepsilon, \bar\varepsilon)$ and
off-diagonal matrices over the 120 icosian units (their 5.64), and the $A_4$ root lattice is
$Q_{A_4} = \{z \in \mathbb{I} : z^* = \bar z\}$ (their 5.66). Verified: the icosian units are closed
under multiplication and their orders modulo $\pm1$ are $\{1 : 2,\ 2 : 30,\ 3 : 40,\ 5 : 48\}$, so
the elliptic elements of the rung have orders $1, 2, 3, 5$; exactly $20$ icosian units satisfy
$z^* = \bar z$, the $20$ roots of $A_4$; FKN's four simple units (5.62) have Gram matrix equal to the
$A_4$ Cartan matrix and highest root $\theta = \tfrac12(1 - \tau j - \sigma k)$ of norm $1$.
*[theorem; computation for the checks]*. What is new against the $\mathcal{H}^2$ rung: **corners of
order 5**, which $\mathrm{PSL}_2(\mathbb{Z})$ does not have, and $5 = S$ is the ramified prime of
$\mathbb{Q}(\sqrt5)$, the framework's weak frequency. The isotropic point of the 7d billiard — all
scale factors equal — is the corner where the five affine walls meet, with stabiliser containing
$S_5$; on the $\mathcal{H}^2$ rung the same point had stabiliser $S_3$ and gave colour in (x).

*What a Deuring-type criterion would need, and the data for it.* On $X(1)$, Condition 1 says the
corners of order $2$ and $3$ leave the level-$p$ cover exactly when $p$ is nonsplit in
$\mathbb{Q}(i)$ and $\mathbb{Q}(\zeta_3)$. The analogous statement for the icosian rung — that the
elliptic elements of order $n$ have no fixed points on the level-$p$ cover of
$\mathcal{H}^5/\mathrm{PSL}_2(\mathbb{I})$ iff $p$ is nonsplit in the field of the $n$-torsion — is
a **hypothesis**, not proved here. The data it would use:

| $p$ | $\mathbb{Q}(\sqrt5)$ | $\mathbb{Q}(\zeta_3)$ | $\mathbb{Q}(i)$ | $\mathbb{Q}(\zeta_5)$ |
|---|---|---|---|---|
| 23 | inert | inert | inert | inert |
| 67 | inert | split | inert | inert |
| 107 | inert | inert | inert | inert |
| **167** | **inert** | **inert** | **inert** | **inert** |
| 173 | inert | inert | split | inert |
| 181 | split | split | split | split |
| 197 | inert | inert | split | inert |
| 263 | inert | inert | inert | inert |
| 349 | split | split | split | two primes, $f = 2$ |

At 167 every torsion field of the rung is inert. And the four levels at which both
$\mathcal{H}^2$ corners vanish — $23, 107, 167, 263$, the $p \equiv 11 \pmod{12}$ levels of
Condition 1 — are also the levels inert in $\mathbb{Q}(\sqrt5)$ and $\mathbb{Q}(\zeta_5)$ in this
range, so if the hypothesis holds the elliptic term of the quaternionic rung vanishes at exactly
the same four levels. *[computation]* for the table; *[open]* for the criterion. What remains
undone, as De Clerck-Hartnoll-Yang say: the Wheeler-DeWitt eigenmodes on
$\mathcal{H}^5/\mathrm{PSL}_2^{(0)}(\mathbb{I})$, their $L$-functions, their primon gas.

**(xiii) What the flow sheds at every level: only CM cells (receipt 88).** The Ollivier-Ricci flow
of receipt 236j, same function and parameters, run at the seven framework levels, with every shed
vertex identified by its fingerprint — the $T_2, T_3, T_5, T_7$ self-loop counts and the Eichler
weight — against the module indexed by $j$-invariants (Brandt module and $j$-module have the same
$T_2$ spectrum and the same fingerprint multiset at all seven levels), and the thirteen
class-number-one CM $j$-invariants reduced mod $p$ and located on the graph:

| $p$ | dim | corners present | dead edges | shed | shed cells, by $D$ | Turok $x$ | CM cells kept |
|---|---|---|---|---|---|---|---|
| 23 | 3 | both | 1 | 1 | $-3$ | $3$ | $-4, -8, -12, -16, -27$ |
| 67 | 6 | $1728$ only | 1 | 0 | — | — | $-4, -16, -19, -67, -163$ |
| 107 | 10 | both | 0 | 0 | — | — | $-3, -4, -11, -12, -16, -19, -27, -163$ |
| **167** | 15 | both | 4 | 3 | $-3, -4, -7$ | $3,\ 0,\ 63/16$ | $-8, -11, -12, -16, -19, -27, -28$ |
| 197 | 17 | $0$ only | 6 | 2 | $-3, -8$ | $3,\ 8$ | $-11, -12, -27, -67$ |
| 263 | 23 | both | 4 | 2 | $-3, -4$ | $3,\ 0$ | $-8, -11, -12, -16, -27, -43$ |
| 349 | 29 | neither | 6 | 2 | $-7, -28$ | $63/16$, — | $-8, -11, -43, -163$ |

Three statements the table supports and one it refutes. **Every vertex the flow sheds, at every
level, is a class-number-one CM cell**: ten shed vertices across seven levels, no exception
*[computation]*. **The space corner $j = 0$ is shed at every level where it is present and the
flow sheds anything** — $23, 167, 197, 263$, four of four — and the time corner $j = 1728$ at both
non-degenerate such levels, $167$ and $263$ *[computation]*. The two levels that shed nothing,
$67$ and $107$, are the ones §4.6.6 already calls "already geometric", and at $107$ both corners
are present and kept — so the corners are not shed *because* they are corners; they are shed
when the flow sheds, and then first. What the table refutes is the guess that the flow sheds in
discriminant order: it does at $167$ ($-3, -4, -7$, the three smallest present), $197$ and $263$,
but at $349$ it sheds $-7$ and $-28$ — the maximal order and the conductor-2 order of the same
field $\mathbb{Q}(\sqrt{-7})$ — and keeps $-8$. So the law is "only CM cells", not "smallest
first". Read with (x): at the vacuum level the geometry keeps twelve cells and sheds the space
modulus, the time modulus and the $D = -7$ universe; at the muon level it sheds exactly the two
moduli; at the electron level, which has no time corner, it sheds the space modulus and the
$D = -8$ universe ($x = 8$); at the tau level, which has neither corner, it sheds the two
$\mathbb{Q}(\sqrt{-7})$ cells. *[computation]* throughout; the reading of shed CM cells as Turok's
universes is the identification of (x).

**(xiv) The scan: every prime level below 400, and three weights (receipts 93, 94, 95).** The seam
invariants at all 76 prime levels $5 \leq p < 400$, with the weight-2 Brandt data, the weight-4 and
weight-6 cuspidal spaces from modular symbols, and the Ricci flow of 236j run at every level with each
shed vertex identified as in (xiii). The full table is `_out/95_merged_seam_table.{md,csv}` (34 columns);
the compact form for the framework levels, their genus-14 companions and the controls that misbehave:

| $p$ | mod12 | g | H | trU | Nminus | golden | in_s5 | in_z5 | dimS4 | w+_4 | w-_4 | dimS6 | w+_6 | w-_6 | core | shed | shed_kinds |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 23 | 11 | 2 | 3 | 3 | 0 | True | True | True | 5 | 4 | 1 | 9 | 3 | 6 | 2 | 1 | CM-3 |
| 47 | 11 | 4 | 5 | 5 | 0 | False | True | True | 11 | 8 | 3 | 19 | 7 | 12 | 5 | 0 |  |
| 59 | 11 | 5 | 6 | 6 | 0 | False | False | False | 14 | 10 | 4 | 24 | 9 | 15 | 6 | 0 |  |
| 67 | 7 | 5 | 6 | 2 | 2 | True | True | True | 16 | 9 | 7 | 28 | 13 | 15 | 6 | 0 |  |
| 107 | 11 | 9 | 10 | 6 | 2 | True | True | True | 26 | 16 | 10 | 44 | 19 | 25 | 10 | 0 |  |
| 127 | 7 | 10 | 11 | 5 | 3 | False | True | True | 31 | 18 | 13 | 53 | 24 | 29 | 8 | 3 | CM-4 pair(9<->10) pair(10<->9) |
| 167 | 11 | 14 | 15 | 11 | 2 | True | True | True | 41 | 26 | 15 | 69 | 29 | 40 | 12 | 3 | CM-4 CM-3 CM-7 |
| 173 | 5 | 14 | 15 | 7 | 4 | False | True | True | 43 | 25 | 18 | 71 | 32 | 39 | 11 | 4 | CM-12 CM-27 CM-7 CM-3 |
| 181 | 1 | 14 | 15 | 5 | 5 | False | False | False | 45 | 25 | 20 | 75 | 35 | 40 | 11 | 4 | pair(5<->9) pair(9<->5) CM-28 CM-7 |
| 191 | 11 | 16 | 17 | 13 | 2 | True | False | False | 47 | 30 | 17 | 79 | 33 | 46 | 15 | 2 | CM-4 CM-3 |
| 193 | 1 | 15 | 16 | 2 | 7 | False | True | True | 48 | 25 | 23 | 80 | 39 | 41 | 14 | 2 | pair(3<->8) pair(8<->3) |
| 197 | 5 | 16 | 17 | 5 | 6 | False | True | True | 49 | 27 | 22 | 81 | 38 | 43 | 15 | 2 | CM-8 CM-3 |
| 251 | 11 | 21 | 22 | 14 | 4 | True | False | False | 62 | 38 | 24 | 104 | 45 | 59 | 18 | 4 | CM-4 CM-16 CM-3 CM-7 |
| 263 | 11 | 22 | 23 | 13 | 5 | False | True | True | 65 | 39 | 26 | 109 | 48 | 61 | 21 | 2 | CM-4 CM-3 |
| 349 | 1 | 28 | 29 | 7 | 11 | False | False | False | 87 | 47 | 40 | 145 | 69 | 76 | 27 | 2 | CM-28 CM-7 |
| 383 | 11 | 32 | 33 | 17 | 8 | True | True | True | 95 | 56 | 39 | 159 | 71 | 88 | 30 | 3 | CM-4 CM-7 CM-3 |

`Nminus` is the root-number-odd dimension at weight 2; `w±_k` the Atkin-Lehner split of $S_k$; `core`,
`shed` the surgery; `shed_kinds` the identification (`CM-D` forced by a unique fingerprint;
`pair(a<->b)` a Frobenius-conjugate pair).

*The law of the flow, on 76 levels.* Ninety-nine cells are shed in all. Ninety-three are forced
class-number-one CM cells; the remaining six form three Frobenius-conjugate pairs, at $127$, $181$ and
$193$; none is unpaired. **At every level the shed set is invariant under the sheet swap** — it is a
union of rational CM cells and conjugate pairs *[computation, 76/76]*. Thirty-one levels shed nothing:
every prime below $113$ except $23$, and $157, 277, 337, 373$. The CM discriminants shed, by frequency:
$-3$ and $-4$ twenty-five times each, $-7$ twenty-four, then the conductor-2 orders $-16, -28, -12$
(six, six, five), and $-27$, $-8$ once each. Turok's two corners and his $D = -7$ universe are what the
geometry sheds, at almost every level that sheds anything; the ambiguity of (xiii) about discriminant
order is settled — there is no such order, only the invariance.

*Condition 1 at every weight.* $\dim S_4(\Gamma_0(p))$ equals the elliptic-free formula
$(k-1)(g-1) + (k-2)$ at exactly the nineteen primes $\equiv 11 \pmod{12}$, which are exactly the
nineteen at which both corners are cells; everywhere else the corners add $\lfloor k/4\rfloor\nu_2 +
\lfloor k/3\rfloor\nu_3$; the full formula matches at all 76 levels at weights 4 and 6
*[computation]*. So the vanishing of the elliptic term at $167$ is a statement about every weight at
once, not about weight 2.

*The golden field is a weight-2 phenomenon, and it has four shapes.* At weight 2, $\mathbb{Q}(\sqrt5)$ is
a $T_2$ Hecke field at fifteen levels, $\mathbb{Q}(\sqrt2)$ at six, $\mathbb{Q}(\sqrt{13})$ at two, and no
other quadratic field occurs; $\mathbb{Q}(\sqrt3)$ and $\mathbb{Q}(\sqrt7)$ never at weight 2. The
$\mathbb{Q}(\sqrt5)$ orbits of $a_2$ take exactly four forms — $x^2 + x - 1$ (roots $1/\varphi, -\varphi$,
the golden pair, at $23, 67, 107, 167, 191, 199, 251, 383$), $x^2 - x - 1$ (at $31, 211, 313$),
$x^2 + 3x + 1$ (roots $-\varphi^{\pm 2}$, at $67, 73, 103, 193$) and $x^2 - 5$ (at $227$) — and that is
forced: a weight-2 Hecke field is totally real, $|a_2| \leq 2\sqrt2$ by Deligne, and the elements of
$\mathbb{Z}[\varphi]$ with both conjugates inside that bound are $\pm\varphi^{\pm1}$, $\pm\varphi^{\pm2}$
and $\pm\sqrt5$. Why $\mathbb{Q}(\sqrt5)$ dominates is a heuristic reading of the count: it is the real
quadratic field of smallest discriminant. At weight 4 the field recurs at one level only, $59$; at
weight 6 nowhere below 400; at weight 4 the recurring field is $\mathbb{Q}(\sqrt{17})$ (four levels).
*[computation; the "smallest field" reading is heuristic]*

*The odd sector across weights.* With $\varepsilon = i^k w_p$, the root-number-odd dimension at
$167$ is $2, 15, 29$ at weights $2, 4, 6$, fractions $0.14, 0.37, 0.42$ of the space, rising toward
one half as the Atkin-Lehner signs equidistribute; the same at every level. So the two-dimensional odd
sector — the golden pair, the arrow-of-time carrier of (ii) — is a **weight-2 anomaly**, and the Ogg
primes' empty odd sector (the thermal prime $47$ among them) is likewise weight-2 only: at weight 4
they have $3$ and at weight 6 $7$ odd forms. One closed form, special to $167$: $w^-_4 = 15 = H(167)$
because $\dim S_4 = 3g - 1$ and $\operatorname{tr} W_{167} = h(-167) = 11$ give $(3g - 1 - h)/2 = g + 1$
exactly when $g = h + 3$, which holds at $167$ and not at $263$. *[computation]*

**(xv) The two boundary conditions coincide on the shed cells (receipt 96).** Hartnoll-Yang's quantum
theory of the singularity is spanned by odd Maass forms with $\Psi = 0$ on the walls, imposed because the
BKL potential is infinite there; even forms and the Eisenstein series carry no such condition.
Tzanavaris-Boyle-Turok derive $K^i{}_j \mu_t \to 0$ on the singular surface from the action, and the
letter's §8 names "a proof that they coincide on some model" as worth more than either. On the operator
they do coincide, on the cells the flow sheds. (a) Sector by sector at the four corner cells $0, 11, 12,
14$: the sheet-swap-odd sector vanishes exactly (receipt 89, restated); the photon has amplitude $1$;
every one of the twelve even cuspidal modes is nonzero, with relative amplitudes $|v_c|/|v|$ ranging from
$0.003$ to $0.62$ and none below $10^{-9}$. Dirichlet for the odd sector only — Hartnoll's split to the
letter. (b) Along the flow of 236j, the extrinsic-curvature density of each corner cell's attachment,
$\kappa(e)\,w(e)$ on the four dead edges $(0,1), (2,11), (7,8), (9,12)$, runs from $0.67, 0, 0.33, 0$ at
step $0$ to below $10^{-15}$ by step $1050$ and to exactly $0$ by step $1200$: the discrete form of
$K\mu_t \to 0$, at exactly the cells where (a) holds. **The CPT-symmetric universe is not a state in the
BKL Hilbert space; it is its boundary condition**, which Turok's action principle derives and Hartnoll
imposes by hand. *[computation]* for both halves; the sentence is the reading.

*What the fifteen are, read from Turok's side.* Every supersingular cell is the reduction of a CM curve
(Deuring lifting, a theorem), hence of a cosmology of his family with real or complex parameter. Then the
photon, the all-ones vector, is the equal-weight superposition of all fifteen CPT-symmetric universes; the
arrow-of-time sector is a four-universe superposition with golden weights $(1, -1, \pm\varphi, \mp1/\varphi)$
on cells $\{4, 6, 7, 8\}$, zero on every CPT-fixed universe; and the flow — gravity, in this chapter's
reading — is what sheds the special universes and leaves the FCC shell. Hartnoll-Yang's §7.3 asks for a
finite number of points, truncated energies, a tensor product over points and an RG to Einstein; the
module supplies all four, and the points are Turok's universes. *[identification, on a theorem]*.

*Direction, stated (2026-09-05; Damour–Henneaux–Nicolai 2003 filed as `Refs/papers/dhn2003`).* Two
precisions on the last sentence of (xv). First, Hartnoll–Yang's §7.3 is a suggestion in their outlook —
"this picture *suggests* that Einstein's equation emerges as a renormalisation group flow away from the CQM" —
not a result, and the "points" of their tensor product are spatial points, each carrying its own automorphic
state; reading the fifteen cells as those points is the identification, not a theorem. Second, the direction
is reversed relative to their words. Their decoupled CQM at the singularity is "directly the UV fixed point",
and its sharp walls are exactly the dead corner edges of receipt 96 — the *endpoint* of the flow at $t \to
\infty$, which this chapter and §11.6.7 call the IR fixed point (Friedan). So "the flow is their RG away from
the CQM" holds only with the flow run backwards, from the twelve-cell core out to the full graph; which
direction is physical is open — and the answer depends on the criterion: by *coupling* (points decoupled at
the singularity) the flow runs toward their UV; by *arithmetic* (automorphic objects at the UV) the full graph
is the UV and the flow runs toward geometry, as this chapter has said. The two criteria disagree on our
object; the letter's §7c records the same tension against Turok's Wetterich flow, and question 33 puts it to
Hartnoll.

*Properly (same night, after the audit).* The two criteria disagree because the identification they were
trying to save — "their RG is our flow", items (ii), (ix), (xv) — compares two different kinds of flow.
Hartnoll–Yang's RG is a flow of *interactions between spatial points* on a fixed arithmetic object: their UV
fixed point is the tensor product of decoupled points, each an automorphic state on $X(1)$, and Einstein is what
couples them. Our Ricci flow is a *deformation of the arithmetic object itself* — the edge weights of the
level-167 isogeny graph — and it decouples exactly three cells of fifteen and never the twelve of the core
(receipts 88, 94: at all 76 levels the shed set is a few CM cells). There is no moment of the flow, in either
direction, at which all cells are decoupled, so their UV fixed point has no counterpart on it; the UV/IR label
on the flow's time is undefined until a scale is attached to it, which no receipt does. What *is* receipted is
narrower and exact: the flow ends in the state in which the three CM cells satisfy Turok's free-boundary
condition and Hartnoll's Dirichlet condition (receipt 96) — a *partial* CQM on precisely the cells that are
Turok's universes. The counterpart of their *dynamics* on our side is not the flow at all but the spectrum of
$H = 3I - B$, the Laplacian of the tree quotient, whose eigenvalues in the series language are the end-of-time
energies of §11.1 (receipt 97) at the place $2$; the level-167 counterpart of their archimedean states is the
weight-0 Maass spectrum of $\Gamma_0(167)\backslash\mathbb{H}$, a different spectral problem from the weight-2
one the module carries, and not computed here. Accordingly "their RG is our flow" is held as a reading with a
stated obstruction, and question 33 to Hartnoll is whether a partial CQM — some points decoupled, the rest not
— means anything in his picture. *[the obstruction is a fact about the two objects; the rest is the reading]*
Damour–Henneaux–Nicolai (§5.2) put Einstein's equations before the BKL limit in the wall coefficients
$c_A(Q, P)$ and in the spatial gradients that couple neighbouring points — "it would make no sense to speak of
a billiard motion prior to this limit" — neither of which the module carries; §11.6.8d's continuum limit is
where they would enter. One naive shape that would have made the flow a wall-sharpening in disguise — the
corner edges decaying at rates in the ratios of the wall forms $e^{-2\rho w_A(\gamma)}$ — fails: the four dead
edges $(0,1), (2,11), (7,8), (9,12)$ decay at $0.0335, 0.0355, 0.0352, 0.0333$ per step, one rate within $7\%$,
while Hartnoll–Yang's $\beta(\tau)$ at the four cells gives four different wall patterns ($i$: one symmetry wall
open; $\rho$: only the curvature wall; $D = -7$: two equal walls; $D = -8$: two symmetry walls) — receipt
`11_qm_brandt_arithmetic/sage/106_dead_edge_decay_rates_vs_wall_forms.sage`. *[computation — registered
negative]* *[their words; the reading is ours]*

**(xvi) The $\alpha$ digit system evaluates the vacuum series on the characters of the two corners
(receipt 98).** The $\mathbb{Z}/12 = \mathbb{Z}/4 \times \mathbb{Z}/3$ DFT that defines the constraint
matrix $A$ of §6.4 is the character group of $SL_2(\mathbb{Z})^{\mathrm{ab}}$, and $SL_2(\mathbb{Z}) =
\mathbb{Z}/4 *_{\mathbb{Z}/2} \mathbb{Z}/6$ is generated by the stabilisers of the two corners $i$ and
$\rho$ — in this subsection's reading, the time torus and the spatial shape of the flat CPT-symmetric
universe (item (x)). The six value rows of $A$ are exactly the characters that factor through one
corner and are trivial on the other's rotation: four on $i$ (the photon triple and the gauge scalar),
three on $\rho$ (the colour pair, with $g(1)$ shared); the two derivative rows sit on the centre
$\pm 1$ both corners share. The digit reflection $c_k \to (-1)^k c_k$ is $-1 = S^2$, the Wick map
$c_k \to i^k c_k$ is $S$. GAP: $SL_2(\mathbb{Z})^{\mathrm{ab}} = [3, 4]$, $T \mapsto 1$, $S \mapsto 9$,
$ST \mapsto 10$; the row identities are exact in $\mathbb{Q}(\zeta_{12})$ and the "trivial on"
statements hold for all twelve characters. Photon and gauge scalar on the time corner, colour on the
space corner ($\mathbb{Z}/3 \subset S_3$, item (x)), the Pythagorean pair on what they share.
*[theorem]* for the group facts; *[computation]* for the rows; *[identification]* for the corner
reading. The eight right-hand integers are not derived by it (§6.4.2, `open:c3-rhs-closed-form`); what
it derives is the set of rows, and why the colour channel is mod 3 and not mod 6.

**(xvii) The four force frequencies are the four ramified primes of the seam's rings (receipt 108).** The seam
distinguishes four rings at 167: the time cell's $\mathbb{Z}[i]$ ($D = -4$), the space cell's
$\mathbb{Z}[\omega]$ ($D = -3$), the third shed cell's $\mathbb{Z}[(1+\sqrt{-7})/2]$ ($D = -7$), and the golden
field $\mathbb{Q}(\sqrt5)$ ($D = 5$) of the sheet-swap-odd sector. Their ramified primes are $2, 3, 7, 5$ — the
framework's electromagnetic, strong, gravitational and weak Hecke frequencies (Chapter 9 §9.2.4). On the
module this is visible cell by cell: the Brandt self-loop $B_q[v,v]$ at a CM cell counts the principal ideals of
norm $q$ in its ring, so a ramified prime gives exactly one loop, a split prime two, an inert prime none, and the
table is exact at every cell and every $q$:

| cell | ring | $q=2$ | $q=3$ | $q=5$ | $q=7$ | $q=11$ | $q=13$ | ramified |
|---|---|---|---|---|---|---|---|---|
| $0$ (time) | $\mathbb{Z}[i]$ | **1** | 0 | 2 | 0 | 0 | 2 | $2$ = EM |
| $11$ (space) | $\mathbb{Z}[\omega]$ | 0 | **1** | 0 | 2 | 0 | 2 | $3$ = strong |
| $12$ | $\mathbb{Z}[(1+\sqrt{-7})/2]$ | 2 | 0 | 0 | **1** | 2 | 0 | $7$ = gravity |
| $14$ (kept) | $\mathbb{Z}[\sqrt{-2}]$ | 1 | 2 | 0 | 0 | 2 | 0 | $2$ |
| — (no cell) | $\mathbb{Z}[\varphi]$ | — | — | — | — | — | — | $5$ = weak |

So the electromagnetic frequency is the prime at which the flat universe's time torus has its one degree-2
endomorphism ($1 + i$), the strong frequency is the prime of its isotropic shape's one degree-3 endomorphism
($\sqrt{-3}$), and the gravitational frequency is the prime of the $D = -7$ universe's one degree-7 endomorphism
($\sqrt{-7}$) — the same cell whose two degree-2 endomorphisms are the golden Frobenius at the electromagnetic
frequency (receipt 87), so the gravity cell is split at the EM prime. The weak force is the one whose ring is real
and has no cell: the golden pair vanishes on every CM cell (receipt 89), and at $q = 5$ the golden newform's
eigenvalue is $a_5 = -1$, rational — the one force frequency at which the two real places, matter and
antimatter, agree (receipt 63). The $\alpha$ digit rows sort the same way (item (xvi)): photon and gauge scalar
on the $\mathbb{Z}[i]$ corner, colour on the $\mathbb{Z}[\omega]$ corner. This extends the chapter's "weak =
golden-field ramification at $S = 5$, gravity = frustration at $b = 7$" (§4.5) to all four forces with one rule.
*[computation]* for the loop table, the ramified primes and $a_5$; *[identification]* for the force assignment;
one honest non-uniqueness: the kept cell $D = -8$ is also ramified at $2$, so among all cells the EM prime picks two
and among the shed cells one.
*Addendum (receipt 110).* The weight-$3/2$ Kohnen eigenform attached to the golden sector has coefficient
$0$ at every inert discriminant — $3, 4, 7, 8, 11, 12, \ldots$, i.e. at every cell of the vacuum — and a golden unit,
$\sqrt5$ or $2$ at every Heegner discriminant below 200. On the seam: the CM cosmologies that are cells are the zeros
of the chirality sector's half-integral form; the CM points that generate its rational points are its units. The
vanishing is Kohnen's sign condition ($w_{167}(f_6) = +1$), a theorem; the reading is ours.

**(xviii) The golden surface on the seam: the cells are the zeros, the Heegner points the units (receipts 97,
103–105, 109–111; Chapter 7 §7.3.1).** The arithmetic of the golden sector closes into one statement on this
curve. Its newform cuts out an abelian surface of rank two with points $\mathbb{Z}[\varphi]\cdot P$; the Heegner
points of that surface are, for every discriminant below 5000, the coefficients of the weight-$3/2$ Kohnen form
attached to the newform (Gross–Kohnen–Zagier, every number exact; Kohnen–Zagier to $10^{-17}$ on 59 discriminants);
and that form has coefficient zero at every discriminant inert at 167 — every CM cell of the vacuum, $D = -3, -4,
-7, -8, -11, -12, \ldots$ — by Kohnen's sign condition, since $w_{167}(f_6) = +1$. So the CM cosmologies of this
subsection, which are the cells, are the zeros of the chirality sector's half-integral form, and the CM points that
generate its rational group — the split ones, where the lepton ladder has its arithmetic home — are its units: the
vacuum is where $167$ is inert, matter where it splits. *[theorem-grade on the cited theorems; the mass reading is
Chapter 7's identification]*.

**(xix) The cell's finite-spin numbers are the seam's group orders (receipt 112; §4.1.6, §4.1.9).** The
amplitude side of this chapter starts from Arkani-Hamed–Huang–Huang and Arkani-Hamed–Huang–O'Connell: the cell is
the minimally coupled spinning particle, and at the framework's finite spin $S = n_c = 3$ its exponentiation
base is $2S = Z_B = 6$ with Gaussian correction scale $4S = Z_A = 12$. On the seam those three integers are the
orders of three groups at the isotropic corner: $S = 3 = |\langle (ST)^2\rangle|$, the rotation part of
$\operatorname{Stab}(\rho)$ — the $\mathbb{Z}/3$ inside the colour Weyl group $S_3$ of item (x); $2S = 6 =
|\langle ST\rangle| = |\operatorname{Stab}_{SL_2(\mathbb{Z})}(\rho)|$; and $4S = 12 = |SL_2(\mathbb{Z})^{\mathrm{ab}}|
= 4\cdot 6/2$, the abelianisation of the amalgam of the two corner stabilisers, which is the group whose characters
are the $\alpha$ digit rows (item (xvi)). So the Gaussian cutoff of the finite-spin amplitude and the character
count of the digit system are one $12$, and both descend from one identification already made: the cell's three
spin planes are the three-fold rotation of the isotropic corner. The identity $-x^2/(4S)$ is the second-order term
of $2S\log(1 + x/2S)$, exact *[computation]*; the reading is the identification of $S$ with the corner rotation
*[identification]*. A second parallel is recorded, not claimed: the two-term amplitude of §4.1.7, prograde
$e^{-q\cdot a}$ plus retrograde $e^{+q\cdot a}$ exchanged by the helicity flip, has the shape of the two-place
height of Chapter 7 §7.3.1, $h_1\varphi^{2n} + h_2\varphi^{-2n}$ exchanged by the Galois flip $\varphi \to
-1/\varphi$ — growing and decaying terms, one object, two projections — with the physical mass the matter-place
term as the physical impulse is the real part; no equation between $q\cdot a$ and $2n\log\varphi$ is asserted.
*Tested as a dictionary (receipt 113).* Written out and checked row by row against the exact statements both sides
already make, the parallel is consistent, and it sorts the framework's own exponents into three distinct bilinear
objects on $\mathbb{Q}(\sqrt5)$:

| amplitude side | arithmetic side | where the framework already uses it |
|---|---|---|
| helicity flip $q\cdot a \to -q\cdot a$ | Galois $\varphi \to -1/\varphi$ | §11.4.3: Galois = C |
| real part of the amplitude (impulse, AHH eq. 33) | trace $\operatorname{Tr}(x) = \sigma_1 x + \sigma_2 x$ | $\eta_B$'s $47 = L_8 = \operatorname{Tr}(\varphi^8)$ (receipt 92): both sheets |
| $\lvert A\rvert^2$ at one helicity | one-place square $\sigma_i(x)^2$ | $m_n^2 \leftrightarrow h_1\varphi^{2n}$ (§7.3.1); $G/\alpha = \varphi^{-2n_e}$ (§6.6.1) |
| sum over helicities of $\lvert A_h\rvert^2$ | full height $\operatorname{Tr}(w\,x\bar x)$ | excluded as the mass (§7.3.1, integer rungs) |
| double copy $n\cdot n$ (BCJ, gravity from gauge) | one-place square | §6.6.1: depth $2n_e = 214$ |
| "Galois double copy" $n\cdot\sigma(n)$ | norm $N(x) = \pm1$ on the ladder | §11.6.8f: $\operatorname{Tr}(z)^2 - 2N(z) = 27$ |

One naming collision surfaced and is now stated in both places: §6.6.1 and §11.6.8f both say "double copy" for two
different objects, the one-place square (BCJ's $n \cdot n$, the standard one) and the norm (a second numerator taken
to be the Galois conjugate). Under the dictionary the chiral lepton mass is a one-helicity probability, which is why
the matter-place component and not the unpolarised full height is the mass, and the baryon asymmetry's exponent is
the unpolarised trace, which is why both sheets enter it. The numerical map $q\cdot a \leftrightarrow 2n\log\varphi$
remains unfixed: the only candidate, the Gaussian factor $e^{-x^2/12}$ equalling the Planck prefactor $25/27$, gives
$x = 0.961$ with no derivation and is not claimed. *[computation for the table's arithmetic; identification for the
rows]*

**(ix) What this subsection claims, and the one thing it does not.** Claimed: one moduli
space; Turok's family on Hartnoll's walls, with the isotropic point at $j = 0$; the BKL sector
root-number-odd on all three sides, and the golden pair on ours; the photon as the removed
Eisenstein term and the carrier of $\zeta$; the Brandt trace as the elliptic term, exactly; the
walk counts as the hyperbolic term; two cusps as two sheets with an eleven-cell mirror; corners
conserved across places and the archimedean place compact; Hartnoll's RG-from-CQM as the Ricci
flow, his measure as the graph's; the quaternionic rung golden with the Galois involution
inside its modular group. Also claimed, after (x): that the two corners are the space and time moduli of the flat
CPT-symmetric universe, that the stabiliser of the space corner is the axis-permutation group
$S_3$, and that the three cells the Ricci flow sheds are the three smallest-discriminant CM
cosmologies of Turok's family; and, after (xvi), that the rows of the $\alpha$ digit constraint matrix
are the characters of the group the two corner stabilisers generate. Corrected the same night, additively: "Hartnoll's
RG-from-CQM as the Ricci flow" is held as a reading with its obstruction stated (the direction note after (xv)), and
"root-number-odd on all three sides" is a level-1 statement (the note after (ii)). Not claimed: that a supersingular cell *is* the reduction of a
cosmological modulus — that the Gaussian cell is the time torus of the flat universe and the
Eisenstein cell its spatial shape in any sense beyond the arithmetic one. That is the single
identification on which the physics of (i) and (x) rests, the chapter has carried it since
§4.1, and it is the question to put to both programmes (letter, question 31). What holds without
it: everything marked *[theorem]* above is a statement about $X(1)$, its cover, and the Brandt
graph, and stands whether or not the cells are read as universes. What it would unlock if it
holds: Turok's $a(\eta)$ for the flat universe is the lemniscatic elliptic function, its curve is
the Gaussian cell, its Wick rotation is that cell's extra automorphism, and the Brandt operator
at 167 is the finite operator on the moduli of his cosmologies at the level where the elliptic
term of the trace formula has become the operator's own diagonal. *[open]*.

**Where the argument stops, and it stops short of the reconciliation it looks like it gives.** It is tempting
to conclude that this reconciles Turok's exclusion of BKL with Hartnoll-Yang's use of it — that Turok's
cosmologies, being fixed points, are the non-chaotic configurations, so BKL is generic and his solutions are
the measure-zero exceptions. **That does not follow.** An elliptic point is fixed by an element of the
*modular group*, not by the *geodesic flow*; it is a conical singularity of the quotient, not a periodic orbit.
Nothing established here says a trajectory at such a point behaves non-chaotically, and no dynamical statement
is claimed. What is established is the location, the symmetry that puts them there, and the spectral term they
carry. *[open]* Receipt `11_qm_brandt_arithmetic/sage/81_elliptic_term_and_the_corners.sage`.

**A numerical identity, with its limits stated.** The Gegenbauer parameter for spherical
harmonics on $S^{n-1}$ is $\lambda = (n-2)/2$, which is the same expression as the Myers-Perry
equal-spin count at even $d$ (mow2014 p. 387: the rotation-plane count is the dimension of the
Cartan subgroup of $\mathrm{SO}(d-1)$). The two agree numerically at every even $n$
*[computation]*. **No common cause has been demonstrated**, and the agreement should not be read
as more than an identity of expressions until one is. Relatedly: over the cascade rungs the
Gegenbauer index takes values $3, 7, 11$ while Venkov's design strength takes $7, 3, 11$ — the
same set, transposed at $8$ and $16$. That the two coincide as sets only on the window
$\{8, 16, 24\}$ is **trivially forced** — $\lambda(n) = (n-2)/2$ increases without bound and
exceeds $11$ from $n = 32$ on — and carries no information about why the cascade terminates.

#### Verified: the parity of $H(p)$ is fixed by $p \bmod 24$

With $H(p) = \dim \mathrm{BrandtModule}(p)$ the supersingular class number, $H(p) = g(X_0(p)) + 1$
was checked against `BrandtModule` for all $53$ primes $5 \le p < 257$ *[computation]*. Over
primes $5 \le p < 20000$ ($2260$ primes) the parity of $H(p)$ is determined **without exception**
by the residue class:
$$H(p) \text{ odd} \iff p \equiv 5,\ 7,\ 13,\ 23 \pmod{24}$$
with no mixed class. This is *[theorem]*, and elementary: writing $p = 12q + r$, the classical
count gives $H = q + \varepsilon(r)$ with $\varepsilon = 0, 1, 1, 2$ for $r = 1, 5, 7, 11$, so the
parity is fixed by $q \bmod 2$ together with $r$ — that is, by $p \bmod 24$. The hand derivation
reproduces the computed table class for class. Equivalently, $H(p)$ odd $\iff$ $g(X_0(p))$ even
$\iff$ $\dim S_2(\Gamma_0(p))$ even.

All four framework primes carry odd $H$ *[computation]*:

| $p$ | $H(p)$ | $g(X_0(p))$ | $p \bmod 24$ |
|---|---|---|---|
| $167$ | $15$ | $14$ | $23$ |
| $197$ | $17$ | $16$ | $5$ |
| $263$ | $23$ | $22$ | $23$ |
| $349$ | $29$ | $28$ | $13$ |

**This is recorded as an observation, not as evidence.** The measured base rate of odd $H$ is
$1134/2260 = 0.5018$, so four out of four is $p \approx 0.063$ — one chance in sixteen, on four
primes identified before the test. It becomes a result only if the framework's own selection
criteria (the golden-cascade terminus for $167$, the lepton levels for $197/263/349$; §4.4,
Chapter 7) can be shown to *force* the residue class. That derivation is open.
*[open problem]* `open:does-golden-cascade-force-p-mod-24`.

What is worth flagging is the modulus. Venkov's trichotomy is keyed to $n \bmod 24$ over lattice
dimensions; the class-number parity is keyed to $p \bmod 24$ over primes. Whether these are the
same $24$ — the Leech dimension acting twice — is **open, with no evidence either way**.

#### Verified: the Krein signature ladder

The eigenvalue signs of $B_q(167)$ were recomputed independently of
`07_mass_spectrum/sage/36_compression_ladder_all_q.sage` and reproduce it exactly *[computation]*.
All eigenvalues are real ($\max|\mathrm{Im}| < 10^{-16}$).

| $q$ | force | signature | index |
|---|---|---|---|
| $2$ | EM | $(8^+, 7^-)$ | $1$ |
| $3$ | strong | $(9^+, 6^-)$ | $\mathbf{3}$ |
| $5$ | weak | $(8^+, 7^-)$ | $1$ |
| $7$ | gravity | $(8^+, 7^-)$ | $1$ |
| $11$ | $\beta_0$ | $(7^+, 6^-)$ | $1$ |
| $13$ | $N_+$ | $(8^+, 7^-)$ | $1$ |

Two data points deserve recording. The $q = 3$ row is the unique index-$3$ entry in the ladder;
§12.1.6 reads the index $8 - 7 = 1$ at $q = 2$ as the emergent time direction, and applying that
same reading at $q = 3$ would give three — a reading this subsection does **not** assert, since
the Chapter 12 identification was made for the EM condensate specifically. The $q = 11$ row has
$(7^+, 6^-)$ summing to $13$, not $15$: the form drops rank there, with two genuine zero modes.

#### What this subsection does not establish

Recorded explicitly so that later sections do not inherit more than was shown:

1. That $d = H(p)$ is a spacetime dimension. The Brandt module dimension is the dimension of a
   space of functions on supersingular curves; feeding it to the Myers-Perry formulae has no
   justification offered here. Any "the $15$-dimensional Brandt space is timeless and
   singularity-free" reading is unsupported.
2. That the leftover-axis parity and the singularity parity share a mechanism (both are keyed to
   $d$ parity; that is all).
3. That $\lambda = (n-2)/2$ appearing as both Gegenbauer index and spin count has a common cause.
4. That the framework primes' residue classes are anything but base-rate coincidence.
5. That the two appearances of $24$ are related.

### 4.1.4d Kerr/CFT of the cell — the chiral CFT per rotation plane, and three closed forms {#sec:kerr-cft-cell}

*(2026-09-05; receipts `11_qm_brandt_arithmetic/sage/114` and `115`; Lu–Mei–Pope 2008, arXiv:0811.2225, filed
`Refs/papers/lmp2008`; GHSS = Guica–Hartman–Song–Strominger 2009.)* The Kerr/CFT bullet above is the summary. This
subsection is the derivation, the calibration, the closed forms that fell out of it, and what they say about the cell.

**What Kerr/CFT computes.** For an extremal rotating black hole the near-horizon geometry has an
$\mathrm{SL}(2,\mathbb R) \times \mathrm U(1)^{n_s}$ isometry, one $\mathrm U(1)$ per rotation plane. Brown–Henneaux-type
boundary conditions enhance each $\mathrm U(1)$ to a Virasoro algebra, and the central charge $c_i$ of the $i$-th
Virasoro is read off the asymptotic symmetry algebra. The Frolov–Thorne temperature $T_i$ is the near-horizon limit of
the Boltzmann factor conjugate to the $i$-th angular quantum number (it is finite at extremality where the Hawking
temperature vanishes). Cardy's formula $S = \tfrac{\pi^2}{3}\, c_i T_i$ then reproduces the Bekenstein–Hawking
entropy, once for each plane. Lu–Mei–Pope give $X(r)$, $S_{\mathrm{BH}}$, $J_i$, $T_i$ and $c_i$ for the Myers–Perry
family in every dimension and verify Cardy explicitly for $d = 4, \ldots, 7$; at $d = 8$ their general formulae are
the standard Kerr/CFT assumption. Receipt 114 implements exactly their expressions (flat space, $\Xi_i = 1$), for
equal spins:

- even $d = 2n$, $n_s = n-1$ spins: $X(r) = (r^2+a^2)^{n_s} - 2Mr$; $S_{\mathrm{BH}} = \tfrac14 A_{d-2}\,(r_0^2+a^2)^{n_s}$;
- odd $d = 2n+1$, $n_s = n$ spins: $X(r) = (r^2+a^2)^{n_s}/r^2 - 2M$; $S_{\mathrm{BH}} = \tfrac14 A_{d-2}\,(r_0^2+a^2)^{n_s}/r_0$;
- both: $J_i = a A_{d-2} M/(4\pi)$; extremality $X(r_0) = X'(r_0) = 0$; $V = \tfrac12 X''(r_0)$;
  $T_i = V r_0^{2\epsilon}(r_0^2+a^2)\big/\big(4\pi a r_0 (r_0^2+a^2)^{n_s-1}\big)$ with $\epsilon = 0, 1$ for even, odd $d$;
  $c_i = 3 S_{\mathrm{BH}}/(\pi^2 T_i)$.

**Calibration.** The pipeline returns $c = 12J$ at $d = 4$ (GHSS) and $c = 6J$ at $d = 5$, equal spins, which is
Lu–Mei–Pope's explicit eq. (3.13) evaluated at $a = b$, $l^{-1} = 0$. Both reproduced exactly. *[computation]*

**The cell.** $d = 8$, three equal spins. Extremality gives $a^2 = 5 r_0^2$, i.e. $(r_0/a)^2 = 1/5 = 1/S$ — the golden
extremality of §4.1.2 recovered from $X(r)$ directly. Then

$$T_i = \frac{3\sqrt5}{2\pi}, \qquad c_i = \tfrac45\, J_i, \qquad S_{\mathrm{BH}} = \frac{2\pi}{\sqrt5}\, J_i .$$

**Three closed forms (receipt 115; exact for every $d = 4, \ldots, 16$, both parities).** Solving the extremality
conditions symbolically collapses the whole table to three identities in the extremality ratio $r_0/a$:

$$\text{(1)}\ \ S_{\mathrm{BH}} = 2\pi J_i\,\frac{r_0}{a}, \qquad
  \text{(2)}\ \ 2\pi T_i = n_s\,\frac{a}{r_0}, \qquad
  \text{(3)}\ \ c_i = \frac{12\,J_i}{n_s}\Big(\frac{r_0}{a}\Big)^2 ,$$

with (4) $(r_0/a)^2 = 1/(d-3)$ for even $d$ and $2/(d-3)$ for odd $d$. (1) and (2) are the geometric content; (3) is
Cardy applied to them. In words: **the entropy carried per unit of angular momentum in any one plane is $2\pi$ times
the extremality ratio**, and the Frolov–Thorne temperature is the inverse of that ratio, counted once per plane. For the
cell the three read

$$S_{\mathrm{BH}} = \frac{2\pi J_i}{\sqrt5}, \qquad 2\pi T_i = 3\sqrt5 = n_c \sqrt{S}, \qquad
  c_i = \frac{12}{3 \cdot 5}\, J_i = \frac{Z_A}{n_c\, S}\, J_i .$$

The golden extremality $(r_0/a)^2 = 1/S$ is therefore not only a shape parameter: it is the cell's entropy-to-spin
bookkeeping (1), its temperature (2), and the denominator of its central charge (3). Across the cascade rungs
$d = 8, 16, 24, 32$ the product $n_s (d-3)$ in the denominator of (3) runs $3\cdot5,\ 7\cdot13,\ 11\cdot21,\ 15\cdot29$
(the spin-axis tower $\{3,7,11,15\}$ of `KerrExtremalityGolden.lean` times the extremality discriminants
$\{5,13,21,29\}$; receipt 115 carries rows through $d = 16$). *[theorem-grade for (1)–(4) as identities in
Lu–Mei–Pope's formulae, Sage-exact $d \le 16$; the Cardy step at $d = 8$ is their assumption]*

**The framework reading.** $c_i = Z_A$ exactly when $J_i = n_c S = 15$ per plane. This is the same product $n_c S = 15$
that §4.1.7 lists as the fourth route to the constituent count (the $d = 32$ spin-axis echo) and that equals $H(167)$;
here it appears as the angular momentum per plane, in units of $\hbar$, at which the cell's chiral CFT has the
four-dimensional Kerr/CFT charge $12$. If the three planes each carry $J_i = 15$, the three chiral central charges sum to
$36$, the dimension-zero scalar count of Boyle–Turok and the framework's $n'_0$. Neither $J_i = 15$ nor the sum is
derived — nothing in §4.1.2–§4.1.7 assigns an angular momentum per plane to the cell — so both stay observations.
*(Answered from the thesis, 2026-09-05 late — Chapter 11 §11.6.6, "$J = \hbar$ at extremal Planck mass".)* The thesis already
quantises the cell: the extremal Kerr condition $J = GM^2/c$ at $M = M_{\mathrm{Pl}}$ gives $J = \hbar$ exactly, one quantum per
Planck-scale extremal cell *[theorem, GR]*. With the fifteen constituents of §4.1.7 the bound state carries $\sum_i J_i = 15\hbar$
*[identification]*, and the closed form then gives the **total** chiral charge $\sum_i c_i = \tfrac45 \cdot 15 = 12 = Z_A$ — Chapter 12
§12.1.3's $c = 12$ recovered from the eight-dimensional formula as the sum over the three planes, not per plane. Per plane the
equal-spin split is $J_i = 5 = S$, $c_i = 4 = \sigma_1$, and the attractor discriminant of the "if the loop holds" list is $D = -20$,
the ladder generator's, the minimal of the two quantisations. The $36$ reading needed $15$ per plane, which the thesis's quantisation
does not give, and is withdrawn as a candidate. What remains identification: that the constituents' quanta add over the planes as
$5 + 5 + 5$. The
Bekenstein–Hawking entropy at $J_i = 15$ would be $6\pi\sqrt5 \approx 42.15$. *[identification for the $J_i = n_c S$
reading; observation for the sum $36$]* **Open problem** (§4.9, "the cell's angular momentum per plane").

**Colour as the permutation of the three chiral CFTs.** At equal spins the three Virasoro algebras are exchanged by
the $S_3$ permuting the rotation planes — the Weyl group $W(A_2)$ of the colour $\mathrm{SU}(3)$ that the equal-spin
enhancement $\mathrm U(1)^3 \to \mathrm U(3)$ of §4.1.3 supplies. Three identical chiral CFTs permuted by the colour Weyl
group is the Kerr/CFT face of "three colours". *[identification]*

**The charge per unit of angular momentum (receipt 116).** Written in framework integers, $c_i/J_i = 12/(n_c S) =
\sigma_1/S = 1 - 1/S = 4/5$: the Brandt trace over the extremality. The thesis already holds this fraction twice —
as $\sin^2\theta_{\text{weak}} = \sigma_1/S$ in the Hashimoto phase table of Chapter 5 §5.3.6b, and as the norm
$N(w) = 4/5$ of the fold element in Chapter 11 §11.6.8f — so the cell's Kerr/CFT charge per quantum of spin is the
weak angle's $\sin^2$ and the fold's norm. That is exact. What follows is what a chiral CFT with $c = 4/5$ *is*, and
is tiered separately, because Cardy's regime is $J \gg \hbar$ and one quantum of angular momentum is outside it.

- A unitary CFT with $c < 1$ is a minimal model $\mathcal M(p, p+1)$, $c = 1 - 6/(p(p+1))$ (Friedan–Qiu–Shenker);
  $c = 4/5$ is $p = S = 5$, uniquely. Its Kac table has weights $\{0, 1/40, 1/15, 1/8, 2/5, 21/40, 2/3, 7/5, 13/8, 3\}$
  and exactly two modular invariants (Cappelli–Itzykson–Zuber): $(A_4, A_5)$, the tetracritical Ising model, and
  $(A_4, D_4)$, the three-state Potts model with primaries of weight $\{0, 2/5, 7/5, 3, 1/15, 2/3\}$. The Potts
  invariant is the one with a $\mathbb Z_3$ symmetry, and its $S_3$ is the colour-permutation $S_3$ of the paragraph
  above; the equal-spin cell selects it. *[theorem-grade for the classification; identification for the selection]*
- The same $4/5$ is the $\mathbb Z_k$ parafermion coset $\mathrm{SU}(2)_k/\mathrm U(1)_{2k}$, $c = 2(k-1)/(k+2)$, at
  $k = n_c = 3$; and $12/(k(k+2)) = 2(k-1)/(k+2)$ holds for $k = 3$ only ($k^2 - k - 6 = 0$), so the coincidence between
  the Kerr/CFT ratio and the parafermion charge is specific to three planes. The $\mathrm U(1)_6$ being quotiented out has
  characters $\theta_{m,6}/\eta$ with exponents $n^2/24$, $n \bmod 12$ — the discriminant form $(\mathbb Z/12, x^2/24)$
  that receipt 99 identified as the Fourier block of the $\alpha$ digit rows (Chapter 6 §6.4.7). So $\mathrm{SU}(2)_3$
  splits as (the $\alpha$ digit-row theta system) $\times$ (the cell's unit-spin chiral CFT), $c = 1 + 4/5 = 9/5$.
  *[computation for the identities; identification for the split]*
- $\mathrm{SU}(2)_3$ has quantum dimensions $(1, \varphi, \varphi, 1)$ for $j = 0, \tfrac12, 1, \tfrac32$, with
  $\varphi = 2\cos(\pi/5)$; the $j = 1$ (equivalently the Potts $\epsilon$, $h = 2/5$) sector is the Fibonacci anyon,
  $\epsilon \times \epsilon = 1 + \epsilon$, total quantum dimension $D^2 = 1 + \varphi^2 = \varphi\sqrt5$. The golden
  ratio the cell carries as its extremality reappears as the quantum dimension of its unit-spin chiral CFT's non-abelian
  sector. *[computation; the physical reading is identification]*
- The Cardy entropy at one quantum, $2\pi/\sqrt5 = 2.810$ nats $= 4.054$ bits, is *not* the $\sigma_1 = 4$ bits of the
  cascade-fold count (Chapter 12); ratio $1.0135$. Recorded as a negative.

**Ricci flow makes $15 \to 12$: the charge per spin is the surgery yield.** (Tom, 2026-09-05.) The ratio
$c_i/J_i = 12/15$ is the Ricci-flow surgery of §4.6.6 read as a fraction. The normalised Ollivier–Ricci flow on
$B_2(167)$ collapses the three bridge edges and decomposes the operator into a 12-vertex core — the FCC cuboctahedron,
$Z_A = 12$ — plus three shed vertices $\{0, 11, 12\}$, the $n_c = 3$ colour markers; the core keeps exactly $12/15 = 4/5$
of the Eisenstein (photon, all-ones) eigenvector weight, $1/15$ on each shed vertex (script
`experiments/sage/ch04_substrate/236i_surgery_decomposition.sage`, output saved 2026-09-05). So the denominator of the
Kerr/CFT charge, $n_c S = 15 = 12 + 3 = Z_A + n_c$, *is* the surgery, and $c_i = 12 J_i/(n_c S)$ reads: angular
momentum counts the ultraviolet object, one unit per constituent per plane ($J_i = 15$); central charge counts the
infrared fixed point, one unit per surviving vertex ($c_i = 12$); the flow is the map between them, and Cardy's
matching says the cell's entropy is carried by the survivors. The three shed markers are the three rotation planes
($n_s = n_c$), so the temperature $2\pi T_i = n_s\sqrt S = 3\sqrt5$ counts what is shed, times the extremality. Two
yields of the same surgery then sit side by side: the trace yield $\operatorname{Tr}(\text{core})/\operatorname{Tr}
(\text{full}) = 1/4 = 1/\sigma_1$, which §4.6.6 reads as Bekenstein, and the vertex yield $12/15 = 4/5$, which is the
Kerr/CFT charge per spin; their product is $1/5 = 1/S = (r_0/a)^2$, the extremality itself. *[computation for the
surgery and the $4/5$; identification for the reading; the product $1/5$ is arithmetic, recorded as an observation]*
This supplies what the paragraphs above lacked: a framework mechanism for $J_i = 15$ — one unit of angular momentum
per constituent per plane — which remains the identification to be derived (§4.9).

**The test at 76 primes (receipt 118, reading receipt 94's surgery at every $5 \le p < 400$).** The Kerr/CFT ratio is
fixed by the geometry of the cell, $12/15$, independent of the level; the surgery yield $\text{core}/H(p)$ is not. The
reading therefore predicts either that the yield is $4/5$ where the cell is, or that the extra constituents at the lepton
levels carry no angular momentum. The data:

| $p$ | $H(p)$ | core | shed | yield |
|---|---|---|---|---|
| 151 | 13 | 12 | 1 | $12/13$ |
| 167 | 15 | 12 | 3 | $4/5$ |
| 197 | 17 | 15 | 2 | $15/17$ |
| 227 | 20 | 16 | 4 | $4/5$ |
| 263 | 23 | 21 | 2 | $21/23$ |
| 349 | 29 | 27 | 2 | $27/29$ |

*(Recomputed with the exact map, receipt 123, 2026-09-05 late — this table and the counts below are now the exact-map values; receipt 118's
50-step values differed at 16 of the 76 primes. Fifteen primes did not meet the $10^{-9}$ convergence test at 5000 steps and are being
rerun to 30000, receipt 123b; none of the levels below is among them.)*

| $p$ | $H(p)$ | core | shed | yield | $\kappa^*$ |
|---|---|---|---|---|---|
| 113 | 10 | 8 | 2 | $4/5$ | $-0.161290$ |
| 131 | 12 | 12 | 0 | $1$ | $-0.010390$ |
| 151 | 13 | 12 | 1 | $12/13$ | $-0.223234$ |
| 157 | 13 | 12 | 1 | $12/13$ | $-0.150000$ |
| 167 | 15 | 12 | 3 | $4/5$ | $-0.217613$ |
| 197 | 17 | 16 | 1 | $16/17$ | $-0.314247$ |
| 227 | 20 | 16 | 4 | $4/5$ | $-0.313771$ |
| 263 | 23 | 21 | 2 | $21/23$ | $-0.379160$ |
| 349 | 29 | 27 | 2 | $27/29$ | $-0.412225$ |

exact map gives core $16$, shed $\{16\}$ instead — §4.6.7 Theorem G — so all rows other than $167$ are provisional until receipt 123.)*
The yield equals $4/5$ at exactly three of the 76 primes, $113$, $167$ and $227$ (at $227$: $H = 20$, core $16$, four cells shed), and
the core equals $12$ at four, $131, 151, 157, 167$. At the three lepton levels the yields are $16/17$, $21/23$, $27/29$ — one cell shed at
$197$, two at $263$ and $349$ — not $4/5$, and $(4/5)H(p)$ is not an integer there. So: **the identity $c_i/J_i = \text{core}/H$ holds
exactly at the vacuum level and is not a generic property of the flow** (three hits in 76 on the yield alone), and it does not extend to the
lepton levels as a law — consistent with Kerr/CFT being a statement about the cell, not about the lepton walks on it, and saying that
$J_i = 15$ is the vacuum cell's angular momentum, not $H(p)$. The earlier "lepton-level cores $15, 21, 27$" pattern was a 50-step artefact
($197$ has core $16$) and is withdrawn. The constant curvature $\kappa^*$ of the surviving core decreases with the level:
$-0.2176, -0.3142, -0.3792, -0.4122$ at $167, 197, 263, 349$ — recorded as data. *[computation; the "specific to the cell" conclusion is the reading of the three-in-76 count]*

**One sheet hot — the chirality of the extremal cell.** Lu–Mei–Pope's eq. (2.27) gives the two temperatures of the
near-horizon Boltzmann factor, $T_L = T_H/\big(a\,\Xi\,(r_0^2+a^2)^{-1} - \Omega_\phi\big)$ and
$T_R = (r_0^2+a^2)\,T_H/(\lambda r_0 V)$. At extremality $T_H \to 0$ and $T_R \to 0$ while $T_L$ stays finite and
becomes the Frolov–Thorne $T_i$ above: only the left-movers are excited, and the whole Bekenstein–Hawking entropy of
the cell is carried by one chiral sector. This is the Kerr/CFT face of the one-place, one-helicity reading of the
masses (Chapter 11 §11.6.8f; Chapter 12 §12.1.2, the two readings of leptogenesis): the extremal cell is the state in
which one of the two sheets is at zero temperature. A CPT-symmetric two-sheet universe in the Boyle–Turok sense would
be $T_L = T_R$; extremality is the limit where the second sheet is cold, so the CPT-odd selection sits in the state
(which sheet is hot), not in the law. *[theorem-grade for $T_R \to 0$ at extremality, Lu–Mei–Pope (2.27); identification
for the sheet reading]*

**Confirmation of (iii), and what it strengthens (receipt 120).** *Confirmed as far as it goes.* AHH's theorem is
four-dimensional and is proved for minimal coupling itself (§4.1.9, precision note), so it bites on the cell only through
its spin: at $J = \hbar$ the four-dimensional shadow is spin-$1$, elementary and minimal; at $J_i = 15$ per plane the
eight-dimensional cell is above every threshold and must be composite, with the two escapes AHH allow. The first escape,
comparable-mass states, exists in the thesis as a computed object: the per-constituent energy $\approx 739$ MeV and
primon size $0.66$ fm of §4.1.7 sit at the hadronic scale, and the glueballs of Chapter 9 §9.2.1, $m = N\Lambda_{QCD}$
with $N \in \{7, 8, 11, 12\}$, are $1491$–$2556$ MeV — ratios $2.0$–$3.5$ to the constituent energy, "comparable" in
AHH's sense. The second escape, an infinite tower of higher *spins*, is not established: the framework's tower is a
tower of levels and of spin-axis counts $\{3, 7, 11, 15\}$, and whether it is a higher-spin particle tower is open.
*What it strengthens.* (a) §4.1.7: the 15-constituent primon is now forced by an external on-shell theorem, not
chosen. (b) §4.1.7's open problem on the meaning of the $739$ MeV per constituent: AHH §5.3 ask for "the scale beneath
which new particles must appear"; that scale is this one, and the glueballs are the particles — a direction, not a
closure. (c) §4.1.9 and Chapter 12 §12.1.3: the "elementary" reading is legitimate at $J = \hbar$, so Chapter 12's
$c = 12$ is the elementary reading and §4.1.4d's is the composite reading; that the two agree is now the thing to
explain (flag 89 is a precision, not an error). (d) Chapter 9 §9.4's lepton–glueball duality acquires a role: the
glueballs are the comparable-mass states the composite cell requires. (e) The Kerr/CFT microstate target
($60.81$ bits, §4.1.4d) becomes a definite counting problem over constituent configurations. *[computation for the
scale ratios; identification for (a)–(e)]*

**Two views of one object, and one of them is blind (Tom, 2026-09-05).** The elementary and composite readings are
not a tension to be resolved; they are the thesis's two algebras looking at the same cell. The *quaternionic* view is
the four-dimensional one: the massive little group $\mathrm{SU}(2)$ of AHH is the unit quaternions, its spinors are
$\mathrm{SL}(2,\mathbb C)$, a particle carries one spin label, and the arithmetic that lives here is the Brandt
matrix itself — $B_2(167)$ is an object of the quaternion algebra ramified at $167$ and $\infty$ (Chapter 5). The
*octonionic* view is the eight-dimensional one: the massive little group is $\mathrm{SO}(7)$, whose spin representation acts
on the unit sphere $S^7$ of the cell's ambient $\mathbb R^8$ with isotropy $G_2 = \operatorname{Aut}(\mathbb O)$ (the $d = 8$ horizon itself is $S^6$, §4.1.4c), inside which colour is the
stabiliser of the time axis (Chapter 8 §8.1); a particle carries three spin labels, and the arithmetic that lives here
is $E_8$ as the integral octonions with one $F_4 = \operatorname{Der}J_3(\mathbb O)$ per constituent (§4.1.7, §8.5).
And the thesis has already measured that the passage between them is blind in one direction: the golden fold that
takes $E_8$ to four dimensions "is blind to octonion multiplication" — on the $240$ units it splits every natural
octonionic subset exactly in half and sends products to either shell at $49/100$ against $51/100$, chance (§4.5, "The
golden operator on the cascade") *[computation]*. So the quaternionic view cannot see the constituent structure, and
reports what it can see: one spin, minimal coupling, "elementary", $c = 12J$ at $J = \hbar$. The octonionic view sees
the fifteen constituents, three planes, $J_i = 15$, and reports $c = 12$ by the eight-dimensional formula. AHH's
theorem sits exactly on the seam between them: proved in the quaternionic language, it says that what the octonionic
view sees *must* be there. *[identification for the two-view reading; the blindness is a measured fact]*

**Off criticality — the $E_6$ of the colour commutant (receipt 117).** Zamolodchikov's three integrable perturbations
take the three minimal models $\mathcal M(3,4)$, $\mathcal M(4,5)$, $\mathcal M(5,6)_{D_4}$ by their $\phi_{1,2}$ field
to massive theories whose particle masses are the affine Toda spectra of $E_8$, $E_7$, $E_6$ (Braden–Corrigan–
Dorey–Sasaki: masses proportional to the Perron–Frobenius vector of the Cartan matrix, eigenvalue $2 - 2\cos(\pi/h)$).
For the cell's unit-spin CFT that perturbing field is the Fibonacci $\epsilon$ ($h = 2/5$), and the spectrum is $E_6$:
$m/m_1 = (1, 1, \sqrt2, 2\cos\tfrac{\pi}{12}, 2\cos\tfrac{\pi}{12}, 1 + \sqrt3)$, Coxeter number $h(E_6) = 12 = Z_A$,
exponents $\{1,4,5,7,8,11\}$. $E_6$ is the commutant of colour in the framework's $E_8$ — Chapter 10 §10.2 uses
$248 = 78 + 8 + 2\cdot(27 \cdot 3)$ with the $27$ one generation — and $\dim J_3(\mathbb O) = 27 = |\det B_2(167)|$
(Chapter 7 §7.2.6). So the massive excitations of the cell's chiral CFT, once it is taken off criticality by its own
non-abelian field, are labelled by the algebra that commutes with colour, with the Coxeter number $Z_A$. The $E_8$ member
of the same triad (Ising in a field) has $m_2/m_1 = \varphi$ exactly. Negative recorded: the $E_6$ mass ratios lie in
$\mathbb Q(\sqrt2, \sqrt3)$, not in $\mathbb Q(\sqrt5)$; no match to the framework's lepton or quark ratios is claimed.
*[theorem-grade for the Zamolodchikov/BCDS spectra; identification for the reading]*

**Putting it together — one loop of exact numbers, four named joints.** Read in order, the paragraphs of this
subsection are a single closed chain, and it is worth writing the chain out once so that the theorem-grade links and
the identification-grade joints can be seen separately.

1. *Extremality.* The cell is the extremal Myers–Perry black hole in $d = 8$ with three equal spins; solving
   $X(r_0) = X'(r_0) = 0$ gives $(r_0/a)^2 = 1/5 = 1/S$. Nothing chosen. *[theorem-grade inside Lu–Mei–Pope]*
2. *Kerr/CFT.* The near-horizon $\mathrm{SL}(2,\mathbb R) \times \mathrm U(1)^3$ gives one chiral Virasoro per plane, and
   the closed forms (1)–(3) turn the whole Kerr/CFT table into the extremality ratio: $S_{\mathrm{BH}} = 2\pi J_i (r_0/a)$,
   $2\pi T_i = n_s (a/r_0)$, $c_i = 12 J_i (r_0/a)^2/n_s$. For the cell, $c_i/J_i = 12/(n_c S) = 4/5$, $2\pi T_i =
   3\sqrt5$, $S_{\mathrm{BH}} = 2\pi J_i/\sqrt5$; at extremality $T_R \to 0$, so the entropy sits in one chiral sector.
   *[theorem-grade; Cardy at $d = 8$ is the standard assumption]*
3. *The ratio is already in the thesis.* $12/(n_c S) = \sigma_1/S = 1 - 1/S$ is $\sin^2\theta_{\text{weak}}$ of the
   Hashimoto table (Chapter 5 §5.3.6b) and the fold norm $N(w)$ (Chapter 11 §11.6.8f), both computed for other reasons.
   *[computation]*
4. *The ratio is the surgery.* The Ricci flow on $B_2(167)$ keeps $12$ of $15$ vertices and sheds the $n_c = 3$ colour
   markers; its yield is $12/15 = 4/5$. So $c_i = 12 J_i/(n_c S)$ reads: $J_i$ counts the ultraviolet constituents,
   $c_i$ counts the infrared cuboctahedron, the flow is the map, Cardy is the entropy on the survivors. Tested at 76
   primes: exact at $167$, two hits in 76, not a cross-level law — the identity belongs to the cell. *[computation for
   the yield and the test; **joint 1:** $J_i = 15$, one unit per constituent per plane, is an identification]*
5. *The loop closes on the number it started from.* The surgery has two yields, the trace yield $1/4 = 1/\sigma_1$
   that §4.6.6 reads as Bekenstein and the vertex yield $4/5$ that is the Kerr/CFT charge per spin; their product is
   $1/5 = (r_0/a)^2$, the extremality of step 1. *[arithmetic; recorded as an observation]*
6. *What the unit-spin CFT is.* $c = 4/5$ is $\mathcal M(5,6)$ uniquely if unitary; its $\mathbb Z_3$-symmetric invariant
   is the three-state Potts model, the $\mathbb Z_3$ parafermion $\mathrm{SU}(2)_3/\mathrm U(1)_6$, and the $\mathrm U(1)_6$
   is the discriminant form $(\mathbb Z/12, x^2/24)$ that carries the $\alpha$ digit rows. So one algebra, $\mathrm{SU}(2)_3$,
   holds $\alpha$'s Fourier block and the cell's chiral CFT as its two factors, and its non-abelian excitation has
   quantum dimension $\varphi$. *[theorem-grade classification; **joint 2:** Cardy at one quantum is outside its regime;
   **joint 3:** the Potts selection by the colour $S_3$]*
7. *Off criticality.* The Potts model perturbed by its Fibonacci field is integrable with the $E_6$ Toda spectrum,
   $h(E_6) = 12 = Z_A$, and $E_6$ is the colour commutant in the framework's $E_8$. *[theorem-grade spectra; **joint 4:**
   the reading]*

What the loop says physically, in one sentence: *the cell's horizon degrees of freedom are the cuboctahedron; the shed
colour markers set its temperature; its extremality is its entropy per unit of spin; the same $12$ is its chiral central
charge, the FCC coordination number, $h(E_6)$ and $|\mathrm{SL}_2(\mathbb Z)^{ab}|$; and the $\alpha$ digit rows are
the $\mathrm U(1)$ that the cell's chiral CFT is the coset by.* Every link between the integers $3, 4, 5, 12, 15$ in the
chain is a published theorem or a saved computation; the four joints are where the physics is read in, and they are
the open problems of this subsection, not its results.

**What the loop means for the three programmes on the seam.** Each of the three programmes this thesis meets in
Chapter 4 (items (i)–(xix)) has an $\mathrm{SL}(2)$ at its centre: Hartnoll–Yang's billiard is the fundamental domain of
$\mathrm{SL}_2(\mathbb Z)$, Arkani-Hamed's amplitudes are organised by the little group and its spin, and Boyle–Turok's
CM universes sit on the modular curve. Kerr/CFT puts a fourth $\mathrm{SL}(2)$ on the same cell — the near-horizon
$\mathrm{SL}(2,\mathbb R)$ of the extremal throat — and it is the one that talks to the other three through the single
rational number $12/15$.

- *Boyle–Turok.* Two results speak to the two-sheet universe. $T_R \to 0$ with $T_L$ finite is the thermodynamic form of
  "we live on one sheet of a CPT pair": the pair is $T_L = T_R$, the extremal state is the one in which the second sheet
  is cold, and the selection sits in the state, not the law — their position. And the cells the flow sheds are the
  sheet-swap-invariant CM cells (receipts 94, 96), their Condition 1 universes; at $167$ the shed count is what the
  temperature $2\pi T_i = n_s\sqrt S$ counts. The weakest link is the $36$: with $J_i = 15$ the three chiral charges sum
  to their dimension-zero scalar count, but theirs is a four-dimensional trace-anomaly count and ours a two-dimensional
  central-charge sum, and no mechanism joining those two objects is known here. It goes to them as a question.
  *[identification; the $36$ is an observation]*
- *Arkani-Hamed.* His objects are four-dimensional: the massive little group is $\mathrm{SU}(2)$, spin-$S$ amplitudes
  are symmetric rank-$2S$ tensors, and "Kerr" is Kerr (Arkani-Hamed–Huang–Huang 2017, `Refs/papers/ahh2017`;
  Arkani-Hamed–Huang–O'Connell 2020, `Refs/papers/aho2020`). So the row of the Kerr/CFT table that is his is $d = 4$:
  $r_0 = a$, $c = 12J$ (GHSS), the formula Chapter 12 §12.1.3 uses; the eight-dimensional cell reaches four dimensions
  through the Elser–Sloane projection and the golden fold (§4.5, §4.5.2c). Four statements from the papers, read in
  full:
  (i) *Minimal coupling is Kerr.* Of the $2S+1$ three-point structures of a massive spin-$S$ particle with a graviton
  or photon, the one whose high-energy limit is the massless opposite-helicity coupling is "minimal", and it is
  exactly Kerr's coupling to all orders in the multipole expansion (AHO §I, citing Guevara, Guevara–Ochirov–Vines,
  Chung–Huang–Kim–Lee). In the limit $S \to \infty$, $\hbar S$ fixed, it exponentiates to $e^{q\cdot a}$ with
  $a = s/m$, and that exponent is the Newman–Janis shift $z \to z + ia$ in position space. *[theorem-grade in their
  paper]*
  (ii) *The real part is the two-helicity sum.* AHO derive the impulse's real-part operation from the four-point
  amplitude being "two terms with different helicity configurations" — which is the entry "real part $\leftrightarrow$
  trace, helicity flip $\leftrightarrow$ Galois conjugation" of the amplitude/place dictionary (Chapter 4 item (xix),
  receipt 113), now with its source sentence. *[computation for the dictionary; identification for the reading]*
  (iii) *High spin is composite.* AHH §5.2.2–§5.3: a charged particle of spin $\ge 3/2$, or any particle of spin
  $\ge 5/2$ coupled to gravity, cannot be elementary — its Compton amplitude is singular as $m \to 0$ — and a consistent
  theory must contain new states of comparable mass, the only loophole being an infinite tower of higher spins. The
  cell at $J_i = 15$ per plane is exactly such an object, and the framework supplies both escapes: the 15-constituent
  bound state of §4.1.7 and the infinite tower of levels. Their theorem is the on-shell reason the cell cannot be a
  point. *[theorem-grade in their paper; identification for the match]*
  (iv) *The double copy is the squared $x$-factor.* $\sqrt{\text{Kerr}} \to \text{Kerr}$ by squaring $x$ with the spin
  part untouched, "a factor of two in rapidity" — the one-place square of the dictionary ($\varphi^{2n}$ against
  $\varphi^n$), not the norm (Chapter 11 §11.6.8f precision). *[identification]*
  Outside his formalism, and said as such: in eight dimensions the massive little group is $\mathrm{SO}(7)$, rank $3$,
  so the cell carries three spin labels — the three rotation planes. That is a fact about $d = 8$, not a statement in
  the four-dimensional spinor-helicity language, and no "minimal in the AHH sense" claim is made for the $d = 8$
  multipoles. The negative already on record stands: no map from $q \cdot a$ to the golden rung $2n\log\varphi$ was
  found (receipt 113). *[the $\mathrm{SO}(7)$ remark is representation theory; the spin-$(15,15,15)$ assignment is joint 1]*
- *Hartnoll–Yang.* The arithmetic quotient of the horizon's continuous $\mathrm{SL}(2,\mathbb R)$ is the modular curve
  their walls bound, so their billiard would be the interior of the cell whose horizon CFT this subsection computes —
  a question their own black-hole-interior work is built to answer. And the flow, which is *not* their RG (Chapter 4
  direction note, flag 73), has here its first external classical-GR check: its fixed point counts the central charge
  of the Einstein solution's horizon CFT, exactly at $167$ and at two of 76 primes. *[identification for the interior
  reading; computation for the check]*

**If the loop holds, what must follow (receipt 119).** Taking $J_i = n_c S = 15$ per plane as given, the following are
forced. The first is an identity the thesis already stands on; the rest are predictions, each with the place to look.

- *The loop closes iff $Z_A = n_c\,\sigma_1$.* $(1/\sigma_1)(Z_A/H) = 1/S$ with $H = n_c S$ is the statement
  $Z_A = n_c \sigma_1$, i.e. $12 = 3 \cdot 4$ — the one integer identity $d\,\sigma_1/Z_A = 1$ from which Chapter 11
  §11.6.3d–§11.6.8 derives the five equations of emergent relativity. So the Kerr/CFT loop and the emergent-relativity
  identity are the same equation. *[theorem-grade arithmetic]*
- *A quantisation condition from the attractor entropy (receipt 121, arithmetic).* Moore's attractor black holes have
  $S = \pi\sqrt{|D|}$ with $D$ the discriminant of the charge (his §3.1; theorem-grade in the $N = 4, 8$ models). If the
  cell's horizon entropy $S_{\mathrm{BH}} = 2\pi J_i/\sqrt5 = \pi\sqrt{4J_i^2/5}$ is an attractor entropy, then $|D| =
  4J_i^2/5$ must be an integer, so $5 \mid J_i$: the extremality divides the angular momentum. The minimal solution
  $J_i = S = 5$ gives $D = -20$, $h(-20) = 2$ — the discriminant of the Heegner point $y_{-20}$ that generates the golden
  ladder (Chapter 7 §7.3.1) — with $c_i = \sigma_1 = 4$ per plane and $\sum_i c_i = Z_A = 12$; the reading of this
  subsection, $J_i = n_c S = 15$, gives $D = -180 = -20 \cdot 3^2$, the order of conductor $n_c$ in $\mathbb Q(\sqrt{-5})$,
  $h(-180) = 4$, $c_i = 12$, $\sum_i c_i = 36$. Two candidate quantisations of the same loop, both landing on $12$ — as
  $\sum c_i$ or as $c_i$ — and the attractor formula prefers the minimal one. Not decided. *[identification for the
  attractor-entropy reading; the arithmetic is exact]*
- *The chiral level is half-integral.* Cardy's $S = 2\pi\sqrt{cN/6}$ with $c = 4J/5$ and $S = 2\pi J/\sqrt5$ forces
  $L_0 = N = 3J/2 = n_c J/2$; at $J = 15$, $N = 45/2$. A $c = 12$ chiral theory reproducing the cell's entropy exactly at
  $J_i = 15$ therefore sits at half-integer weight — a fermionic (Neveu–Schwarz) sector, not a bosonic one. The
  microstate target is $S_{\mathrm{BH}} = 6\pi\sqrt5 = 42.149$ nats $= 60.81$ bits, $e^S = 2.02 \times 10^{18}$; no
  framework count has been matched to it. *[arithmetic; the count is open]*
- *The unit-spin spectrum is framework fractions.* $\mathcal M(5,6) = \mathcal M(S, 2n_c)$: $p = S$ and $p' = 2n_c =
  |\mathrm{Stab}(\rho)|$, so every Potts weight is a framework fraction — $\sigma$ (the $\mathbb Z_3$-charged spin field)
  $h = 1/15 = 1/(n_c S) = 1/H(167)$; $\epsilon$ (Fibonacci) $2/5 = 2/S$; $Z$ $2/3 = 2/n_c$; $\psi$ $7/5 = b/S$; $W$ (the
  spin-3 current) $3 = n_c$. If the reading holds, one quantum of angular momentum on the cell has excitations at exactly
  these weights, the colour-charged one at $1/H(167)$. Prediction: this six-term spectrum must appear in the cell's
  spectral data (the orbit frequencies of §4.1.5, the Hashimoto phases, the $\alpha$ digit structure); not yet searched.
- *The total charge is not holomorphic.* With Chapter 11's quantisation $\sum_i c_i = 12 \not\equiv 0 \pmod 8$, so the three-plane
  horizon theory cannot be a holomorphic VOA (Zhu); its Chapter 12 double copy $24 \equiv 0 \pmod 8$ can — the Monster module's
  value. The Monster-type object, if any, lives on the gravitational side only. *[theorem-grade constraint; the $36$ version is
  superseded by the $J = \hbar$-per-cell quantisation]*
- *Constituents are colour singlets.* One unit per constituent per plane is the $\mathrm U(3)$ weight $(1,1,1) = \det$,
  an $\mathrm{SU}(3)$ singlet with $\mathrm U(1)$ charge $n_c$; the colour sits on the shed markers, as the surgery
  says. *[representation theory; the reading is identification]*
- *A spin-suppression factor.* Near-extremal excitations with angular quantum number $m$ in plane $i$ are weighted by
  $e^{-m/T_i} = e^{-2\pi m/(3\sqrt5)} = (0.3919)^m$; $1/T_i = 0.9366$ is not $2\log\varphi = 0.9624$. Recorded as a
  negative against the golden ladder; the factor itself is a prediction for the cell's rotational excitations.
- *Cell-level quantities are level-independent.* Since the identity belongs to the cell (receipt 118), $c_i = 12$,
  $2\pi T_i = 3\sqrt5$ and the unit-spin spectrum are the same at $197, 263, 349$ — the extra constituents carry no spin —
  which is the division of labour the thesis already uses: $\alpha$ and the photon from the vacuum cell, masses from
  the tower.

**Two corrections this computation forced** (flags 89, 90 in the Turok correspondence): Chapter 12 §12.1.3's
"$c_L = 12J/\hbar = 12 = Z_A$ at $J = \hbar$" is the four-dimensional formula applied to an eight-dimensional object
(precision note added there; the $12 \to 24$ doubling is unchanged as a ratio); and §4.1.2's extremality table is
wrong in its odd-$d$ rows (even-$d$ formula used throughout; precision note added under the table; the Lean file
`KerrExtremalityGolden.lean` needs the parity split, queued).

### 4.1.5 The orbit structure — BPT radii, frequencies, and periods {#sec:bpt-orbits}

Before the cell is packed into any lattice, *one* primon in isolation already carries
the framework's integer scaffold — in its orbital geometry. This is the strongest
argument that the framework's constants are not a vocabulary imposed on the physics
but read off the physics: they appear at the single-primon level, in pure general
relativity, before any arithmetic.

**Picture first.** Sit just outside an extremal Kerr geometry and ask where a test
particle can hold a circular orbit. There are exactly four answers — the horizon, the
ergosphere boundary, the retrograde photon sphere, and the retrograde innermost
stable circular orbit (ISCO) — and at extremality their radii take exact integer
ratios.

**The formal anchor.** For an extremal Kerr geometry ($a = M$), the four distinct
circular-orbit radii are $r/M \in \{1, 2, 4, 9\}$ [@bpt1972], which are precisely the
framework constants
$$\{1, 2, 4, 9\} = \{1,\ \sigma_1^{(b)},\ \sigma_1,\ n_c^2\}
\label{eq:bpt-radii}$$
— unit, the orbit-b Frobenius trace, the Brandt trace, and the color count squared.
Each non-horizon radius supports both prograde and retrograde orbits, with frequency
$\Omega_\pm = \pm\sqrt{M}/(r^{3/2} \pm a\sqrt{M})$. At extremal spin every one of
these frequencies is the *inverse* of a named framework constant *[computation]*:

| radius $r/M$ | framework | retrograde $\Omega M$ | retro ID | prograde $\Omega M$ | pro ID |
|---|---|---|---|---|---|
| $1$ (horizon) | unit | — | — | $1/2$ | $Z_B/Z_A$ |
| $4 = \sigma_1$ | Brandt trace | $1/7$ | $1/b$ | $1/9$ | $1/n_c^2$ |
| $9 = n_c^2$ | color squared | $1/26$ | $1/(2N_+)$ | $1/28$ | $1/(\sigma_1 b) = 1/\dim\mathrm{SO}(8)$ |

The retrograde photon frequency is the inverse frustration count $1/b$; the prograde
frequency at the same radius is $1/n_c^2 = 1/h^\vee(F_4)$; the retrograde ISCO
frequency $1/(2N_+) = 1/26$ carries the Atkin-Lehner bosonic count $N_+ = 13$; the
prograde ISCO frequency $1/(\sigma_1 b) = 1/28 = 1/\dim\mathrm{SO}(8)$. These are
outputs of general relativity at extremal spin, verified to machine precision
(Sage `04_substrate/sage/05_bpt_orbit_radii.sage`); the framework reads them as the
constants of the substrate appearing one resolution above the lattice.

**The geometric mean and the Ramanujan circle.** The geometric mean of the horizon
($r = M$) and ergosphere ($r = 2M$) radii is $\sqrt{M \cdot 2M}/M = \sqrt{2} =
\sqrt{q}$ at the isogeny prime $q = 2$. This is the radius of the circle on which all
14 cuspidal eigenvalues of $B_2(167)$ sit (Chapter 5 §5.3) — the quantum ground state
*is* the Kerr geometric mean. The $\sqrt{2}$ that runs through the whole framework — the mass-trapping threshold
(§4.6.3), the Koide modulation, the quantum amplitude $1/\sqrt{q}$ (Chapter 11) — is
the geometric mean of the two innermost Kerr radii, the single integer $q = 2$ casting
its square root. *[computation]* (the geometric mean); *[identification]* (the
$\sqrt{q}$ reading).

**The orbital periods land on framework integers too.** This is the sharper fact. The
prograde circular orbit at Boyer-Lindquist radius $r$ has angular velocity
$\Omega(r) = M^{1/2}/(r^{3/2} + M^{3/2})$ [@bardeen1970], so the dimensionless period
is $\hat{T}(x) := T(xM)/(2\pi M/c) = x^{3/2} + 1$. Evaluated at the four BPT radii:

| $x = r/M$ | $\hat{T}(x) = x^{3/2} + 1$ | framework identification |
|---|---|---|
| $1$ | $2$ | $\sigma_1^{(b)}$ (orbit-b trace) |
| $2$ | $2\sqrt{2} + 1$ | carries the Deligne-Ramanujan bound $2\sqrt{2}$ (§5.3) |
| $4$ | $9$ | $h^\vee(F_4) = n_c^2$ (dual Coxeter of $F_4$) |
| $9$ | $28$ | $\sigma_1^{(b)} \cdot \dim(G_2) = \sigma_1 \cdot b = \dim\mathrm{SO}(8)$ |

The period ratios $T(r)/T(M)$ are $\{1,\ \sqrt{2}+\tfrac12,\ \tfrac92,\ 14\}$, with the
last being $14 = \dim(G_2) = 2b = \operatorname{genus}(X_0(167))$ — the same 14 that
will fix the prime 167 in Chapter 5. The enabling arithmetic is that the Kepler
exponent $3/2$ *preserves* the framework-integer character of the radii: the
retrograde-photon-sphere radius gives $4^{3/2} = 8 = \operatorname{rank}(E_8)$ and the
retrograde-ISCO radius gives $9^{3/2} = 27 = n_c^3 = |\det B_2(167)|$. Both are exact
integer facts — certified in `lean/Framework/Substrate/KerrOrbitStructure.lean` as
$8^2 = 4^3$ and $27^2 = 9^3$, with $27 = 3^3 = |\det B_2(167)|$ tying the ISCO period
to the Brandt determinant of Chapter 5. The single irrational period, $2\sqrt{2}+1$ at
the ergosphere, is exactly the one carrying the Ramanujan bound. *[theorem]* for the
period formula (Bardeen 1970) and the integer identities (Lean `by decide`);
*[identification]* for "the orbit structure *is* the framework scaffold."

The local Kerr scale
(general relativity, no framework input) produces $(n_c, \sigma_1, S) = (3, 4, 5)$ from
the orbit radii and the integers $\{8, 27, 28\}$ from the orbital periods. The global
scale ($E_8$ root geometry) produces $144$ (Chapter 6); the configuration scale
($B_2(167)$ walk counts) produces $\alpha^{-1} = 144 - 7 = 137$. The three scales —
relativity, lattice theory, number theory — are the framework's claim that one physics
is being read at three resolutions, and the BPT orbit structure is where the first
resolution speaks.

### 4.1.6 The Kerr-Schild profile at the BPT radii {#sec:kerr-schild-profile}

Every Kerr black hole can be written in Kerr-Schild form $g_{\mu\nu} = \eta_{\mu\nu} +
k_\mu k_\nu \phi(\tilde{r}, \theta)$, where $\phi$ is a scalar profile and $k_\mu$ is a
null vector (Kerr 1963; Monteiro-O'Connell-White 2014 [@mow2014]). For an extremal
primon ($a = M$) the profile in dimensionless units $\tilde{r} = r/M$ is
$$\phi(\tilde{r}, \theta) = \frac{2\tilde{r}}{\tilde{r}^2 + \cos^2\theta}
\label{eq:kerr-schild-profile}$$
Evaluated at the four BPT orbit radii $\{1, 2, 4, 9\}$ and both extreme angles,
**every entry is a ratio of named framework constants** *[computation]*
(Sage `04_substrate/sage/06_kerr_schild_profile.sage`):

| $r/M$ | orbit | equatorial $\phi$ ($\theta=\pi/2$) | framework ID | polar $\phi$ ($\theta=0$) | framework ID |
|---|---|---|---|---|---|
| $1$ | horizon | $2$ | $\sigma_1^{(b)}$ | $1$ | unit |
| $2$ | ergosphere | $1$ | unit | $4/5$ | $\sigma_1/S$ |
| $4$ | retro photon | $1/2$ | $Z_B/Z_A$ | **$8/17$** | **$\operatorname{rank}(E_8)/H(197)$** |
| $9$ | retro ISCO | $2/9$ | $\sigma_1^{(b)}/n_c^2$ | $9/41$ | $n_c^2/(\sigma_1^2+S^2)$ |

The equatorial values are pure Schwarzschild ($\phi = 2/\tilde{r}$) — no spin correction
in the equatorial plane. The polar values carry the full Kerr spin structure, and **every
one involves framework constants**: the Brandt trace $\sigma_1$, the coplanar count $S$,
the $E_8$ rank, the electron class number $H(197) = 17$, the color count $n_c$, and the
supersingular prime $41 = \sigma_1^2 + S^2$.

**The key identity.** The polar profile at the retrograde photon sphere ($r = 4M$) is
$$\phi(4M,\, \theta=0) = \frac{8}{17} = \frac{\operatorname{rank}(E_8)}{H(197)}
\label{eq:8-over-17-identity}$$
Its reciprocal $17/8 = H(197)/\operatorname{rank}(E_8)$ is the **Breit correction** in QED
(Breit 1928, derived from Dirac theory). The Kerr gravitational potential at the photon
sphere and the QED fine-structure correction are **reciprocals of each other**, both built
from the same two integers: the $E_8$ rank and the electron class number. The potential is
$8/17$; the impedance is $17/8$. *[computation]* for the identity; *[identification]* for
the reciprocal reading.

**The spin correction.** The ratio of equatorial to polar potential is $1 + 1/\tilde{r}^2$
at each radius, producing framework constant ratios: $S/\sigma_1 = 5/4$ at the ergosphere,
$H(197)/\sigma_1^2 = 17/16$ at the photon sphere, $82/81 = 2 \cdot 41/n_c^4$ at the ISCO.
The Kerr spin effect diminishes as $1/r^2$: at large distances equatorial and polar converge
— the primon looks scalar (Schwarzschild). *[computation]*

**The denominator structure.** The polar denominators $\tilde{r}^2 + 1$ at each BPT radius
are: $2$ (unit), $5 = S$ (coplanar), $17 = H(197)$ (electron class number), $82 = 2 \cdot
41 = 2(\sigma_1^2 + S^2)$. The electron class number $H(197) = 17$ emerges directly from
$4^2 + 1$ — the Kerr horizon geometry at the photon sphere forces the electron's arithmetic
into the potential's denominator. *[computation]*

**Frame-dragging at the photon sphere.** The imaginary part of the complexified potential
$\operatorname{Im}[2M/(r + iM\cos\theta)]$ gives the frame-dragging (magnetic) component:
at $r = 4M$, $\theta = 0$ it equals $-2/17 = -\sigma_1^{(b)}/H(197)$. The frame-dragging at
the photon sphere is controlled by the orbit-b trace and the electron class number.
*[computation]*

**The AHH two-term amplitude IS the prograde/retrograde structure.** The four-point
amplitude for a minimally coupled spin-$S$ particle (AHH eq 25, [@aho2020]) has two
helicity terms:
$$M_4 \propto e^{w} e^{-\bar{q}\cdot a} + e^{-w} e^{+\bar{q}\cdot a}
\label{eq:ahh-two-terms}$$
The first term carries $e^{-q\cdot a}$ (the prograde contribution — approaching the
horizon, frame-dragged forward). The second carries $e^{+q\cdot a}$ (the retrograde —
receding, counter-rotating). The rapidity $w$ weights which dominates. The physical
impulse $\Delta p_1^\mu$ is the **real part** of the Fourier transform (AHH eq 33) — the
sum of both helicities, both orbital directions. The prograde half-ellipsoid at $r \approx
M$ and the retrograde at $r = 9M = n_c^2 M$ (gap $9 - 1 = 8 = \operatorname{rank}(E_8)$,
§4.1.5) are these two amplitude terms in position space: the complex shift $z \to z + ia$
moves the Schwarzschild source into the complex plane, and the two half-ellipsoids are its
real and imaginary projections. At finite spin $S = n_c = 3$, each exponential becomes
$(1 \pm x/Z_B)^{Z_B}$, and both terms pick up the same Gaussian correction
$e^{-x^2/Z_A}$ — the UV cutoff does not distinguish prograde from retrograde; it only
sets the scale at which the discrete cell structure matters.

**The double copy.** The $\sqrt{\mathrm{Kerr}}$ gauge solution uses the SAME profile $\phi$
but with a vector potential $A_\mu = c_a k_\mu \phi(r)$ instead of a tensor metric
$h_{\mu\nu} = k_\mu k_\nu \phi(r)$. The double copy is the squaring of the null vector:
$k_\mu \to k_\mu k_\nu$. In rapidity: $w \to 2w$. In the framework: the gauge coupling
lives at Planck depth $n_e = 107$; the gravitational coupling at $2 n_e = 214$ (Chapter 12
§12.1.2). *[identification]*

### 4.1.7 The 15-constituent primon {#sec:fifteen-constituent}

A single primon is not a single Kerr black hole. The framework's architectural reading
*[identification]*: a primon is a **bound
state of $H(167) = 15$ intra-primon Kerr-like constituents**, one per supersingular
$j$-invariant at level 167, and the 15-dimensional operator $B_2(167)$ (Chapter 5) is
the *intra-primon* dynamics — the 2-isogeny interaction matrix on these 15
constituents — not an abstract label space. This is the move that converts "the Brandt
matrix is the Hamiltonian" from an algebraic assertion into a concrete many-body
structure.

Three integer facts anchor the reading:

- **The trace from three self-loops.** The Brandt trace $\sigma_1 = \operatorname{Tr}
  B_2(167) = 4$ is *not* four vertices with one self-loop each. It is **three** vertices
  carrying self-loops $(1, 2, 1)$ — the Pascal row at depth 2 — at the three constituents
  with enhanced automorphism groups, the $j = 0$ and $j = 1728$ CM points reduced mod
  167. The trace decomposition $1 + 2 + 1 = 4 = \sigma_1$ is certified in
  `lean/Framework/Substrate/KerrOrbitStructure.lean` (`self_loop_trace_is_sigma1`).
  *[computation]* for the self-loop locations (Sage); *[theorem]* for the sum.

- **Spacetime and matter as two blocks.** Of the 15 constituents, the four chiral
  vertices $\{0, 1, 2, 11\}$ carry the Clifford / spacetime structure (the Dirac algebra
  $\mathrm{Cl}(1,3)$ assembles from block-restriction to these four — Chapter 5, Chapter
  10), while the remaining $11 = \beta_0$ constituents (the QCD one-loop coefficient)
  carry the matter the gamma matrices act on. Spacetime structure and matter content are
  two blocks of one 15-dimensional operator. *[identification]*

- **The class-number tower.** The Eichler class-number formula $H(p) = \lfloor p/12
  \rfloor + \varepsilon(p)$ [@eichler1955] reads as the intra-primon constituent count at
  each framework level: $15$ at the vacuum (167), $17$ at the electron (197), $23$ at the
  muon (263), $29$ at the tau (349). The three lepton counts $\{17, 23, 29\}$ are exactly
  the $E_8$ Coxeter exponents $m_5, m_7, m_8$ (`lean/Framework/Substrate/E8CoxeterExponents.lean`),
  giving a structural cross-link between the Brandt dimension and the Coxeter-exponent
  tower. The four floor identities are certified in `KerrOrbitStructure.lean`
  (`class_number_167` … `class_number_349`). The heavier the lepton, the more
  intra-primon constituents, climbing the $E_8$ exponent ladder. *[theorem]* (the floor
  arithmetic); *[identification]* (the constituent reading).

**The per-constituent decomposition.** The "many bricks" scale picture sharpens the
15-constituent reading into exact per-piece counts
(Sage `04_substrate/sage/07_fifteen_constituent_primon.sage`;
Lean `Framework/Substrate/FifteenConstituentCounts.lean`). The 24D three-cell object carries
$3 \cdot |\Phi(E_8)| = 3 \cdot 240 = 720$ roots (three generations), and dividing by the 15
constituents gives **one $F_4$ per constituent**: $720 / 15 = 48 = |\Phi(F_4)|$ (the matter
side of $E_8 = F_4 \times G_2$, Chapter 8), with $240 / 15 = 16 = 2\,\mathrm{rank}(E_8)$ roots
per constituent at the single-cell level. The constituent count itself splits $15 = 12 + 3$
(twelve matter constituents = orbit-b, plus one photon and the two golden, §4.1.7 above), with the
matter block $12 = 3 \cdot 4 = n_c \cdot \sigma_1$ (three cells times the Brandt trace). And
the number 15 is **over-determined** — it arrives by four independent routes, so the
constituent count is forced, not chosen: (i) the Eichler/supersingular class number $H(167) =
15 = 1 + 2 + 12$ (`SupersingularCurveCount.lean`); (ii) the $\mathrm{SU}(4) \cong
\mathrm{SO}(6)$ adjoint / first $\mathbb{CP}^3$ Laplace mode of the cell's ambient $\mathbb C^4$ (§4.1.4);
(iii) the three-$E_8$ reduction $720 / 48 = 15$ (this paragraph); (iv) the $d = 32$
Myers-Perry spin-axis echo $(32 - 2)/2 = 15 = n_c \cdot S$ (§4.1.2,
`KerrExtremalityGolden.lean`). The same $15 = n_c S$ is the angular momentum per plane at which the cell's
Kerr/CFT central charge equals $Z_A = 12$ (§4.1.4d, receipt 115; an observation, not a fifth route). The primon's fifteen constituents are pinned from four directions — class field theory, horizon
harmonics, three-generation root geometry, and the spin-axis ladder — the same
over-determination that makes the framework's integers feel forced rather than fitted.
*[theorem]* for the counts; *[identification]* for "one $F_4$ per constituent."

The scale that follows: a single primon (or small primon cluster) has characteristic
size $a \approx 0.66$ fm — hadronic, comparable to the proton charge radius $r_p =
0.841$ fm, *not* sub-nuclear (the lattice-spacing derivation via pion-anchoring is
developed in Chapter 7). Uniform packing of 15 constituents gives a per-constituent
size $a/15^{1/3} \approx 0.27$ fm and an amplitude-level energy $\approx 739$ MeV; the
physical interpretation of this per-constituent energy (BH mass vs. coupling scale vs.
binding scale) is open. **Open Problem \ref{open:per-constituent-energy-meaning}.** (2026-09-05: AHH §5.3's cutoff scale, with the glueballs of Chapter 9 §9.2.1 as the comparable-mass states — §4.1.4d, receipt 120.)

This 15-constituent reading is what makes the rest of the framework physically concrete
rather than purely algebraic: the orbit-b sector ↔ meson spectrum (Chapter 7), the four
chiral vertices → Dirac algebra (Chapter 10), and the class-number chord → BPS attractor
count (Chapter 12) all rest on $B_2(167)$ being the *internal* dynamics of a 15-piece
bound state, the 15 supersingular curves being 15 physical micro-constituents.

### 4.1.8 The cell's 2D shadow — the Fano fingerprint and the orbital origin of the curves {#sec:fano-shadow}

We now show what the cell *looks like*. The standard Fano-plane drawing — equilateral
triangle, three edge-midpoints, central point, one inscribed circle — is not a
pedagogical doodle. It is the **two-dimensional shadow of the 8D extremal Kerr cell
projected along its $[111]$ time axis** *[identification]*.
This is the geometric content behind the algebraic chain octonions → Fano → $G_2$ →
$\mathrm{SU}(3)_C$ (Hurwitz 1898; Chevalley-Schafer 1950: $G_2 = \mathrm{Der}(\mathbb{O})$;
Borsten-Duff 2015 [@borsten2015]); the color-group derivation itself is developed in
Chapter 8 (§8.5). Here we take the substrate angle: the shadow, and the orbits it encodes.

**Picture first.** Stand on the cell's time axis and look perpendicular to your direction
of motion. The three equal spins — forced to the three Miller planes pairwise at $60°$
(§4.1.3) — project to three outer directions at $120°$. The leftover $[111]$ axis (the
projection axis itself) hits the page at the center. The horizon's lowest vibration
projects to the inscribed circle. That configuration is the Fano drawing.

**The correspondence, element by element** *[identification]* (Borsten-Duff 2015 Fig. 2
labeling):

| Fano feature | cell-projection feature |
|---|---|
| center | the $[111]$ time axis = the horizon (collapsed to a point under projection) |
| three outer vertices | the three **prograde** orbital directions of the three spins |
| three edge-midpoints | the three **retrograde** orbital directions |
| three triangle sides | the three Miller planes (each a quaternionic octonion subalgebra) |
| three medians | the three colors of $\mathrm{SU}(3)_C$ (the Fano lines through $e_{[111]}$) |
| inscribed circle | the horizon's first vibrational mode — the $\dim_1 = 15$ Laplace mode of $\mathbb{CP}^3$ |

Three facts of the drawing are *forced*, not stylistic: the triangle is **equilateral**
because the three spins are *equal* (extremality); the inscribed circle passes through the
midpoints because the three equal-spin rotation traces *superimpose* into one circle (if
the spins were unequal you would see three separate ellipses); and the seventh Fano line
**must be drawn curved** — the topological obstruction to embedding $\mathrm{PG}(2,
\mathbb{F}_2)$ with all lines straight — because the cell's three spin rotations form a
non-commuting cycle. The octonion non-associativity $(e_i e_j) e_k \neq e_i (e_j e_k)$ *is* the frame-dragging
non-commutativity of the cell's three spins, $(R_1 R_2) R_3 \neq R_1 (R_2 R_3)$; the
curved seventh line is its visible signature.

**The orbital origin of the supersingular curves.** This is the deepest reading the
shadow gives, and it answers a question the framework otherwise leaves abstract: *why
elliptic curves, and why supersingular?* *[identification]*
Equatorial orbits around a Kerr geometry are,
in the precise mathematical sense, **elliptic curves** — genus-one curves carrying the
orbit's precession data. The 15 supersingular elliptic curves at level 167 are the cell's
**15 stable orbital topologies**; a 2-isogeny (the framework's "flip") is an orbital
**period-doubling** between two topologies; and the Brandt entry $B_{ij}$ counts the
distinct period-doubling paths between orbit $i$ and orbit $j$. The Brandt graph
$B_2(167)$ — built in Chapter 5 as pure quaternion arithmetic — is, read physically, the
cell's orbital connection network.

*Why supersingular specifically:* an ordinary elliptic curve has a commutative
endomorphism ring (an order in an imaginary-quadratic field); a supersingular curve has a
*non-commutative* one (a maximal order in a quaternion algebra). The framework's reading
*[identification]*: **supersingular
orbits are the orbits inside the ergosphere**, where frame-dragging forces the angular-
momentum algebra to be non-commutative — exactly the quaternionic structure the
supersingular endomorphism ring records. The framework lives at the supersingular locus
because its cells are extremal Kerr and everything physical happens inside the ergosphere.

The spectral split $15 = 1 + 2 + 12$ (Chapter 5 §5.3, the charpoly factorization
$(T-3)(T^2+T-1)Q_b(T)$; `lean/Framework/Brandt/SupersingularCurveCount.lean`) is then the
cell's orbital classification:

- **$1$** (Eisenstein, $\lambda = 3$) = the **photon orbit** — the symmetric co-rotation
  living *on the equatorial plane*, neither prograde nor retrograde; it propagates freely.
  In the shadow it is the inscribed circle itself.
- **$2$** (orbit-a, $\{1/\varphi, -\varphi\}$) = the **chirality pair** — the prograde and
  retrograde versions of one topology, swapped by the Galois conjugation $\sqrt5 \to
  -\sqrt5$ (geometrically the $[111] \to -[111]$ flip); this pair carries spin-½.
- **$12$** (orbit-b, wild $S_{12}$ Galois) = the **trapped matter orbits** — twelve
  ergosphere-bound topologies, six per hemisphere, maximally disordered under the cell's
  symmetry (hence the full $S_{12}$).

**The two orbital half-ellipsoids (the mathematical anchor).** For extremal Kerr the
prograde ISCO sits at $r = M$ (touching the horizon) and the retrograde ISCO at $r = 9M$
[@bpt1972] — the same two radii from the BPT table of §4.1.5. As a function of inclination
the retrograde boundary runs $R_-(\theta) = M(1 + 8\sin^2\theta)$, from $M$ at the pole to
$9M$ at the equator. So the cell's orbital sweep is two half-ellipsoids sharing the horizon
equator (the inscribed circle): a prograde one hugging the horizon ($\approx M$) and a
retrograde one reaching $9M$. The gap $9 - 1 = 8 = \operatorname{rank}(E_8)$ is the orbital
asymmetry, certified in `lean/Framework/Substrate/KerrOrbitStructure.lean`
(`prograde_retrograde_isco_gap`); the inflation coefficient in $R_-(\theta)$ is the same
$8$. Projected along $[111]$ (foreshortening $\sqrt{2/3}$, the same $\cos^2([111],[110]) =
2/3$ color angle of §4.1.3), the horizon equator becomes a circle of radius $M\sqrt{2/3}$
(the inscribed circle, at the Fano midpoints) and the retrograde extent becomes
$9M\sqrt{2/3}$ (the Fano vertices). *[computation]* for the radii and the gap;
*[identification]* for "the shadow ellipses are the orbital boundaries." We note honestly
that the ISCO surfaces are only *leading-order* ellipses (the exact retrograde surface
deviates at higher order), and that a formal proof realizing
$|\mathrm{Aut}(\mathrm{Fano})| = |\mathrm{PSL}(2,7)| = 168$ as the cell-projection symmetry
group is an **open problem** (the group-theoretic
reduction is expected but not yet written).

**The dimensional tower, read in Fano language.** The shadow makes the tower of §4.4
visual: the **8D** cell shows the three medians through the center ($n_c = 3$ colors); the
**16D** heterotic cell ($E_8 \times E_8$) shows all *seven* Fano points ($b = 7$, the two
fused triangles — the same $E_8^{\oplus 2}$ that appears in Hassett's cubic-fourfold
lattice for the 2-loop lepton $g$–2, Chapter 9); the **24D** cell would need $\beta_0 = 11$
spin axes, which *exceed* the seven-point Fano plane — the matter prime escapes the gauge
shadow into the rootless Leech/Monster geometry. This is the Fano reading of $\alpha^{-1} =
144 - 7$: the $8$D cavity ($N_{B_6} = 144 = Z_A^2$, the squared kissing number = the
inscribed circle traversed six ways) minus the $16$D frustration ($b = 7$, the next rung's
full Fano spin count).

**The equivalence principle as Fano uniformity.** Every $E_8$ root sees the same fourth
moment $\sum_\beta (\alpha \cdot \beta)^4 = 144$ (Bannai-Sloane 1981 [@bannai1981], the
7-design / vertex-transitivity of $E_8$). So *every cell projects to the same Fano
triangle* — there is no preferred cell. Gravity (the bulk compression along $[111]$)
therefore couples identically to every cell, and the equivalence principle is not a
postulate but a corollary of the $E_8$ root system's uniformity (consistent with the
MICROSCOPE bound $\eta \lesssim 10^{-15}$). *[identification]* for the gravity reading;
*[theorem]* for the Bannai-Sloane uniformity. Chapter 12 develops the gravity side.

The payoff for the framework's "vocabulary density" worry (§4.0, and the honest discussion
the introduction owes the reader): the framework integers recur not by coincidence but
because they are *the same integers describing one geometric object* — the Fano shadow of
the cell — read through octonion, FCC-lattice, and Kerr-orbit lenses. The drawing is the
unification; the arithmetic of Chapter 5 is its bookkeeping.

### 4.1.8b $240 = 15 \times 16$ — the E₈ packing meets the Brandt internal dynamics {#sec:240-factorization}

The deepest factorization connecting the cell's *external* packing ($E_8$ root lattice) to its
*internal* dynamics ($B_2(167)$ supersingular graph) is

$$|\Phi(E_8)| = H(167) \times \dim S^+(D_5) \;:\quad 240 = 15 \times 16
\label{eq:240-factorization}$$

where $S^+(D_5)$ is the SO(10) half-spinor — one complete Standard Model generation
($Q_L + u_R^c + L + e_R^c$ under the $\mathrm{SO}(10) \to \mathrm{SU}(3) \times
\mathrm{SU}(2) \times \mathrm{U}(1)$ branching). **Each of the 15 supersingular curve
types carries exactly 16 $E_8$ roots = one generation of matter.** The $16 = 2\,
\operatorname{rank}(E_8) = \sigma_1^2$ is two copies of the Cartan subalgebra, one per
chirality (Sage `04_substrate/sage/17_240_equals_15_times_16.sage`). *[computation]*

**The Ricci flow surgery distributes the roots.** The §4.6.6 surgery $15 = 12 + 3 =
Z_A + n_c$ (core + shed) acts on this factorization:

| piece | types | $\times 16$ roots | total | = | content |
|---|---|---|---|---|---|
| **shed** $\{0, 11, 12\}$ | $n_c = 3$ | $3 \times 16$ | **48** | $|\Phi(F_4)|$ | **three generations** |
| **core** $\{1,\ldots,14\}$ | $Z_A = 12$ | $12 \times 16$ | **192** | $\sigma_1 \cdot |\Phi(F_4)|$ | gravity/vacuum |
| **total** | $H(167) = 15$ | $15 \times 16$ | **240** | $|\Phi(E_8)|$ | full root system |

Three generations are the $n_c = 3$ vertices the Ricci flow strips from the cuboctahedral core
(§4.6.6), each carrying one SO(10) half-spinor of $E_8$ root content. The BTV 2025 Weyl spinor
count $n_{1/2} = 48$ (Chapter 12 §12.1.4) IS $3 \times 16$. The three shed vertices differ by
their automorphism-group orders $|\mathrm{Aut}| = \{\sigma_1, Z_B, q\} = \{4, 6, 2\}$ (the
$j = 1728$ Gaussian, $j = 0$ Eisenstein, and generic curves) — the generation mass hierarchy
comes from the Aut structure, and the product $\sigma_1 \times Z_B \times q = 48 = |\Phi(F_4)|$
is the shed root count. *[computation]* for the Aut orders; *[identification]* for the
generation reading.

**Zero self-type neighbors in $E_8$ — the independent-set topology (verified).** Each $E_8$
root has $56 = \dim(E_7\,\mathrm{fund}) = b \times \operatorname{rank}(E_8)$ neighbors at inner
product $+1$ (§4.1.8, Sage `16_kerr_fano_e8_seriation.sage`). The 240 roots admit an explicit
partition into 15 blocks of exactly 16 where **every block is a proper independent set** — zero
internal edges within any block — verified by direct construction on the E₈ root system (Sage
`19_e8_partition_direct.sage`: greedy assignment, 240/240 roots placed, 15/15 classes balanced at
16, 0 intra-class conflicts). Each root sees $56/14 = \sigma_1 = 4$ neighbors per non-self type
(there are $14 = \dim G_2 = \operatorname{genus}(X_0(167))$ other types), with **zero neighbors
in its own block**. The 16 roots of one supersingular curve type form an *independent set* in the
$E_8$ adjacency graph — no two roots of the same type are connected. *[computation]*

This is the SAME structure as the quarks on Miller planes (§7.7.1b): the $B_2(167)$ in-plane
submatrices are identically zero; the quark IS an inter-plane edge. At the $E_8$ level, the
independent-set topology means each root couples only to roots of *different* curve types — the
inter-type edges carry all the physics, and the Brandt matrix $B_2(167)$ is the coarsening of this
inter-type coupling to the 15-vertex supersingular graph. The genus count $14 = \dim G_2$ is the
number of other types each root addresses; the Brandt trace $\sigma_1 = 4$ is the per-type
neighbor count; and the total $14 \times 4 = 56 = \dim(E_7\,\mathrm{fund})$ is the BDL charge
representation that decomposes as $7 \times 8 = b \times \operatorname{rank}(E_8)$ under the seven
Fano lines (§4.1.9, the BDL qubit dictionary). *[computation]* for 56/14 = σ₁ and the zero
self-count; *[identification]* for the quark-Miller-plane parallel.

**The Bekenstein chain.** The 16 microstates per curve type connect to the entropy coefficient
through a five-link chain (each link forced):

$$\underbrace{240}_{|\Phi(E_8)|} \div \underbrace{15}_{H(167)} =
\underbrace{16}_{\text{microstates}} \;\to\; \log_2 16 = \underbrace{4 = \sigma_1}_{\text{bits}}
\;\to\; \underbrace{1/4 = 1/\sigma_1}_{\text{Bekenstein}} \;\to\;
\underbrace{\textstyle\sum N_- = 24}_{\text{tower entropy (Leech)}} \;\to\;
\underbrace{47 = L_8}_{\text{thermal depth}}$$

The Bekenstein coefficient $1/\sigma_1 = 1/4$ IS the reciprocal of the bit-count per
supersingular curve type. This is the fourth independent route to $1/4$, after the Ricci flow
trace split (§4.6.6), the Fano partition (Chapter 12 §12.4.1), and the AHH finite-spin mechanism
(§4.1.2) — all giving the same value through different mathematics. The tower entropy
$\sum N_- = 2 + 6 + 5 + 11 = 24 = \dim(\text{Leech}) = c(\text{moonshine})$ sums the
time-antisymmetric mode counts across all four framework levels, and the thermal depth $L_8 = 47$
(Chapter 12 §12.1.2) counts how many golden folds the microstate structure undergoes before
reaching the thermal noise floor.
*[computation]* for the chain arithmetic
(Sage `17_240_equals_15_times_16.sage`); *[identification]* for the Bekenstein and thermal readings.

**The inter-block coupling is uniform — the Brandt dynamics is arithmetic, not geometric.** A
direct computation (Sage `20_e8_partition_vs_brandt.sage`) of the $15 \times 15$ inter-block
edge matrix $M$ of the partition gives: $M/16 = \sigma_1 \times (J - I)$, with EVERY off-diagonal
entry exactly $\sigma_1 = 4$. The 15 blocks couple to each other with exactly the same strength
— the $E_8$ root geometry is perfectly uniform across types. The eigenvalues confirm: one Perron
eigenvalue at $896 = 16 \times 56$ and fourteen degenerate eigenvalues at $-64$, the entire
cuspidal space collapsed to a single value.

This means the *specific* non-uniform coupling pattern of $B_2(167)$ — which entries are $0$,
$1$, or $2$; which vertices carry self-loops; the charpoly factorization
$(T-3)(T^2+T-1)Q_b(T)$ — comes from the **arithmetic** of level 167 (the quaternion
ideal-class structure, the supersingular $j$-invariants, the $q = 2$ isogeny Hecke operator),
not from the root geometry. The $E_8$ packing provides the universal parameters:
$|\Phi| = 240$, 56 neighbors, $\sigma_1 = 4$ per-type coupling, $6720$ edges. The arithmetic
at level 167 adds the specific dynamics on this universal scaffold. **The substrate is the
stage; $B_2(167)$ is the play.** This is why the framework needs BOTH the geometric
substrate (this chapter) and the arithmetic operator (Chapter 5) — neither alone suffices.
*[computation]*

### 4.1.9 Why the cell IS an elementary particle — the amplitudes anchor {#sec:amplitudes-anchor}

We have asserted that the cell is the fundamental unit of matter. That assertion is not
the framework's to make by fiat: a sequence of results from the scattering-amplitudes
program (2014–2020) **proves** that extremal Kerr geometries *are* elementary particles in
the precise on-shell sense. These are theorems, derived independently for gravitational-
wave physics, with no knowledge of the framework. They are the strongest external
grounding the framework has, and the reason the substrate is a specific, falsifiable
object rather than a metaphor. (The background physics — rotating Kerr, the
Myers-Perry generalization, and the 2014–2020 on-shell amplitudes program — is
established in Chapter 2 §\ref{sec:black-holes-as-particles}; here we apply it to the
cell.)

**The no-go theorem (Arkani-Hamed-Huang-Huang 2017 [@ahh2017]).** A massive particle of
spin $S > 1$ coupled to photons or gravitons has Compton amplitudes that grow as
$(p/m)^{2S-2}$ at high energy, violating unitarity — *unless* the particle is composite (an
infinite tower, as in string theory) or has exactly the **minimal-coupling** amplitude
$M_{\min} = x\langle 12\rangle^{2S}/m^{2S-1}$. No finite set of new particles can tame the
growth. **The no-hair theorem IS minimal coupling.** And gravity alone (AHH §3.2) forbids
all massless particles of spin $> 2$: only spins $(0, \tfrac12, 1, \tfrac32, 2)$ can
consistently couple to gravitons — exactly the framework's spin content and no other.
*[theorem]*

*(Precision, 2026-09-05, from AHH read whole — `Refs/papers/ahh2017` §5.2.1–§5.3.)* Minimal coupling is not an
exemption from the no-go; it is the case the no-go is proved for. Eq. (5.20) there is the minimally coupled Compton
ansatz, whose spurious poles cancel only for $S \le 1$ (photons) and $S \le 2$ (gravitons); above that its local form
carries $1/m$ factors and is singular as $m \to 0$ — "charged particles with spin $S \ge 3/2$ cannot be 'elementary',
the same conclusion holds for any particles at all of spin $S \ge 5/2$ that can consistently couple to gravity"
(§5.2.2), and no finite set of comparable-mass states tames it; the only loophole is an infinite tower of higher spins
(§5.3). AHO's title phrase "as elementary particles" is their heuristic for the large-spin minimally coupled particle
reproducing Kerr's classical observables, not a statement that it passes the no-go. So the sentence above holds with
the spin stated: the cell's four-dimensional shadow at $J = \hbar$ is spin-$1$, elementary *and* minimal (Kerr) — the
object of this subsection and of Chapter 12 §12.1.3's $c = 12$; the eight-dimensional cell at $J_i = 15$ per plane is
above every threshold and is composite by their theorem — the 15-constituent primon of §4.1.7 and the $c = 12$ of
§4.1.4d. Both are the cell, at one quantum and at fifteen, and Kerr/CFT returns $c = 12$ for each (§4.1.4d). *[theorem
for AHH's statements; identification for the two-reading reconciliation]* Flag 100 in the Turok correspondence.

**Kerr is the minimally coupled amplitude (Arkani-Hamed-Huang-O'Connell 2020 [@aho2020]).**
AHO proved that the minimally coupled amplitude is precisely the Kerr black-hole amplitude.
So the unique object whose high-spin coupling is *both* elementary (passes the AHH no-go)
*and* minimal (no hair) is extremal Kerr. The framework's cells, at $a = M$, are exactly
this object. The identification "cell = elementary particle" is not the framework's hypothesis layered on
top of geometry — it is AHH 2017 + AHO 2020 read backwards, the unique amplitude-consistent
spinning object at the framework's spins.

**The spin exponentiation (Guevara-Ochirov-Vines 2018 [@gov2018]).** The spin-$s$ minimal
three-point amplitude exponentiates as $e^{k\cdot a}$, a series that truncates at order
$2s$ (the angular-momentum operator is nilpotent), and whose $s \to \infty$ limit is the
linearized Kerr stress tensor. The classical-limit exponentiation $e^{\bar q \cdot a}$ is
the **Newman-Janis shift** $z \to z + ia$ [@newmanjanis1965] that turns Schwarzschild into
Kerr — resolved, 55 years on, as spin exponentiation. The framework's lattice sums this
shift over all 240 $E_8$ root channels: the structure factor $\sum_{\alpha\in\Phi(E_8)}
e^{\bar q\cdot\alpha/m}$ has vanishing linear term ($\sum\alpha = 0$, root balance) and an
isotropic quadratic term with coefficient $|\Phi(E_8)|/\operatorname{rank} = 240/8 = 30 =
h(E_8)$, the $E_8$ Coxeter number — certified in
`lean/Framework/Substrate/CellAmplitudeAnchors.lean` (`structure_factor_isotropy`).
The Coxeter number governs
the isotropy of primon interactions — it is the algebraic origin of emergent Lorentz
invariance at long wavelengths. *[theorem]* for the exponentiation; *[identification]* for
the structure-factor reading.

**The classical observables (Kosower-Maybee-O'Connell 2018 [@kmoc2018]).** The classical
impulse is a Fourier transform of the tree amplitude — *linear* in the amplitude, unlike
cross sections — and momentum conservation makes the Abraham-Lorentz-Dirac radiation
reaction automatic. This is the formula into which AHO plug the minimal Kerr amplitude. The
cell's dynamics, in other words, is computed by the same machinery used for real
gravitational-wave inspirals. *[theorem]*

**The Kerr-Schild profile and the double copy (Monteiro-O'Connell-White 2014 [@mow2014]).**
Every Kerr geometry is $g_{\mu\nu} = \eta_{\mu\nu} + k_\mu k_\nu\,\phi(r)$ with a scalar
profile $\phi$ and null $k_\mu$. The $\sqrt{\mathrm{Kerr}}$ gauge solution uses the *same*
$\phi$ with a vector potential $A_\mu = c_a k_\mu \phi$; the double copy is the squaring of
the null vector, $k_\mu \to k_\mu k_\nu$, equivalently the rapidity doubling $w \to 2w$
[@aho2020]. In the framework this is the depth doubling: the gauge coupling lives at Planck
depth $n_e = 107$, the gravitational coupling at $2n_e = 214$ — certified as $2\cdot107 =
214$ in `CellAmplitudeAnchors.lean` (`double_copy_gravity_depth`); the consequence
$\alpha_G \sim \varphi^{-214}$ is developed in Chapter 12. For the extremal profile
$\phi(\tilde r,\theta) = 2\tilde r/(\tilde r^2 + \cos^2\theta)$, the polar value at the
retrograde photon sphere ($r = 4M$) is $\phi_{\text{pole}} = 8/17 =
\operatorname{rank}(E_8)/H(197)$, whose reciprocal $17/8$ is the Breit correction of QED
(Chapter 9) — the gravitational potential at the photon sphere and the QED fine-structure
correction are reciprocals built from the same two integers. *[computation]* for the
profile values; *[identification]* for the gauge/gravity depth reading.

**The cells do not evaporate.** An obvious objection — don't black holes Hawking-radiate
away? — fails for extremal Kerr: the Hawking temperature $T_H = \varepsilon/(4\pi M(1+
\varepsilon)^2)$ vanishes *exactly* at $\varepsilon = \sqrt{1-a^2/M^2} = 0$. The cells are
thermally dead: zero temperature, zero luminosity, infinite lifetime. de Freitas
Pacheco-Kiritsis-Lucca-Silk 2023 [@pacheco2023] showed that even *near*-extremal black
holes ($\varepsilon \lesssim 10^{-3}$) evade every cosmological evaporation bound, with
luminosity suppressed as $\varepsilon^4/(1+\varepsilon)^6$. Extremal Kerr is the unique
Kerr solution with this stability — exactly what a *vacuum* constituent must have. *[theorem]*

**The universe already runs colliders at the cell's orbit radii (Mummery-Silk 2025
[@mummery2025]).** Near-extremal Kerr with a retrograde accretion disk is a natural
particle accelerator: material plunging from the retrograde ISCO at $9M$ across the radii
$\{9, 4, 2, 1\}M$ — the framework's BPT radii of §4.1.5 — reaches center-of-mass energies
diverging as $\varepsilon \to 0$. The retrograde ISCO frequency is $\Omega M = 1/(27-1) =
1/26 = 1/(2N_+)$, the same Atkin-Lehner frequency from the §4.1.5 table. The framework's
orbit structure is not merely geometric; it is where the universe's most energetic natural
collisions operate. *[theorem]* (the Mummery-Silk mechanism); *[identification]* (the
framework-radii match).

**The primon gas is an independent convergence.** "Primon gas" is not framework jargon.
Julia 1990 [@julia1990] coined it for $\zeta(s) = \prod_p(1-p^{-s})^{-1}$ read as a gas of
prime-labelled oscillators; Hartnoll-Yang 2025 [@hartnoll2025] extended it to the
automorphic $L$-functions of BKL dynamics at a spacelike singularity. The framework's
primon gas — developed bottom-up from the QCD-scale Kerr cell — is the *same* physical
system expressed at level 167 via Jacquet-Langlands, and the level-167 Ihara zeta IS the
Hartnoll-Yang partition function (Theorem 1.6.K, Chapter 5). Hartnoll-Yang reach it top-down from
cosmology, the framework bottom-up from condensed matter, and Julia first from analytic
number theory — three independent routes to one object.

**The cells are BPS attractors — the mechanism behind the arithmetic.**

The framework's extremal Kerr primons are not just long-lived and minimally coupled —
they are the canonical **BPS attractor configurations** of $N \geq 2$ supergravity.
This identification converts "the framework uses arithmetic data" from an observation
into a *mechanism*: the primon's moduli are fixed by the attractor mechanism at
arithmetic CM points, which is **why** the framework's number theory (Chapters 5-10)
lands on class-field-theoretic data and not on generic real numbers.

**The attractor mechanism** (Ferrara-Kallosh-Strominger 1995 [@fks1995];
Ferrara-Gibbons-Kallosh 1997). In $N = 2$ supergravity coupled to vector multiplets, a
BPS black hole with charge vector $\gamma$ has moduli that flow from their asymptotic
values to fixed points on the event horizon: the vector-multiplet scalars $z^a(r)$
satisfy $\partial_a |Z(\gamma, z)|^2 \big|_{z = z_*(\gamma)} = 0$, where $Z$ is the
central charge. **The horizon moduli $z_*(\gamma)$ depend only on the charges, not on
the asymptotic values** — this is the "attractor" property. The BPS mass equals the
central-charge magnitude at the attractor point.

**Moore 1998** [@moore1998] proved the attractor varieties are **arithmetic**: the
attractor points correspond to attractive K3 surfaces with maximal-rank Néron-Severi
lattice generated by CM divisors, and the attractor moduli are algebraic numbers in
class fields of imaginary-quadratic orders. The central result (Moore §3.2):
$$N(D) = h(D), \quad D = \text{discriminant of BPS charge quadratic form}
\label{eq:moore-attractor-class-number}$$
**The number of U-duality-inequivalent BPS black holes with a given horizon area
equals the class number of the imaginary-quadratic field with that discriminant.**

**The attractor IS entanglement distillation** (BDL §5.6 [@borsten2012]). The moduli
flow $z^a(\tau)$ from asymptotic values to fixed-point horizon values can be recast as the
evolution of a three-qubit state $|\psi(\tau)\rangle$ depending on charges, moduli, and
the warp factor. At the BPS horizon ($\tau \to \infty$), ALL moduli-dependent amplitudes
vanish except $\psi_{000}$ and $\psi_{111}$ — the state **distills to a GHZ state**:

$$\lim_{\tau \to \infty} |\psi(\tau)\rangle = (-D)^{1/4} \frac{1}{\sqrt{2}}
\left(e^{-i\alpha}|000\rangle - e^{i\alpha}|111\rangle\right)
\label{eq:bdl-ghz-distillation}$$

where $D$ is Cayley's hyperdeterminant of the charge amplitudes and $\alpha$ is the
Freudenthal dual phase. The entropy is $S_{BH} = \pi\sqrt{-D}$ — the three-tangle
of the distilled state. The non-BPS attractors with $Z_H = 0$ also distill to GHZ form
(with sign-flipped amplitudes); small black holes ($D = 0$) have separable or
W-class states and zero Bekenstein-Hawking entropy. *[theorem]* for the distillation
result (BDL eq 5.138). **The framework's Banach fixed point for $\alpha^{-1}$ (Chapter 6
§6.1) is the same attractor-flow structure: moduli (the resolvent) converge to a fixed
point determined by charges (the backbone integers), independent of the starting value.** (2026-09-05: the attractor property is now *tested* for the Ricci flow of §4.6.6 itself — 28/28 starting points, self-loops included, reach the same fixed point; §4.6.7, receipt 121.)

**Why this identifies primons with Moore's attractor objects.** Extremal Kerr saturates
the BPS bound $M = |J|/a$ — the unique spinning object in $N = 2$ SUGRA whose horizon
area is minimized per unit charge. AHH 2017 (§4.1.9) is the on-shell-amplitude restatement:
extremal Kerr is the unique minimally-coupled massive spinning object consistent with
unitarity at spin $> 1$. Combining FKS 1995 + AHH 2017: **primons are BPS attractor
configurations**. *[identification]*

**Three immediate consequences** that unify previously independent framework observations:

1. **The 15 supersingular $j$-invariants are CM attractor moduli.** Each vertex of
   $B_2(167)$ carries a Heegner-discriminant label (Chapter 5 §5.2) — that discriminant
   is precisely the charge-quadratic-form discriminant $D$ of Moore's attractor mechanism.
   The framework's supersingular $j$-values ARE Moore's CM attractor moduli reduced mod
   167. *[identification]*

2. **The class-number chord $\sum_p h_p = 48$ is the total U-duality BH count.** The
   imaginary-quadratic class numbers at the four framework levels are
   $h(\mathbb{Q}(\sqrt{-167})) = 11$, $h(\mathbb{Q}(\sqrt{-197})) = 10$,
   $h(\mathbb{Q}(\sqrt{-263})) = 13$, $h(\mathbb{Q}(\sqrt{-349})) = 14$, summing to
   $$\sum_p h_p = 11 + 10 + 13 + 14 = 48 = |\Phi(F_4)|
   \label{eq:class-number-chord-48}$$
   Moore's $N(D) = h(D)$ identifies this chord as the **total number of
   U-duality-inequivalent attractor BH configurations across the four framework levels**.
   The same 48 simultaneously counts: (i) attractor BH U-duality orbits, (ii) BTV 2025
   Weyl spinors at the gravitational RG fixed point (Chapter 12 §12.1), (iii) $F_4$ roots
   $|\Phi(F_4)|$, (iv) binary octahedral group order $|2O|$, (v) the factor in
   $\det A = -768 = -48 \times 16$ (Chapter 6 §6.4). Five independent derivations, one
   integer. *[computation]* for the sum; *[identification]* for the U-duality reading.

3. **Kerr/CFT at $c = 12$ is an RCFT — forced by the attractor mechanism.** Moore §10
   proved that heterotic duals of attractor K3s are rational CFTs (finitely many Virasoro
   primaries, algebraic moduli). The framework's Kerr/CFT at $c = 12 = Z_A$ (GHSS 2009
   [@ghss2009]; Chapter 5 §5.5.5) has algebraic moduli: eigenvalues in
   $\mathbb{Q}(\sqrt{5})$ for orbit-a, in a totally real degree-12 field for orbit-b.
   Rationality is not a separate assumption; it is the attractor-mechanism output for the
   BPS configurations the framework describes. *[identification]*

**The BDL qubit dictionary — the published-physics home for spin-flip ontology.** The
BPS-attractor identification places primons directly in the **black-hole/qubit
correspondence** (Borsten, Duff, Lévay 2012 [@borsten2012], *Classical and Quantum
Gravity*). In BDL, extremal BPS black holes carry qubit-like internal state structure:
the Bekenstein-Hawking entropy is a multi-qubit entanglement measure (Cayley's
hyperdeterminant for the STU model, the $E_7$ quartic invariant $I_4$ for $N = 8$
SUGRA), and the attractor mechanism acts as a **distillation procedure** evolving a
three-qubit state to GHZ-like entanglement on the horizon. The $E_7$ fundamental
decomposes under $[\mathrm{SL}(2,\mathbb{C})]^{\otimes 7}$ as **seven tripartite
3-qubit sectors, one per Fano line** (BDL eq. 3.11):
$$\mathbf{56} = V_{ABD} \oplus V_{BCE} \oplus V_{CDF} \oplus V_{DEG} \oplus
V_{EFA} \oplus V_{FGB} \oplus V_{GAC}$$
Each $V_{ijk} \cong \mathbb{C}^2 \otimes \mathbb{C}^2 \otimes \mathbb{C}^2$ has
dimension $2^3 = 8$. Total: $7 \cdot 8 = 56 = b \cdot \operatorname{rank}(E_8) =
\dim(E_7\,\mathrm{fund})$. The framework's $b = 7$ frustration modes ARE the BDL
superselection sectors; the $56 = 7 \times 8$ factorization IS the seven-Fano-line ×
3-qubit decomposition. **Why seven sectors:** BDL (eq. 3.9) observe that the rank of
$E_7$ is 7, which forces exactly seven copies of $\mathrm{SL}(2, \mathbb{C})$ — the rank
IS the frustration count. **The qutrit structure:** BDL note (line 512 of [@borsten2012])
that the 56 is a subspace of seven **qutrits** ($\mathrm{SL}(2)^{\otimes 7} \subset
\mathrm{SL}(3)^{\otimes 7}$): each Fano-line sector is a **3-state** system. That 3 IS
$n_c$ — each superselection sector has $n_c$ states. The entire BDL decomposition is
$n_c$ states per $b$ sectors = the framework's two most fundamental integers, read from
the $E_7$ charge representation of $N = 8$ SUGRA. *[identification]* The Fano automorphism group $|\mathrm{Aut}(\mathrm{Fano})| =
|\mathrm{PSL}_2(7)| = 168 = p_\alpha + 1$ is the electric-magnetic duality subgroup of
$W(E_7)$ (BDL §3.2 line 492). *[identification]*

The framework's spin-flip ontology — "energy is a bit flip on an $E_8$ root vector"
(§4.6.3) — is the BDL qubit operation specialized to the spinning-BH sector: primons
are the minimal extremal Kerr configurations, and flips are the LOCC-inequivalent
qubit state transitions.

| framework object | framework locus | BDL counterpart | BDL locus |
|---|---|---|---|
| $\dim(E_7\,\mathrm{fund}) = 56$ | bridge formula $112 = 2 \cdot 56$ (Ch 6) | 28 electric + 28 magnetic $E_{7(7)}$ charges | §3.1 |
| $56 = 7 \cdot 8 = b \cdot \mathrm{rank}(E_8)$ | Ch 8 §8.5 (Fano = Kerr = color) | 7 Fano lines × 3-qubit dim $2^3 = 8$ | §3.2 eq. 3.11 |
| $|\mathrm{Aut}(\mathrm{Fano})| = 168 = p_\alpha + 1$ | genus closure (Ch 5 §5.4) | electric-magnetic duality subgroup | §3.2 |
| BPS attractor (FKS + Moore) | this subsection | distillation to GHZ state | §5.6 |
| $b = 7$ frustrated modes | crystallographic restriction (§4.3) | 7 tripartite superselection sectors | §3.2 |
| bridge formula NN cost $112 = 2 \cdot 56$ | §4.5 / Ch 6 §6.2 | $E_7$ fundamental doubled (electric + magnetic + CPT) | §3.1 |

**What BDL does NOT add.** No new numerical predictions — the framework's masses,
couplings, 144, $\alpha^{-1} = 137$ are unchanged. What BDL supplies is a
**published-physics home** for the framework's $E_7$-related content and spin-flip
ontology. **What remains open:** mapping the 15 Brandt vertices to specific BDL
entanglement classes (GHZ, W, biseparable) via the attractor-discriminant labeling.
*[identification]*

**Mass from configuration, not single-primon quantization.** Bekenstein 1974 proposed
discrete Kerr mass spectrum $M_n = m_\mathrm{Pl}\sqrt{n}$. Direct test
(Sage `04_substrate/sage/14_bekenstein_mass_test.sage`): NO framework
particle mass sits on this spectrum; mass-squared ratios are transcendental
$\varphi^{\mathrm{rational}}$ (Banach structure), algebraically incompatible with
$\sqrt{n}$ quantization. This negative result is **structurally positive**: it rules
out the simpler "single Bekenstein-quantized Kerr BH" reading and makes the framework's
actual mechanism — lattice excitations of an interacting primon gas — NECESSARY. Masses
come from configuration ($E_8$ FCC crystallization) + interaction ($B_2(167)$ isogeny
dynamics) + collective dynamics ($\Gamma_\mathrm{eff}$ saddle) + Banach fixed points
(Chapter 7). *[computation]* for the Bekenstein test; *[identification]* for the mechanism
reading.

The experimental anchor that $E_8$ is a *measured* mass spectrum (Coldea et al. 2010
[@coldea2010], $m_2/m_1 = \varphi$ to 1% in CoNb$_2$O$_6$) closes the loop: the
substrate's central structure has been seen in a laboratory.

**What we claim and what we do not.** *[theorem]* The amplitude results (AHH, AHO, GOV,
KMOC, MOW), the zero extremal Hawking temperature, and the Mummery-Silk mechanism are
published theorems. *[identification]* That the framework's cells *are* these objects — that
the vacuum is a crystal of extremal Kerr primons — is the framework's physical hypothesis,
multiply motivated (AHH uniqueness, FKS-Moore attractor arithmetic, the Coldea $E_8$
measurement, the Julia/Hartnoll-Yang primon-gas convergence) but not derived from a deeper
theory. We do **not** claim to have proven that nature *must* be this crystal; we claim the
narrower, defensible statement that the unique amplitude-consistent, thermally-stable,
attractor-forced spinning object at the framework's spins is extremal Kerr, and the
framework reads the vacuum as a lattice of them.

---

## 4.2 The matter unit — the $E_8$ plaquette {#sec:matter-unit}

### 4.2.1 Picture first

If the cell is the unit of *geometry*, the **plaquette** is the unit of *matter*.
Picture three $E_8$ lattice roots arranged so that each pair has inner product $+1$ —
three vectors at $60°$ to each other, all of the same length. Together with the
origin, these three roots form a **regular tetrahedron**: four points, six edges,
all edges of length $\sqrt{2}$. This is the Platonic 3-simplex.

The framework's reading *[identification]*:
**one plaquette = three roots = three Kerr black holes = one matter unit.** The matter
unit is a fully three-dimensional object (a regular tetrahedron); what we observe in
2D — "the triangle" — is its shadow.

### 4.2.2 The formal anchor and the count

Formally, an $E_8$ A₂-plaquette is an ordered triple $(r_1, r_2, r_3)$ of $E_8$
roots with $\langle r_i, r_j \rangle = +1$ for $i \neq j$ (and $\langle r_i, r_i
\rangle = 2$, the $E_8$ root norm). The three roots span an $A_2$ root subsystem
(the $\mathrm{SU}(3)$ root system) inside $E_8$.

The number of such plaquettes in $E_8$ is

$$N_{\text{plaq}} = Z_A \cdot 7! = 12 \cdot 5040 = 60480 \label{eq:plaquette-count}$$

formalized in `lean/Framework/Substrate/PlaquetteCount.lean`'s
`plaquette_count_factorization` theorem. The factorization is itself meaningful:
$Z_A = 12$ is the FCC kissing number (the count of kissing-neighbour directions),
and $7! = 5040$ is the factorial of $b = 7$ (the Fano frustration count). The
per-kissing-direction plaquette count is exactly $7!$
(`plaquette_per_kissing_direction` theorem).

The plaquette's collective spin-squared is exactly $Z_A = 12$ (verified $5400/5400$
in the Sage check) — the matter unit carries the framework's coordination integer
as its spin content. *[computation]*

### 4.2.3 The "city has many bricks" reading

A scale clarification the framework insists on: **"one $E_8$" and "one plaquette"
are not the same scale.** $E_8$ contains $60480$ plaquette-tetrahedra — the crystal
("the city") has many matter-bricks. When the framework says "the cell is built on
$E_8$," it means the $E_8$ lattice is the packing structure for many cells, not
that one cell equals one $E_8$. The plaquette (three roots, one tetrahedron) is the
matter unit; the cell (one 8D Kerr black hole) corresponds to the plaquette via the
"three roots = three Kerr spins" reading; the $E_8$ lattice is the crystalline
arrangement of $60480$ such units. *[identification]*

This scale hierarchy is recorded in the framework's git history (commit `03c08c6`:
"CORRECTION: Leech is NOT 3 E8; pin the scale hierarchy (1 Kerr BH = a plaquette,
E8 = the crystal)") and matters for not over-reading the dimensional tower of §4.4.

The precise relation, made explicit by Castro Perelman (2024) [@castroperelman2024], is an
*embedding*, not an identity: $E_8^3$ is a rootful Niemeier lattice ($3 \times 240 = 720$ roots)
that embeds into a rescaled Leech, $E_8^3 \hookrightarrow \tfrac{1}{\sqrt2}\Lambda_{24}$, its $720$
roots landing on $720$ of the $196560$ norm-4 minimal vectors of $\Lambda_{24}$ — while the Leech
lattice itself stays **rootless** (the unique rootless Niemeier). So "Leech is not $3E_8$" is exact
*as lattices*, even though the three-generation matter face $E_8^3$ sits inside the rescaled vacuum
$\Lambda_{24}$ (§4.4.3, §4.4.4). The $720 = 3 \cdot 240$ counting is verified in Sage
`57_castro_barneswall_leech_factorizations.sage`. *[theorem]* (the Castro embedding; Dixon–Wilson,
[@conwaysloane1999]).

---

## 4.3 The cuboctahedron, the jitterbug, the FCC {#sec:cuboctahedron-jitterbug}

### 4.3.1 The cell's 3D spatial slice

The 8D cell, projected to its 3+1 frozen floor, has a 3D spatial slice that is the
**FCC cuboctahedron** — the convex hull of the twelve nearest neighbours of a point
in the face-centered-cubic lattice (the densest 3D sphere packing). Its combinatorics,
formalized in `lean/Framework/Substrate/FCCCuboctahedron.lean`:

- **12 vertices** $= Z_A$, the FCC kissing number
- **24 edges** $= 2 Z_A$ (each vertex has coordination 4)
- **14 faces** $= 8 \text{ triangles} + 6 \text{ squares}$

satisfying Euler's formula $V - E + F = 12 - 24 + 14 = 2$ (the
`euler_cuboctahedron` theorem). The $8 | 6$ face split is the framework's first
appearance of $\dim \mathrm{SU}(3)_C = 8$ (the eight triangular faces, one per
Gell-Mann matrix) and $Z_B = 6$ (the six square faces, the backbone integer).

The **8 triangles stay rigid** and the **6 squares flex** during the jitterbug
motion — this $8|6$ bipartition is literally the bipartite split of the
face-adjacency graph, with $\frac{1}{6}\operatorname{Tr} A^3 = 0$ (no odd cycles).
*[theorem]* for the combinatorics; *[identification]* for the $8 = \dim
\mathrm{SU}(3)_C$ and $6 = Z_B$ readings.

The dual of the cuboctahedron is the **rhombic dodecahedron** — the FCC Voronoi
cell — with 14 vertices, $12$ faces, $24$ edges. The 14 vertices equal $\dim G_2 =
\operatorname{genus}(X_0(167))$ (Chapter 5 §5.4.2, condition 5), formalized in
`lean/Framework/Substrate/G2AsOctonionAutomorphism.lean`. The cell's
spatial-Voronoi geometry already encodes the gauge group's dimension.

### 4.3.2 The Fuller jitterbug

The cuboctahedron is not static. It is one configuration in a one-parameter family
discovered by Buckminster Fuller, the **jitterbug transformation**:

$$v(t) = \{(\pm 1, \pm t, 0) \text{ and cyclic permutations}\} \label{eq:jitterbug-vertices}$$

As $t$ varies, the twelve points trace out a continuous motion through several
named polyhedra, with geometry exact in $\mathbb{Q}(\sqrt{5})$:

| $t$ | shape | vertices | nearest-neighbour count | framework role |
|---|---|---|---|---|
| $0$ | octahedron | 6 (collapsed pairwise) | — | full compression |
| $1/\varphi$ | small icosahedron | 12 | 5 | golden Galois conjugate |
| **$1$** | **cuboctahedron (FCC)** | **12** | **4** | **flat spacetime** |
| $\varphi$ | icosahedron | 12 | 5 | golden / quasicrystal |

The jitterbug runs one continuous $\mathrm{SO}(3)$ motion: cuboctahedron $\leftrightarrow$
icosahedron $\leftrightarrow$ octahedron $\to$ 2D $\to$ 1D $\to$ point, with
coordination number $12 \to 6 \to 2 \to 0$ — the **BKL decrystallization** (the
Belinskii-Khalatnikov-Lifshitz chaotic approach to a cosmological singularity, here
realized as the jitterbug collapse). *[identification]*

**The $Z_A = 12$ endpoint decomposition and the twist invariants.** The two 12-vertex
endpoints of the deformation — the cuboctahedron (FCC, $t = 1$) and the icosahedron (golden,
$t = \varphi$) — each split their twelve neighbours into nearest and non-nearest in a
framework-integer way (exact in $\mathbb{Q}(\sqrt5)$;
Sage `04_substrate/sage/08_cuboctahedron_jitterbug.sage`;
Lean `Framework/Substrate/JitterbugTwist.lean`):

$$\text{cuboctahedron: } (\text{NN}, \text{non-NN}) = (\sigma_1, b) = (4, 7), \qquad
  \text{icosahedron: } (\text{NN}, \text{non-NN}) = (S, Z_B) = (5, 6),$$

both summing to $11 = Z_A - 1$. The two decompositions equal the same integer because
$\sigma_1 + b = S + Z_B = 11$; geometrically, the jitterbug twist makes each vertex **gain
exactly one nearest neighbour** ($\sigma_1 \to S$, $+1$) and **lose exactly one non-nearest**
($b \to Z_B$, $-1$) — the per-vertex signature of the framework's $S = \sigma_1 + 1$,
$Z_B = b - 1$ (theorem `plus_minus_exchange`). The twist itself has the convention-free
invariants $\cos^2 = 6/7$ (measured from the cuboctahedron) and $\cos^2 = 5/8$ (from the
octahedron) — dimensionless cosine-squareds built from $\sqrt3$ (the $[111]$ axis) and
$\sqrt5$ (the golden $r_+/a$). These join the magic angle $\cos^2 = 1/3$ (§4.1.3) and the
color projection $\cos^2 = 2/3$ as the cell's exact, convention-free angle data.
*[theorem]* for the integer decompositions and the
angle complementarities; *[identification]* for the shape-phase readings. We note honestly
that the earlier "$\alpha^{-1} =$ the golden angle $137.5°$" and "frustration $=$ the Regge
deficit $7.356° \approx b$" readings were **retracted as degree-convention numerology** — a
degree value is convention-dependent and neither matches exactly. **However**, the golden-angle connection was subsequently
**rehabilitated on geometric grounds** (lemma 71, all five checks PASS in exact $\mathbb{Q}(\sqrt5)$):
the Elser–Sloane $E_8 \to 3D$ projection is $\varphi$-self-similar (two concentric
cuboctahedra in exact linear ratio $\varphi$), and the inter-shell angular step is exactly
$360°/\varphi^2 = 137.508° = \alpha^{-1} + 0.47°$. The connection is now structural (a
consequence of the $\varphi$-self-similar projection, not a degree-convention coincidence),
though the $0.47°$ offset ($= \alpha^{-1}$'s resolvent + $\delta$ corrections) remains
**identification-grade** — the real $\alpha^{-1}$ is still the dimensionless walk count
$N_{B_6} - b = 137$ + corrections (Chapter 6 §6.1). The Regge deficit reading remains
retracted.

**The spectral jitterbug — triangular→pentagonal in the golden-$\varphi$ cascade
(2026-06-14).** The jitterbug's cuboctahedron→icosahedron transition has a spectral avatar.
The golden-$\varphi$ primes (where $\varphi$ is an exact $T_2$ eigenvalue of $B_2(p)$) have
Brandt-module dimensions $\{3, 6, 10, 15, \ldots\}$ — **triangular numbers** $T_k$ through
$p = 167$ ($T_5 = 15$), then **generalized pentagonal numbers** $\text{GP}(k) = k(3k-1)/2$
afterward ($22 = \text{GP}(4)$, $57 = \text{GP}(-6)$). Triangular = crystallographic stacking
(the tiling regime, the cuboctahedron); pentagonal = the Euler partition exponents, the
quasicrystal closure (the icosahedron). The jitterbug's geometric phase transition is the
spectral cascade's figurate-number transition, at the same prime. *[computation]* (receipt
`160`); *[identification]* for the jitterbug reading. Chapter 5 §5.4.4b develops the
cascade and its tunneling structure.

### 4.3.3 The cuboctahedron as Higgs saddle

The framework's load-bearing reading of the jitterbug
*[identification]*: the cuboctahedron
(at $t = 1$, flat spacetime) is the **Higgs saddle point**. From this configuration,
the jitterbug can:

- **expand** ($t \to \varphi$) into the icosahedron — the shear / golden / EM channel,
  the direction that produces $\alpha$ (Chapter 6); or
- **contract** ($t \to 0$) into the octahedron, then onward ($2$D $\to 1$D $\to$ point —
  the BKL collapse of §\ref{sec:cuboctahedron-jitterbug}) — the compression / gravity channel.

**A geometry distinction the thesis must keep straight.**
The jitterbug family $v(t) = \{(\pm 1, \pm t, 0)\text{ and cyclic}\}$ always has **twelve
vertices** (six at $t = 0$), so its shapes are exactly the cuboctahedron, icosahedron, and
octahedron — **a regular tetrahedron is never a $v(t)$ stage** (Sage-verified,
`experiments/sage/ch04_substrate/jitterbug_shapes_vs_tetrahedron.sage`; the family is
12-vertex, a tetrahedron is 4-vertex). The contraction therefore collapses *octahedron $\to$
$2$D $\to$ point*, **not** "$\to$ tetrahedron." The **tetrahedral matter unit** of
§\ref{sec:matter-unit} (the $E_8$ $A_2$-plaquette: three roots at pairwise inner product $+1$,
plus the origin, four vertices, edge$^2 = 2$) is a *separate object* — the matter brick that
gets **trapped inside** the compressed spacetime cell (a quark is one, a pion two, a proton
three; Chapter 12 §\ref{sec:wave-particle-elastic}), **not** a stage of the spacetime
jitterbug. So "the cell jitterbugs" (the 12-vertex $v(t)$ spacetime shape, this chapter) and
"a quark is one tetrahedron" (the 4-vertex matter plaquette) are two distinct geometries:
compression *traps* the matter tetrahedron, it does not *become* it. *[computation]* for the
vertex-count facts. The "jitterbug-twisted" label for a quark in §\ref{sec:energy-mass-photon-defects}
refers to the *spacetime cell's* compression state (its colour-braid deficit), not to the
matter tetrahedron itself — the two readings describe the cell and its trapped matter brick
respectively, and are not in conflict once kept distinct.

**The cuboctahedron spans both shells — the 6+6 split.** The Elser-Sloane golden fold
(§4.5.2c) projects all 240 $E_8$ roots into two shells: Shell 1 ($|\pi|^2 = \sigma_1 = 4$,
rational/Euclidean) and Shell 2 ($|\pi|^2 = \sigma_1\varphi^2$, golden/Lorentzian). The 12
cuboctahedron vertices $v(t=1) = \{(\pm 1, \pm 1, 0) \text{ cyclic}\}$ — which ARE the 12 $E_8$
roots with support in coordinates $\{0, 1, 2\}$ — project through the rotation matrix as **6 to
Shell 1 and 6 to Shell 2** (Sage `28_jitterbug_through_golden_fold.sage`). The split is
determined by the sign pattern: same-sign pairs $(+1,+1,0,\ldots)$ go golden (Shell 2);
opposite-sign pairs $(+1,-1,0,\ldots)$ stay rational (Shell 1). The relative phase between the
two nonzero coordinates IS the Wick rotation selector.

**The cuboctahedron is the ONLY jitterbug state that touches both shells simultaneously.**
The icosahedron ($t = \varphi$) projects entirely BEYOND Shell 2 — to norms $7 + 8\varphi$ and
$11 + 16\varphi$, both larger than $\sigma_1\varphi^2$. The octahedron ($t = 0$) projects
BELOW Shell 1 — to norm $2 + \varphi < \sigma_1 = 4$. Only the cuboctahedron straddles both:

| jitterbug state | $t$ | projected norm | location | mode |
|---|---|---|---|---|
| octahedron | $0$ | $2 + \varphi$ | below Shell 1 | **gravity** (inward) |
| **cuboctahedron** | **$1$** | **$\sigma_1$ and $\sigma_1\varphi^2$ (6+6)** | **ON both shells** | **Higgs saddle** |
| icosahedron | $\varphi$ | $7 + 8\varphi$ and $11 + 16\varphi$ | beyond Shell 2 | **EM** (outward) |

This is the geometric content of "the Higgs saddle bridges the Euclidean and Lorentzian sectors."
The Higgs VEV at $t = 1$ is the configuration where 6 roots sit in the crystallographic sector
and 6 in the quasicrystalline sector — half Euclidean, half Lorentzian. Breaking the symmetry
(rolling off the saddle) sends all 12 into one sector: compression (octahedron, all below Shell 1)
or shear (icosahedron, all beyond Shell 2). The two jitterbug channels — gravitational
compression and electromagnetic oscillation — are the two directions away from the inter-shell
boundary, viewed in the golden fold's Wick-rotation language. *[computation]* for the projected
norms; *[identification]* for the Higgs-saddle reading.

In loop quantum gravity polyhedron shape space (Bianchi-Donà-Speziale), the
cuboctahedron is the **measure-zero non-generic configuration** — the most symmetric,
least generic polyhedron shape. **Flat spacetime sits at the Higgs bifurcation point
geometrically**, and three independent routes (the jitterbug bifurcation, the LQG
shape-space non-genericity, and the 6+6 inter-shell bridging) agree on this. This is the
framework's geometric reading of why flat spacetime is special: it is the saddle from which
the substrate can roll toward either shear (EM) or compression (gravity).

### 4.3.4 Collective closure — light is what closes, mass is what doesn't {#sec:collective-closure}

The jitterbug of §4.3.2 is a *single* cell flexing. The physical content appears when many
cells jitterbug *together*: a collective excitation propagates across the lattice only if
its phase **closes** — returns to itself after some number of cells. This gives the
framework's sharpest physical reading of what mass *is*
(Sage `04_substrate/sage/10_collective_closure.sage`;
Lean `Framework/Substrate/CollectiveClosure.lean`).

A collective mode must close two cycles at once: the **color cycle** (period $n_c = 3$,
the three Fano/Miller planes) and the **phase cycle** (period $Z_A^2 - 1 = 143$, the
cavity count minus the Eisenstein mode). The photon's mode spans

$$N_\gamma = \operatorname{lcm}(n_c,\, Z_A^2 - 1) = \operatorname{lcm}(3, 143) = 3 \cdot 143 = 429 = n_c (Z_A^2 - 1) \label{eq:photon-closure}$$

cells — and because $\gcd(3, 143) = 1$ (the cavity-minus-one $143 = 11 \cdot 13$ shares no
factor with the color period), **both cycles close exactly at 429**. The phase returns,
the excitation propagates freely: **massless light.** *[computation]* for the closure;
*[identification]* for "the photon IS the closed collective jitterbug."

The electron's collective mode spans

$$N_e = \sigma_1 \cdot n_e = 4 \cdot 107 = 428 = N_\gamma - 1 \label{eq:electron-one-short}$$

cells — *one cell short* of closure ($n_e = 107$ is the electron $\varphi$-depth, Chapter 7
§7.3.2). The phase fails to return by a deficit of $2\pi/143$, and **that un-returned
phase is the rest energy**: $E = mc^2$ is the action locked into the standing wave the
lattice could not propagate. **Light is what closes; mass is what doesn't.** The electron
is massive precisely because 428 misses the closure count 429 by one. *[identification]*
This is the quantitative form of the trapped-energy picture (Chapter 11 §11.1, the flip
Hamiltonian; Chapter 7 §7.1, the mass spectrum): the same jitterbug, closed gives a gauge
boson, un-closed gives a fermion mass.

The cumulative FCC coordination-shell counts trace the exceptional chain on the way up to
this electron count: $Z_A = 12 \to h(E_7) = 18 \to 42 = n_c \dim G_2 \to 54 = Q_b'(1) \to
\dim E_6 = 78 \to \cdots \to \dim E_8 = 248 \to \cdots \to 428 = \sigma_1 n_e$ — the
electron's cell count sits on the same shell ladder as the exceptional Lie dimensions.
*[identification]*

### 4.3.5 The FCC coordination — the whole framework from a 3-4-5 triangle {#sec:fcc-from-345}

The 3D spatial slice is the FCC lattice — the densest sphere packing in three dimensions
(Hales 2005 [@hales2005], a theorem: packing fraction $\pi/(3\sqrt2) = 74.05\%$). Its
nearest-neighbour structure is the framework's coordination vocabulary, every entry a
named constant:

| FCC quantity | value | framework |
|---|---|---|
| nearest neighbours per site | 12 | $Z_A$ (kissing number) |
| mutual nearest-neighbours per neighbour | 4 | $\sigma_1$ (Brandt trace) |
| square plaquettes (4-cycles) | 6 | $Z_B$ (interface coordination) |
| coplanar neighbours | 5 | $S$ |
| frustrated (non-coplanar) neighbours | 7 | $b = Z_A - S$ |
| mutually perpendicular close-packed planes | 3 | $n_c = d$ |

**The whole scaffold descends from two numbers.** Take the Pythagorean legs $n_c = 3$ and
$\sigma_1 = 4$ — the cell's own BPT orbit triple $(3,4,5)$ of §4.1.5 — and *every* framework
constant follows by elementary Euclidean geometry of that right triangle
*[theorem]* for the arithmetic (certified in
`lean/Framework/Substrate/FCCFromPythagoras.lean`):

$$
\begin{aligned}
S &= \sqrt{n_c^2 + \sigma_1^2} = 5 \;\text{(hypotenuse)}, &
Z_B &= \tfrac12 n_c\sigma_1 = 6 \;\text{(area)}, \\
Z_A &= n_c + \sigma_1 + S = 12 \;\text{(perimeter)}, &
b &= Z_A - S = 7 \;\text{(perimeter} - \text{hypotenuse)}, \\
\operatorname{rank}E_8 &= 2\sigma_1 = 8, & h^\vee(F_4) &= n_c^2 = 9, \\
\beta_0 &= 2S + 1 = 11, & N_+ &= Z_A + 1 = 13, \\
h(E_8) &= 2Z_A + Z_B = 30, & |\Phi(E_8)| &= Z_A(Z_A + 2\sigma_1) = 240,
\end{aligned}
\label{eq:framework-from-345}
$$

and the headline $\alpha^{-1} = Z_A^2 - b = 144 - 7 = 137$. **The Standard Model's integer scaffold is
the Euclidean data of a right triangle with legs 3 and 4** — *[identification]* for the
physical reading, theorem-grade for each integer identity.

**The $(3,4,5)$ triple from one Kerr disk's mode count (note for further development).**
The $(3,4,5)$ triple has a candidate microscopic origin in the mode structure of a single
extremal Kerr cell on the FCC lattice. Each Kerr disk (a spinning 2D horizon) carries:

- **2 in-plane modes** from 2D disk topology: radial (breathing, $r$-oscillation) and angular
  (rotation, $\theta$-oscillation). A 2D disk has exactly 2 tangent directions — forced by
  topology.
- **3 out-of-plane modes** from FCC ABC stacking: each disk couples to exactly 3 neighbours
  in the next layer, because FCC layers stack in the ABC pattern with 3-fold coordination
  per inter-layer bond.

Total: $2 + 3 = 5 = S$ (the coplanar count, the hypotenuse). The $\sigma_1^{(b)} = 2$ in-plane
modes are the orbit-b trace — the same 2 that is the isogeny degree $q = 2$, the flip. The
$n_c = 3$ out-of-plane modes are the color count — the same 3 that is the Kerr spin count at
$d = 8$. The doubled in-plane count $2 \times 2 = 4 = \sigma_1$ (the double cover from
spin-$\tfrac12$, the $\sqrt{q}$ metaplectic cover of Chapter 11) gives the Brandt trace.

The mode-count Pythagorean theorem: $n_c^2 + \sigma_1^2 = S^2$ reads as **out-of-plane² +
doubled-in-plane² = total²** — the squared mode counts of one Kerr disk on the FCC lattice
satisfy the Pythagorean relation. The $(3,4,5)$ triple that builds the entire framework IS the
mode-count geometry of one spinning disk, with the doubling from spin-$\tfrac12$ converting
$(2, 3)$ disk modes into $(4, 3, 5)$ framework constants.

This maps onto the Dirac block structure (Chapter 7 §7.7.1k0d): Block 1 ($\{0, 1\}$,
$\det = -q = -2$, contracting) carries the 2 in-plane modes, and Block 2 ($\{2, 11\}$,
$\det = -n_c = -3$, expanding) carries the 3 out-of-plane modes. The Dirac spinor's two-block
structure IS the in-plane/out-of-plane decomposition of one Kerr disk. *[identification]*
— the microscopic reading requires the in-plane/out-of-plane mode counting to be derived from
the Kerr metric (Open Problem), not just counted by hand; the Dirac block connection through
the explicit $B_2(167)$ matrix is *[computation]*.

**The universal $\tfrac12$.** The triangle's area-to-perimeter ratio is $Z_B/Z_A = 6/12 =
\tfrac12$, and $(3,4,5)$ is the *unique* primitive Pythagorean triple with $ab = a+b+c$
(area-doubled $=$ perimeter; certified `area_doubled_eq_perimeter`). That $\tfrac12$
propagates to a dozen framework quantities — spin-$\tfrac12$, $\hbar/2$, the extremal-Kerr
horizon frequency $\Omega_H M = \tfrac12$, the incompressible-3D Poisson ratio
$\nu = 1/(d-1) = \tfrac12$, $\zeta(-1) = -1/Z_A$, and the Ramanujan circle
$|u| = 1/\sqrt{q} \Leftrightarrow \operatorname{Re}(s) = \tfrac12$ (Chapter 5 §5.5.5).

### 4.3.6 Why three dimensions — five constraints {#sec:why-d-equals-3}

The cell's dimension $d = 8$ is forced by golden extremality (§4.1.2). The *spatial slice*
dimension $d = 3$ is forced separately, by five independent constraints whose unique common
solution is 3 — two framework-internal self-consistency checks and three external theorems
*[theorem]* for the external ones, *[identification]* for the self-consistency reading:

1. **Ljunggren-Cohn (internal).** The orbit-a arithmetic needs $N_{B_6} = Z_A^2$ to be both
   a perfect square and a Fibonacci number (the $T^2+T-1$ golden recursion generates
   Fibonacci/Lucas). Ljunggren 1963 [@ljunggren1963] / Cohn 1964 [@cohn1964]: the only
   square Fibonacci numbers are $F_0=0$, $F_1=1$, $F_{12}=144$. Among the kissing numbers
   $K(d) = \{2,6,12,24,40,72,126,240\}$ for $d=1\ldots8$, only $K(3) = 12$ gives
   $K^2 = 144 = F_{12}$ (certified `ZA_squared_is_fib12`, `kissing_square_unique_at_d3`).
   The framework's golden arithmetic is self-consistent *only* at $d = 3$.
2. **The $(3,4,5)$ closure (internal).** $(3,4,5)$ is the unique primitive triple with
   perimeter $Z_A = 12$ and area $Z_B = 6$ (the $\tfrac12$ ratio of §4.3.5); it exists only
   in the $d = 3$ FCC coordination.
3. **Hales 2005 (external) [@hales2005].** FCC is the densest packing specifically in
   $d = 3$; the orbit-a polynomial $T^2+T-1$ is the $d=3$ FCC datum at level 167.
4. **Crystallographic restriction (external).** Five-fold symmetry is forbidden in periodic
   3D lattices; the frustration $b = Z_A - S = 7$ — and hence $\alpha^{-1} = 144 - 7$ —
   arises only from the $d=3$ icosahedral-vs-translational conflict.
5. **Ricci flow / Perelman (external, now grounded).** $d = 3$ is the unique dimension where
   smooth Ricci flow resolves all topological singularities (Poincaré). The bridge to the
   discrete graph is **not** positive Ollivier-Ricci curvature (the curvature on $B_2(167)$
   is mixed: $\kappa \in \{-2/3, -1/3, 0, +1/3\}$, with 9 negative, 6 zero, 4 positive
   edges) but the **Münch W-entropy monotonicity**: the discrete Perelman functional
   $W(t) = t\,I(t) + N(t)$ (Fisher information times scale plus Nash entropy) is monotone
   non-increasing along the heat flow on $B_2(167)$, verified from all 15 starting vertices
   (§4.6.6). The W-monotonicity is a consequence of the Ramanujan spectral gap
   $\lambda_1 = 0.120 > 0$ (Deligne's theorem $\Rightarrow$ Ramanujan $\Rightarrow$ Li-Yau
   gradient estimate $\Rightarrow$ W-monotonicity), which is the correct discrete analogue
   of Perelman's $d = 3$ geometrization. Moreover, the normalised Ricci flow on $B_2(167)$
   converges via surgery to a **12-vertex core** $= Z_A$ (the FCC cuboctahedron) plus 3
   isolated vertices $= n_c$ (§4.6.6) — the flow *produces* the $d = 3$ spatial slice from
   the arithmetic.

Five independent routes (number theory, Euclidean geometry, optimisation, crystallography,
Ricci flow), one common solution $d = 3$. The substrate is thus doubly pinned — $d = 8$
for the cell (golden extremality), $d = 3$ for its spatial shadow (these five constraints).

### 4.3.7 The {2,3,5} ramification signature — number theory of the compression {#sec:235-signature}

A complement to the geometric "why $d = 3$" of §4.3.6: the three primes $\{2, 3, 5\}$ that
recur at the substrate's first three dimensions are the **arithmetic skeleton of the golden
field** $\mathbb{Q}(\varphi) = \mathbb{Q}(\sqrt5)$ — but reading them correctly requires the
chapter's corrected mechanism.

**Mechanism first (alignment).** The substrate does *not* assemble bottom-up — primes do not
"build" dimensions as a gas cools. The dimensions are *removed* top-down: gravity is the
dimension-reducing compression (§4.6.1), descending the laminated ladder (§4.4.4) and the
jitterbug coordination cascade $Z_A \to Z_B \to 0$ (§4.3.2). The $\{2, 3, 5\}$ are therefore
the **ramification signature of that compression in $\mathbb{Q}(\sqrt5)$**, read off the 3D
floor — not its cause. (The earlier bottom-up "Stage 0 $\to$ Stage 3" assembly narrative is
**superseded as a mechanism**; its arithmetic is preserved, its causal arrow reversed.)

**The signature** *[theorem]* (quadratic reciprocity; certified in
`lean/Framework/Substrate/CrystallizationPrimes.lean`): a prime $p \ne 5$ is **inert** in
$\mathbb{Q}(\sqrt5)$ iff $p \equiv \pm 2 \pmod 5$ and **split** iff $p \equiv \pm 1 \pmod 5$;
$5$ alone **ramifies** — it is the field discriminant, equivalently the discriminant of the
orbit-a polynomial $T^2 + T - 1$ ($\Delta = 1 - 4(-1) = 5 = S$). Hence
$$\{2, 3, 5\} = \{\text{first inert, second inert, ramified}\} \text{ in } \mathbb{Q}(\sqrt5),
\label{eq:235-signature}$$
with $2 \equiv 2$ and $3 \equiv -2 \pmod 5$ (both inert) and $5 \equiv 0$ (ramified). The two
inert primes are the ones the golden ratio cannot decompose; the ramified prime is the one it
*damages* — and that damage is exactly the five-fold frustration of §4.3.6 constraint 4:
icosahedral order cannot tile a periodic 3D lattice ($2\cos72° = 1/\varphi$, the
crystallographic restriction, Chapter 11 §11.6.2), so the FCC packing is forced
quasicrystalline. The discriminant of the vacuum polynomial *is* the coplanar count $S = 5$,
and the Pythagorean closure $n_c^2 + \sigma_1^2 = S^2$ ($9 + 16 = 25$, §4.3.5) makes the triad
self-consistent — the two leg-primes square-sum to the ramified discriminant.

The frustration is quantitative: the pentagon-hexagon angular mismatch is $72° - 60° = 12° =
Z_A$, so a full $360°$ helical turn of the accumulated frustration takes $360°/12° = 30 =
h(E_8)$ hexagonal layers — the $E_8$ Coxeter number as the vacuum's helical period (theorems
`pentagon_hexagon_mismatch`, `layers_per_helical_period`). And the signature extends to the
matter sector: the **first four inert primes** $\{2, 3, 7, 13\} = \{\sigma_1^{(b)}, n_c, b,
N_+\}$ are all $\equiv \pm 2 \pmod 5$ (theorem `first_four_inert`) — the framework's matter
constants are exactly the golden-undecomposable primes. **The recurring small primes are not a coincidence of
vocabulary; they are the inert/ramified arithmetic of the one golden field the substrate's
compression runs in** — the two primes the golden ratio leaves whole, and the one it breaks.
*[theorem]* for the ramification signature and the frustration arithmetic; *[identification]*
for the dimension-tagging and the compression reading.

**The commensuration ladders (2026-06-09 addendum; ch14 receipt `048`).** The same
prime channels carry a second, independent arithmetic signature against the flip:
each channel's phase-lock ladder against $q = 2$ is the continued fraction of
$\log_2 p$, and the convergent denominators are *forced* (continued fractions admit
no fitting) — and they are the framework integers: $\log_2 3$ locks at
$\{1, 2, 5, 12, 41, 53\} = \{1, q, S, Z_A, \sigma_1^2{+}S^2, \sigma_2(197)\}$;
$\log_2 5$ at $\{3, 28, 59\}$; $\log_2 7$ at $\{5, 26\}$ — the BPT orbital
frequencies $1/26$ and $1/28$ (§4.1.5) are the gravity- and weak-channel lock
denominators, so the cell's orbital clock IS the channel commensuration ladder. The
LEVEL primes sort the same way: $\log_2 167$ has convergents $2, 3, 5, 8, 13$
(Fibonacci — the noble/golden stretch), i.e. the vacuum prime is *maximally
non-commensurate* with the flip octave, while the muon level 263 sits on it
($263 \approx 2^8$, 2.7%). Twelve-tone equal temperament, the 53-comma, and
$\alpha_s^{-2} = 72$ are one phenomenon: the crystallization's phase-locks of the
prime channels onto the flip. *[theorem]* for the convergent sequences;
*[identification]* for the framework-integer reading (multi-digit, forced — the
vocabulary-density guard is the no-fitting property).

---

## 4.4 The dimensional tower {#sec:dimensional-tower}

### 4.4.1 The three rungs

The Kerr cells stack into a three-rung tower at dimensions $8 \to 16 \to 24$. These
are not arbitrary: they are simultaneously

- the only dimensions with **even unimodular lattices** ($E_8$, $E_8 \times E_8$ or
  $D_{16}^+$, and the 24 Niemeier lattices including Leech);
- the only **crystallographic-restriction** dimensions in the relevant sense;
- the **string-critical** dimensions (bosonic string at 24+2, heterotic at 16, etc.).

| dim | lattice | roots (norm 2) | role |
|---|---|---|---|
| **8** | $E_8$ | 240 | rootful — EM transverse shear lives here; $\alpha$ |
| **16** | $E_8 \times E_8$ | 480 | rootful — heterotic two-cell rung; lepton g-2 |
| **24** | Leech $\Lambda_{24}$ | **0 (rootless)** | molten / uncompressed top; the Monster |

The crucial asymmetry: $E_8$ and $E_8 \times E_8$ are **rootful** (they have norm-2
vectors, i.e. roots), while the Leech lattice is the **unique rootless Niemeier
lattice** (minimum norm 4, zero roots). The framework reads this *[identification]*:
**roots = shear/EM are an 8D-rung phenomenon**; stack three $\alpha$-cells into 24D
and the roots dissolve into the rootless Monster vacuum. EM exists because we sit
near the 8D rung; gravity (the rootless compression) dominates at the 24D top.

### 4.4.2 The spin/vertex tower — framework integers from geometry

The framework's foundational integers fall out of the $d = 8k$ Kerr cell's spin and
vertex counts. Formalized in `lean/Framework/Cascade/DimensionalTower.lean`:

For the $d = 8k$ extremal Kerr cell at cascade rung $k$:

$$\text{spins} = 4k - 1, \qquad \text{vertices} = 4k \label{eq:spin-vertex-formula}$$

Evaluating at $k = 1, 2, 3$:

$$\text{spins} = \{3, 7, 11\} = \{n_c, b, \beta_0\}, \qquad
  \text{vertices} = \{4, 8, 12\} = \{\sigma_1, \operatorname{rank} E_8, Z_A\}
\label{eq:framework-integer-triples}$$

(the `spin_tower` and `vertex_tower` theorems). **The framework integers are
literally the dimensional tower's geometry:**

- $n_c = 3$ (the 3 colors) is the **8D Kerr spin count** ($4 \cdot 1 - 1$).
- $b = 7$ (the Fano frustration) is the **16D Kerr spin count** ($4 \cdot 2 - 1$).
- $\beta_0 = 11$ (the matter prime, gluon propagator coefficient) is the **24D Kerr
  spin count** ($4 \cdot 3 - 1$).

and on the vertex side:

- $\sigma_1 = 4$ (the Brandt trace) is the **8D Kerr vertex count**.
- $\operatorname{rank} E_8 = 8 = \dim \mathrm{SU}(3)_C$ is the **16D Kerr vertex
  count**.
- $Z_A = 12$ (the FCC kissing number) is the **24D Kerr vertex count**.

This is *[identification]* —
the deepest grounding of the framework's integer scaffold. The colors, the
frustration, the matter prime, the Brandt trace, the $E_8$ rank, and the kissing
number are not six independent inputs; they are the spin and vertex counts of one
geometric tower, read at three rungs. The cross-rung relation $\text{vertices} =
\text{spins} + 1$ (the leftover axis) is the `vertex_eq_spin_plus_one` theorem.

**The isometry enhancement at each rung — and the McKay correspondence.** The equal-spin
Myers-Perry isometry enhancement $U(1)^n \to U(n)$ (§4.1.3, Emparan-Reall 2008
[@emparanreall2008]) applies at every rung. The adjoint dimension $\dim \mathrm{SU}(n) =
n^2 - 1$ evaluated at $n \in \{3, 7, 11\}$ gives
(`experiments/sage/ch04_substrate/08_tower_isometry_mckay.sage`):

| rung | $d$ | $n$ | $\dim \mathrm{SU}(n) = n^2 - 1$ | framework | McKay |
|---|---|---|---|---|---|
| 1 | 8 | $n_c = 3$ | **8** | $\operatorname{rank}(E_8)$ = gluon count | $E_8$ rank |
| 2 | 16 | $b = 7$ | **48** | $|\Phi(F_4)| = |2O|$ = class-number chord | $E_7$ (octahedral) |
| 3 | 24 | $\beta_0 = 11$ | **120** | $|2I| = \Sigma m_i = 5!$ | $E_8$ (icosahedral) |

ALL THREE are named framework constants, and the 16D and 24D values ARE the binary
polyhedral group orders of the **McKay correspondence** (Chapter 3 §3.6): $|2O| = 48
\to E_7$ (h = 18) and $|2I| = 120 \to E_8$ (h = 30). The dimensional tower's
isometry enhancement **produces** the McKay correspondence. The tower IS the
exceptional chain $E_8 \to E_7 \to E_8$, read through GR.
*[theorem]* for dim SU(n) = n² − 1; *[identification]* for the McKay reading.

**The photon at each rung.** Each rung's $U(n)$ decomposes as $U(1) \times \mathrm{SU}(n)$.
The $U(1)$ factor is the overall-phase rotation — the mode that sees all $n$ spin planes
equally. At $d = 8$: $U(1)$ = the Eisenstein photon ($\lambda = 3$, the uniform
eigenvector, the mode that couples to all three colors equally). The photon IS the $U(1)$
of the isometry; $\mathrm{SU}(3)$ is the gauge group; and the cuspidal $14 = \dim(G_2) =
15 - 1$ is the non-singlet part of the SU(4) adjoint under U(3) (§5.2.4). At the 24D
rung, the photon is the $U(1)$ of $U(11)$ — the mode coherent across all $\beta_0 = 11$
spin planes; the rootless Leech vacuum IS the 24D cell with all spins locked in this
$U(1)$ coherent phase. *[identification]*

**The SU(n+1) adjoint at each rung.** The full horizon isometry $\mathrm{SU}(n+1)$
(the CP base) has adjoint dimension $(n+1)^2 - 1$:

| rung | $\dim(\mathrm{adj}\,\mathrm{SU}(n+1))$ | framework |
|---|---|---|
| 8D | $4^2 - 1 = 15$ | $H(167)$ = supersingular curve count |
| 16D | $8^2 - 1 = 63$ | $n_c^2 \cdot b = 9 \cdot 7$ |
| 24D | $12^2 - 1 = 143$ | $\beta_0 \cdot N_+ = 11 \cdot 13$ = photon closure base ($429/n_c$) |

At every rung, the full horizon's vibrational-mode count is a product of framework
constants. The 8D value 15 branches as $1 + 14$ under U(3); at 24D, $143 = 429/3$ is the
photon's cell count divided by the color count — the per-color closure base.
*[computation]*

### 4.4.3 The 24D matter face vs the rootless vacuum

A subtlety at the 24D top. There are 24 Niemeier lattices; the framework distinguishes
two of them:

- $3 \times E_8 = E_8^3$ (a rootful Niemeier with $720$ roots) is the **24D matter
  face** — three generations $\times$ 240 roots $= 720$. The three-generation
  structure appears here.
- The **Leech lattice** is the unique rootless Niemeier — the **molten gravity
  vacuum** that the descent compresses downward from.

The Leech lattice's kissing number factors as $196560 = 240 \cdot 7 \cdot 9 \cdot 13
= |\Phi(E_8)| \cdot b \cdot h^\vee(F_4) \cdot N_+$ (formalized in
`lean/Framework/Cascade/LeechKissing.lean`) — four framework integers in one
product, one for the 8D gauge side (240), one for the frustration (7), one for the
$F_4$ matter side (9), one for the localization cluster (13). The 24D Leech rung
"knows" the framework's integer structure from all the lower rungs.

### 4.4.4 The laminated compression ladder {#sec:laminated-ladder}

The tower of §4.4.1 builds the rootful rungs *upward* ($8 \to 16 \to 24$). The dynamical
descent of §4.6 runs the *other* way — gravity compresses the bulk down — and that descent
has an explicit geometric realization as the **laminated-lattice ladder** $\Lambda_n$
[@conwaysloane1999, Ch. 6]. Each $\Lambda_n$ is the
densest lattice built by stacking layers of $\Lambda_{n-1}$; as dimensions are removed the
**kissing number falls**, and every rung's kissing number is a framework integer
(`lean/Framework/Cascade/LaminatedLadder.lean`):

| dim | laminated lattice | kissing | framework reading |
|---|---|---|---|
| 24 | Leech $\Lambda_{24}$ | $196560 = 240 \cdot 7 \cdot 9 \cdot 13$ | rootless Monster vacuum (top of descent) |
| 16 | Barnes-Wall $\Lambda_{16}$ | $4320 = 240 \cdot 18 = \|\Phi(E_8)\| \cdot h(E_7)$ | heterotic $E_8 \times E_8$ rung |
| 8 | $E_8 = \Lambda_8$ | $240 = \|\Phi(E_8)\|$ | the $\alpha$/EM crystal — roots present |
| 4 | $D_4 = \Lambda_4$ | $24 = 2 Z_A$ | the 24-cell rung |
| 3 | FCC $\Lambda_3$ | $12 = Z_A$ | the cuboctahedron — flat 3D space |
| 2 | hex $\Lambda_2$ | $6 = Z_B$ | the 2D horizon |
| 1 | $\mathbb{Z} = \Lambda_1$ | $2 = q$ | the 2-isogeny line |

This is the literal content of "gravity reduces dimensionality" *[identification]*: the
kissing number — the count of directions a cell can lock to its neighbours — falls
monotonically as the descent removes dimensions (theorem `ladder_strictly_decreasing`),
from $196560$ at the rootless Leech top to $2$ at the 1D line. The three *rootful* rungs
$\{240, 4320, 196560\}$ at $\{8, 16, 24\}$ are exactly the stacking-tower rungs of §4.4.1,
each $240$ times a framework integer ($1, 18, 819$; theorem
`rootful_rungs_are_240_multiples`), pinning the whole descent to $|\Phi(E_8)| = 240$. The
four *lower* rungs $\{24, 12, 6, 2\}$ are the FCC jitterbug coordination cascade — $D_4 \to$
cuboctahedron ($Z_A = 12$) $\to$ hexagonal horizon ($Z_B = 6$) $\to$ line ($q = 2$) — the
same $Z_A \to Z_B$ fold of the Fuller jitterbug (§4.3.2) continued all the way to collapse.

Two readings are worth recording. First, the Barnes-Wall rung adds a framework identity:
$4320 = 240 \cdot 18 = |\Phi(E_8)| \cdot h(E_7)$ (theorem `barnes_wall_kissing` +
`hE7_is_ZA_plus_ZB`), where $h(E_7) = 18 = Z_A + Z_B$ is the same $18$ that seeds the
$\varphi$-depth ladder (the electron depth $n_e = 107$ is reached from $Z_A + Z_B = 18$ by
$\times n_c$ then $\times 2 - 1$; Chapter 7 §7.3.2) — the 16D heterotic
rung "remembers" the FCC kissing-plus-interface seed. Second, the Leech-over-$E_8$ multiplier is
$819 = 7 \cdot 9 \cdot 13 = b \cdot h^\vee(F_4) \cdot N_+$ (theorem
`leech_over_e8_multiplier`) — the gauge frustration, the $F_4$ matter side, and the
localization cluster — so the same four-integer structure that factors the Leech kissing
number (§4.4.3) is what separates the 24D top from the 8D crystal.

**A third reading — the Hopf-fibration factorization (Castro Perelman 2024).** The same two
kissing numbers admit an independent decomposition from the discrete Hopf fibration
$S^{15} \to S^8$ with octonionic $S^7$ fibers [@castroperelman2024]. There the Barnes-Wall
$4320 = 18 \times 240$ is the $S^8$ cross-polytope (orthoplex) base — $2 \times 9 = 18$ vertices —
times the $240$-root $E_8$ fiber, giving the framework's $h(E_7) = 18$ a geometric origin as the
Hopf base. The Leech $196560 = 3 \times 240 \times (1 + 16 + 16^2) = 3 \times 240 \times 273$, with
the transverse factor $1 + 16 + 16^2$ (Castro's $16$ = translations of the 8-frame along the $16 =
24 - 8$ transverse dimensions, $16^2 = \mathrm{GL}(16, \mathbb{Z})$ rotations) and an overall factor
$3$ that Castro leaves unexplained ("possibly the triality of $\mathrm{SO}(8)$"). The framework
reads that $3$ as the **three-generation $E_8^3$ matter face** of §4.4.3, and the two Leech
factorizations reconcile exactly: $273 = 3 \cdot 7 \cdot 13$, so Castro's $3 \times 273 = 819 =
7 \cdot 9 \cdot 13$ is the framework's $b \cdot h^\vee(F_4) \cdot N_+$, the framework's
$h^\vee(F_4) = 9 = 3 \cdot 3$ carrying Castro's triality-$3$ as one of its two factors (verified,
with $|\Phi(E_8)| = 240$, $h(E_7) = 18$, $h^\vee(F_4) = 9$ computed from the root systems; Sage
`57_castro_barneswall_leech_factorizations.sage`). *[theorem]* for the factorizations, the
Coxeter/kissing integers, and Castro's embeddings $E_8 \oplus E_8 \hookrightarrow
\tfrac{1}{\sqrt2}\Lambda_{16}$ and $E_8^3 \hookrightarrow \tfrac{1}{\sqrt2}\Lambda_{24}$
(Dixon–Wilson; [@conwaysloane1999]); *[identification]* for "the triality factor $3$ is the three
generations."

**A fourth reading — the division-algebra unit groups and the divisor-sum shell engine
(Schmidt–Irwin–Urakhchina 2026).** The ladder's three lowest even rungs are the **unit-group
orders of the maximal orders in the three division algebras**: $6 = |\mathbb{Z}[\omega]^\times|$
(Eisenstein, $d = 2$, the hexagon $= Z_B$), $24 = |\mathcal{H}^\times|$ (Hurwitz, $d = 4$, the
24-cell $= 2Z_A$), and $240 = |\mathcal{O}^\times|$ (Cayley/octonion, $d = 8$, the Gosset $4_{21}$)
[@schmidt2026]. At each rung the number of vectors of norm $2n$ is a **divisor sum with that unit
group as leading coefficient** — the theta series, grabbed by direct enumeration and matched
form-for-form (Sage `59_theta_series_trilogy.sage`):
$$r_{A_2}(2n) = 6 \sum_{d \mid n} \chi_3(d), \qquad
  r_{D_4}(2n) = 24\,\sigma_1(n_{\mathrm{odd}}), \qquad
  r_{E_8}(2n) = 240\,\sigma_3(n),$$
with $\chi_3$ the nontrivial character mod 3, $n_{\mathrm{odd}}$ the odd part of $n$, and divisor
exponents $0, 1, 3$; the $E_8$ case is the classical $\Theta_{E_8} = E_4$, cross-checked to
$240\,\sigma_3(n)$ against the weight-4 Eisenstein series (Sage
`58_trilogy_unit_groups_divisor_sum_ladder.sage`). Those exponents are $\dim \mathbb{P}^0,
\mathbb{P}^1, \mathbb{P}^3$ — the counts of local right ideals in the Eisenstein, Hurwitz, and
Cayley orders — so the ladder's arithmetic engine is Eichler local-mass counting, whose quaternion
($d = 4$) case $1 + q = |\mathbb{P}^1(\mathbb{F}_q)|$ reappears as the $(q + 1)$-regularity of the
Brandt matrix $B_2(167)$ (Chapter 5 §5.1.5). The geometric ladder and the arithmetic operator thus
share one engine — the local ideal-counting of the division-algebra orders. *[theorem]* for the
unit-group orders, the three theta divisor-sum identities (classical; here re-derived by
enumeration over the tested shells, $n \le 12$ for $A_2, D_4$ and all $n$ for $E_8$ via $E_4$), and
$\Theta_{E_8} = E_4$; *[identification]* for reading the ladder rungs AS the division-algebra unit
groups.

The ladder is the geometric spine of the chapter's central dynamical claim: **the jitterbug
is this descent**, one continuous motion compressing the cell down the rungs, freezing roots
in as it goes (§4.6.1). The upward stacking tower and the downward laminated ladder are one
structure traversed in opposite directions — building rootful rungs up, or compressing
coordination down. *[theorem]* for the kissing numbers and factorisations ([@conwaysloane1999] +
Lean `by decide`); *[identification]* for "the descent is gravity / dimensional reduction."

---

## 4.5 The Elser-Sloane projection {#sec:elser-sloane}

### 4.5.1 The cut-and-project quasicrystal

The 8D $E_8$ lattice projects onto a 4D quasicrystal by the **Elser-Sloane
construction** [@elser1987] (the cut-and-project method, the crystallographic-restriction
theorem, and the Fuller jitterbug it animates are established as background in Chapter 3
§\ref{sec:quasicrystals-jitterbug}). The projection splits $\mathbb{R}^8$ into

$$\mathbb{R}^8 = H_4 \oplus \varphi H_4 \label{eq:elser-sloane-split}$$

a 4D **parallel** block ($H_4$, the 600-cell symmetry) plus a 4D **perpendicular**
block ($\varphi H_4$, scaled by the golden ratio). This is a **cut-and-project**
quasicrystal: the physical 4D space is $H_4$; the perpendicular $\varphi H_4$ is the
"acceptance window" / hidden phason space that fixes the quasicrystal pattern.

Under the projection $\pi_\| = [I \mid \varphi I]$, the 240 $E_8$ roots split into
five shells:

$$240 = 24 + 24 + 144 + 24 + 24 \label{eq:elser-sloane-shells}$$

with the **central shell** of size $144 = Z_A^2$ sitting at the symmetric point
$|\pi_\||^2 = |\pi_\perp|^2$ (formalized in
`lean/Framework/Cascade/ElserSloaneShells.lean`'s `elser_sloane_shell_sum` and
`central_shell_eq_ZA_squared` theorems).

**This projection IS the 8D jitterbug** (§4.3.2's jitterbug is its 3D bottom
rung; `lean/Framework/Cascade/E8H4GoldenFold.lean`). The 3D Fuller jitterbug interpolates
cuboctahedron ⇄ icosahedron; the 4D analogue is the 24-cell ⇄ 600-cell; and the genuine **8D**
analogue is $E_8 \to H_4 \oplus \varphi H_4$ — two 600-cells in golden ratio (Dechant 2013 [@dechant2013]; see also Koca et al. on the quaternionic 600-cell).
The algebraic signature: $E_8$ and $H_4$ share the **Coxeter number 30** ($240/8 = 120/4 = 30$,
`e8_h4_shared_coxeter`), the condition that lets $E_8$ fold onto $H_4$; the $H_4$ exponents
$\{1, 11, 19, 29\}$ are a subset of the $E_8$ exponents $\{1,7,11,13,17,19,23,29\}$
(`h4_exponents_subset_e8`); and the second (φ-conjugate) 600-cell is the image of the first under
the Galois map $m \mapsto 7m \pmod{30}$, which sends $\{1,11,19,29\} \to \{7,17,13,23\}$ exactly
(`galois_swap_by_b_mod_30`). **The multiplier is $b = 7$** — the same Fano frustration as
$\alpha^{-1} = 144 - 7$. **Open problem:** whether this $b = 7$ multiplier is *causal* for the
$\alpha$ subtraction, or a coincidence, is untested. *[theorem]* for the exponent/Coxeter
integers; *[identification]*
for "the projection is the 8D jitterbug."

### 4.5.2 The fifth reading of 144

The central shell $144$ is the **fifth independent reading** of the framework's
most over-determined integer. The five readings, collected across the Lean library:

| reading | identity | Lean module |
|---|---|---|
| $N_{B_6}$ | closed non-backtracking 6-walk count on $B_2(167)$ | `Alpha/CavityBackbone.lean` |
| $Z_A^2$ | $12^2$ (cuboctahedron kissing squared) | `Cascade/ElserSloaneShells.lean` |
| $M_4(E_8)$ | 4th-moment lattice constant | thesis Appendix F |
| Bannai-Sloane | 7-design constant for $E_8$ | [@bannai1981] |
| Elser-Sloane central shell | central shell of $E_8 \to H_4 \oplus \varphi H_4$ | `Cascade/ElserSloaneShells.lean` |

**The same integer 144 takes five independent readings.** This is the framework's
signature web-of-connections (per CLAUDE.md "Foreshadow and payoff" discipline): the
$144$ that locks $\alpha$'s leading $137 = 144 - 7$ (Chapter 6) is the same $144$
that is the $E_8$ central shell, the cuboctahedron kissing squared, the
Bannai-Sloane 7-design constant, and the Brandt cavity backbone $N_{B_6}$. The
discriminating power of the cavity lock $N_{B_6} = 144$ for selecting the prime 167
(Chapter 5 §5.4.2, condition 6) rests precisely on this over-determination: 167 is
the unique prime where the supersingular *arithmetic* ($N_{B_6}$) equals the $E_8$
*geometry* ($Z_A^2 = $ central shell).

### 4.5.2b The rotation matrix carries the Brandt spectrum {#sec:rotation-matrix-brandt}

The Elser-Sloane projection is not abstract — it has an **explicit $4 \times 8$ rotation matrix**
(Richter 2013; Dechant 2013 [@dechant2013]) whose entries are built from the golden ratio:

$$R = \begin{pmatrix}
1 & \varphi & 0 & -1 & \varphi & 0 & 0 & 0 \\
\varphi & 0 & 1 & \varphi & 0 & -1 & 0 & 0 \\
0 & 1 & \varphi & 0 & -1 & \varphi & 0 & 0 \\
0 & 0 & 0 & 0 & 0 & 0 & \varphi^2 & 1/\varphi
\end{pmatrix}
\label{eq:elser-sloane-rotation-matrix}$$

The distinct matrix entries are $\{0, \pm 1, \varphi, 1/\varphi, \varphi^2\}$. Every one is a
spectral datum of $B_2(167)$:

| entry | value | Brandt reading |
|---|---|---|
| $0$ | $0$ | blocked direction (rank defect in inter-plane blocks, §7.7.1c) |
| $\pm 1$ | $\pm 1$ | Eisenstein unit / Atkin-Lehner sign ($W = -1$) |
| $\varphi$ | $1.618$ | orbit-a eigenvalue $-(-\varphi)$ — the golden singular value (§7.7.1c) |
| $1/\varphi$ | $0.618$ | orbit-a eigenvalue — the golden conjugate |
| $\varphi^2$ | $2.618$ | meson round-trip eigenvalue on the B↔R block (§7.7.1c: $\{\varphi^2, 2, 1/\varphi^2, 0\}$) |

**The matrix that performs the golden fold $E_8 \to H_4 \oplus \varphi H_4$ is built from the
Brandt spectrum.** The orbit-a eigenvalues $\{1/\varphi, -\varphi\}$ of $B_2(167)$ — which enter
the framework through the cell's golden extremality $r_+/a = 1/\sqrt{5}$ (§4.1.2) and reappear
as the lepton mass-tower base (Chapter 7 §7.3.1) — are the literal entries of the projection
matrix that carries the $E_8$ root lattice into the 4D quasicrystal. *[computation]* for the
matrix and its entries (Sage `04_substrate/sage/15_elser_sloane_rotation_brandt_spectrum.sage`);
*[identification]* for the Brandt-spectrum reading.

The golden ratio enters the rotation matrix through the **icosahedral representation theory** of
$H_3$ and $H_4$ — the Coxeter groups with pentagonal edge label "5" in their diagrams. By
Dechant (2016, Chapter 5 §5.3.8), the 240 $E_8$ roots ARE the pinors of the icosahedral group
$H_3$ in the Clifford algebra of 3D space, so $\varphi = 2\cos(\pi/5)$ is the natural ring
generator of the icosahedral ground ring $\mathbb{Z}[\varphi]$ — not a framework choice but a
consequence of the five-fold symmetry of the icosahedron. The specific mapping from this
representation theory to the rotation matrix entries $\{0, \pm 1, \varphi, 1/\varphi, \varphi^2\}$
is through the $H_4$ coordinate system in which the 600-cell vertices are expressed as
$\mathbb{Z}[\varphi]$-linear combinations of unit vectors — each coordinate is an element of
$\mathbb{Z}[\varphi] = \{a + b\varphi : a, b \in \mathbb{Z}\}$, and the projection from $E_8$
to $H_4$ selects the $\varphi$-components. **Open**: deriving the SPECIFIC matrix entries
(why $\varphi^2$ and $1/\varphi$ appear in the fourth row rather than elsewhere) from the
Coxeter element's eigenspace decomposition is structurally expected but not yet computed in
detail. The Galois swap $m \mapsto 7m \pmod{30}$ (§4.5.1, `galois_swap_by_b_mod_30`) acts as
$\sqrt{5} \to -\sqrt{5}$ on the $H_4$ exponents ($7 \equiv 2 \pmod{5}$, swapping quadratic
residues and non-residues mod 5), and the multiplier $b = 7$ IS the same frustration that
subtracts from the cavity in $\alpha^{-1} = 144 - 7$.

**The rotation matrix entries are the UNITS of $\mathbb{Z}[\varphi]$ — derived, not chosen
(2026-06-26).** The entries $\{0, \pm 1, \varphi, 1/\varphi, \varphi^2\}$ are not an arbitrary
selection of golden numbers. They are the **invertible elements** (units) of the golden integer
ring $\mathbb{Z}[\varphi] = \{a + b\varphi : a, b \in \mathbb{Z}\}$, plus zero for blocked
directions. The algebraic norm in $\mathbb{Z}[\varphi]$ is
$\mathrm{Norm}(a + b\varphi) = (a + b\varphi)(a + b(1-\varphi)) = a^2 + ab - b^2$, and the
units are the elements with $|\mathrm{Norm}| = 1$ (Sage
`31_elser_sloane_rotation_derivation.sage`):

| entry | $\mathbb{Z}[\varphi]$ form | Norm | type |
|---|---|---|---|
| $0$ | $0 + 0\varphi$ | $0$ | blocked direction |
| $\pm 1$ | $\pm 1 + 0\varphi$ | $+1$ | rational units |
| $\varphi$ | $0 + 1\varphi$ | $-1$ | golden unit |
| $1/\varphi$ | $-1 + 1\varphi$ | $-1$ | golden unit (using $1/\varphi = \varphi - 1$) |
| $\varphi^2$ | $1 + 1\varphi$ | $+1$ | golden unit (using $\varphi^2 = \varphi + 1$) |

Every nonzero entry has $|\mathrm{Norm}| = 1$ — it IS a unit of $\mathbb{Z}[\varphi]$. The
rational units $\{\pm 1\}$ have $\mathrm{Norm} = +1$; the golden units
$\{\varphi, 1/\varphi, -\varphi, -1/\varphi, \varphi^2, \ldots\}$ have $\mathrm{Norm} = \pm 1$
alternating by power. *[computation]*

**Why units: the 600-cell coordinate axiom.** The 600-cell (the $H_4$ regular polytope with
$120$ vertices) has vertex coordinates in the **icosians** — quaternions with coefficients in
$\mathbb{Z}[\varphi]$. Every coordinate of a 600-cell vertex IS a $\mathbb{Z}[\varphi]$ element.
The rotation matrix $R$ projects $E_8$ root vectors (with integer coordinates) onto 600-cell
coordinate axes, so $R$'s entries ARE 600-cell coordinates — elements of $\mathbb{Z}[\varphi]$.
That they're specifically UNITS (not arbitrary $\mathbb{Z}[\varphi]$ elements) follows from the
projection's conformality: $R \cdot R^T$ is a scalar multiple of the identity (see below), so
each row of $R$ has the same norm, and the entries must be the shortest nonzero
$\mathbb{Z}[\varphi]$ vectors — which are precisely the units. *[theorem]* for the 600-cell
coordinate ring; *[identification]* for the "entries = units" reading.

**The derivation chain:**

1. *[theorem]* (Coxeter 1940): $E_8$ and $H_4$ share the Coxeter number $h = 30$. The $E_8$
   exponents $\{1, 7, 11, 13, 17, 19, 23, 29\}$ contain the $H_4$ exponents
   $\{1, 11, 19, 29\}$. This shared Coxeter number IS WHY $E_8$ can fold onto $H_4$.

2. *[theorem]* (Dechant 2013): The $240$ $E_8$ roots ARE the pinors of the icosahedral group
   $H_3$ in the Clifford algebra $\mathrm{Cl}(3)$. The golden ratio
   $\varphi = 2\cos(\pi/5)$ is the natural ring generator of $\mathbb{Z}[\varphi]$, the ground
   ring of $H_3$. Not a framework choice — forced by pentagonal geometry.

3. *[theorem]*: The Galois swap $m \mapsto bm \pmod{h}$ (multiplier $b = 7$) sends the $H_4$
   exponents $\{1, 11, 19, 29\}$ to the complement $\{7, 13, 17, 23\}$ (verified:
   $7 \times 1 = 7$, $7 \times 11 = 77 \equiv 17$, $7 \times 19 = 133 \equiv 13$,
   $7 \times 29 = 203 \equiv 23$, all mod 30). The swap acts as $\sqrt{5} \to -\sqrt{5}$ on
   $\mathbb{Q}(\sqrt{5})$ because $7 \equiv 2 \pmod{5}$ (a quadratic non-residue). This
   produces **two Galois-conjugate copies of $H_4$**: one at the $H_4$ exponents (the
   $\varphi$-components, Shell 2) and one at the complement (the $1/\varphi$-components,
   Shell 1).

4. *[construction]*: The rows of $R$ project $E_8$ root vectors onto the 600-cell axes. The
   first three rows project onto the 3D $H_3 \subset H_4$ (the icosahedral subgroup), with
   entries $\{0, \pm 1, \varphi\}$ — the icosahedral vertex coordinates. The fourth row projects
   onto the perpendicular phason space, with entries $\{\varphi^2, 1/\varphi\}$ — the
   inflation/deflation pair of the quasicrystal.

5. The entries ARE units of $\mathbb{Z}[\varphi]$ because the 600-cell coordinates live in
   $\mathbb{Z}[\varphi]$ and the projection's conformality selects the shortest vectors
   (= units, $|\mathrm{Norm}| = 1$).

**The projection is conformal: $R \cdot R^T = (S + \sqrt{5}) \cdot I_4$ (2026-06-26).** The
$4 \times 4$ Gram matrix of the rotation is a scalar multiple of the identity (Sage
`32_shell_norms_forced.sage`):

$$R \cdot R^T = (S + \sqrt{S}) \cdot I_4 = (5 + \sqrt{5}) \cdot I_4 \approx 7.236 \cdot I_4$$

This means the projection **preserves angles** — it is a conformal map from $\mathbb{R}^8$ to
$\mathbb{R}^4$, scaling all distances by $\sqrt{S + \sqrt{S}}$. The scalar $S + \sqrt{S} =
5 + \sqrt{5}$ involves the coplanar count $S = 5$ and its square root $\sqrt{S} = \sqrt{5}$
(the golden discriminant). The conformality IS WHY the two-shell structure has a clean split:
a conformal projection maps concentric spheres to concentric spheres, and the $E_8$ roots
(living on one sphere of radius $\sqrt{2}$) project to exactly two concentric spheres in the
$H_4$ space. *[computation]*

**The two-shell norms $\{\sigma_1, \sigma_1\varphi^2\}$ are forced (2026-06-26).** Under this
conformal projection, all 240 $E_8$ roots land on exactly two shells (verified on every root,
Sage `32_shell_norms_forced.sage`):

| shell | $|\pi(\alpha)|^2$ | count | $\mathbb{Q}(\varphi)$ content |
|---|---|---|---|
| Shell 1 | $\sigma_1 = 4$ | $120$ | rational ($4 + 0\varphi$) |
| Shell 2 | $\sigma_1\varphi^2 = 4(\varphi+1) \approx 10.47$ | $120$ | golden ($4 + 4\varphi$) |

**The shell ratio is forced by the golden recursion:**

$$\frac{\text{Shell 2}}{\text{Shell 1}} = \frac{\sigma_1\varphi^2}{\sigma_1} = \varphi^2 = \varphi + 1$$

This ratio is not a choice — it IS the golden recursion $\varphi^2 = \varphi + 1$. The two
shells are **Galois conjugates**: Shell 1 has the rational part of the projected norm
($\sigma_1(1 + 0\varphi) = 4$), Shell 2 has the golden part
($\sigma_1(1 + 1\varphi) = \sigma_1\varphi^2$). The Galois conjugation $\sqrt{5} \to -\sqrt{5}$
that swaps $\varphi \to -1/\varphi$ swaps the shell assignments of each root while preserving
the combinatorial structure (both shells have identical inner-product distributions: $60$
antipodal, $1920$ neighbor, $3240$ orthogonal, $1920$ obtuse pairs). *[computation]*

**Independent external realization — the Moxness fold, and the icosian-ring reason the
entries are units (2026-07-01).** The golden fold is not unique to the framework's $R$.
Schmidt, Irwin, and Urakhchina (2026) [@schmidt2026] fold the same 240 $E_8$ roots through the
top $4 \times 8$ block $\Pi$ of the **Moxness $H_4$-folding matrix** and obtain, in exact
$\mathbb{Q}(\sqrt{5})$ on every root, two 600-cell layers at squared norms
$\{6 - 2\sqrt{5},\, 4\}$ of ratio $\varphi^2$ (their Proposition 1). Reproducing $\Pi$
alongside $R$ on the same roots (Sage `56_moxness_fold_vs_elser_sloane_R.sage`): $\Pi$ is
conformal with $\Pi\,\Pi^\top = (5 - \sqrt{5})\,I_4$ — the exact **Galois conjugate** of the
framework's $R\,R^\top = (5 + \sqrt{5})\,I_4$ — and its shells $\{4,\, 6 - 2\sqrt{5}\}$ are the
Galois image ($\sqrt{5} \to -\sqrt{5}$) of the framework's $\{4,\, 6 + 2\sqrt{5}\}$. So the
Moxness $\Pi$ and the framework's Wick-conjugate fold $\bar R$ (§4.5.6) coincide up to an
orthogonal change of the $H_4$ frame — same conformal scale $5 - \sqrt{5}$, same shell pair,
and the same field-norm collapse $|R\alpha|^2\,|\bar R\alpha|^2 = 16 = \sigma_1^2$ on all 240
roots. *[computation]* (Sage `56_moxness_fold_vs_elser_sloane_R.sage`). Schmidt et al.'s
Remark 10 supplies the arithmetic reason the entries above are units: $E_8$ is isomorphic, as a
rank-8 $\mathbb{Z}$-lattice, to the **icosian ring** (rank-4 over $\mathbb{Z}[\tau]$,
$\tau = \varphi$); the rescaling $H_4 \mapsto \varphi H_4$ IS multiplication by the fundamental
unit $\tau$, and the two layers are one icosian root orbit under the two embeddings
$\mathbb{Z}[\tau] \hookrightarrow \mathbb{R}$, swapped by the same $\sqrt{5} \to -\sqrt{5}$ that
is the framework's Wick rotation (derivation-chain step 3). The fold is therefore a **change of
scalars** — rank-8-over-$\mathbb{Z}$ versus rank-4-over-$\mathbb{Z}[\tau]$ — which *forces* the
projection entries to be units of the icosian ground ring $\mathbb{Z}[\varphi]$ rather than
merely permitting it, upgrading the "600-cell coordinate axiom" above from *[identification]* to
a consequence of the icosian structure. *[theorem]* for the icosian ring $\cong E_8$ (classical;
Schmidt et al.\ Remark 10); *[computation]* for the $\Pi \leftrightarrow \bar R$ Galois-conjugate
verification.

**All 120 antipodal pairs stay in the same shell.** For every root $\alpha$, the antipodal root
$-\alpha$ projects to the SAME shell ($120/120$ same-shell, $0$ cross-shell). The involution
$\alpha \to -\alpha$ commutes with the shell assignment. This is a consequence of the projection's
linearity: $\pi(-\alpha) = -\pi(\alpha)$ has the same norm as $\pi(\alpha)$. *[computation]*

**Both root types contribute equally to each shell.** The $E_8$ roots consist of $112$ type-1
($\pm 1, \pm 1, 0, \ldots, 0$ and permutations) and $128$ type-2
($\pm 1/2, \ldots, \pm 1/2$ with even negative count). Each shell receives $56$ type-1 and $64$
type-2 roots, giving $56 + 64 = 120$ per shell. The shell assignment does NOT segregate by root
type — it cuts across both types, determined by the sign pattern of the nonzero coordinates
relative to the rotation matrix's structure. *[computation]*

**The base norm $\sigma_1 = 4$ specifically.** The base norm of Shell 1 is $\sigma_1 = 4 =
\operatorname{Tr}(B_2(167))$, the Brandt trace. This value is forced by the $E_8$ root norm
$|\alpha|^2 = 2$ combined with the rotation matrix's unit entries: a type-1 root with nonzero
coordinates at positions $i, j$ projects to norm$^2 = \sum_k (R_{ki}\alpha_i + R_{kj}\alpha_j)^2$.
When the two nonzero coordinates have the same sign (both $+1$ or both $-1$), the $\varphi$ and
$1$ entries in $R$ add constructively, giving norm$^2 = \sigma_1\varphi^2$ (Shell 2). When they
have opposite signs, they partially cancel, giving norm$^2 = \sigma_1$ (Shell 1). **The sign
pattern of the root coordinates IS the Wick rotation selector** (§4.5.2c): same-sign $\to$
golden (Shell 2, Lorentzian), opposite-sign $\to$ rational (Shell 1, Euclidean). *[computation]*

**Every supersingular curve sends exactly $\operatorname{rank}(E_8) = 8$ roots to each shell
(2026-06-26).** Cross-referencing the $15 \times 16$ independent-set partition (Sage
`19_e8_partition_direct.sage`) with the shell assignment of each root (Sage
`33_shell_structure_per_node.sage`) reveals a perfectly uniform split:

| node (curve type) | Shell 1 (rational) | Shell 2 (golden) | total |
|---|---|---|---|
| 0 through 14 | **8** | **8** | 16 |
| **all 15 nodes** | **120** | **120** | **240** |

**Every one of the 15 supersingular curve types sends exactly $8 = \operatorname{rank}(E_8)$
roots to Shell 1 and $8$ to Shell 2.** No node favors either shell. The split is perfectly
democratic — each node sees the same Euclidean/Lorentzian balance. The 16 microstates per
curve (whose $\log_2 16 = \sigma_1 = 4$ gives the Bekenstein denominator, §7.7.1k0f) decompose
as $8 + 8 = \operatorname{rank}(E_8) + \operatorname{rank}(E_8)$: half rational, half golden,
per node. *[computation]*

**The neighbor asymmetry: $\sigma_1/n_c = 32/24 = 4/3$.** Although the per-node shell counts
are uniform, the NEIGHBOR STRUCTURE is not. From a Shell 2 root (golden), of its 56 neighbors:
$32$ are also Shell 2 and $24$ are Shell 1. The ratio $32/24 = \sigma_1/n_c = 4/3$ — the Brandt
trace over the color count. Equivalently, the intra-shell neighbor fraction is
$32/56 = 4/7 = \sigma_1/b$ — the Brandt trace over the frustration. The intra-shell coupling
is stronger than the cross-shell coupling by the ratio $\sigma_1/n_c$, and the intra-shell
fraction of the total neighborhood IS $\sigma_1/b$. Both shells have identical intra-shell
structure (1920 intra-shell neighbor pairs each, 1440 cross-shell). *[computation]*

**The phason space does not break the symmetry.** Roots with nonzero coordinates in positions
7–8 (the phason/"higher-dimensional" coordinates that access the 4th row of $R$, with entries
$\{\varphi^2, 1/\varphi\}$) split 90/90 between shells — exactly 50-50, same as the "d=8 only"
roots (30/30). The cascade dimensions $d = 8$ vs higher do NOT segregate by shell. The two-shell
structure is a property of the FULL $E_8$ root system, not of any dimensional subset.
*[computation]*

**The structural reading.** The 8+8 split per node means each supersingular curve carries a
complete "Euclidean half" and "Lorentzian half" of its microstate content. The Wick rotation
(§4.5.2c) does not prefer certain curve types — it acts UNIFORMLY on all 15, splitting each
into two rank-sized halves. The asymmetry between the shells lives not in the per-node content
but in the COUPLING between nodes: the $32/24 = \sigma_1/n_c$ neighbor ratio means golden-shell
roots preferentially couple to OTHER golden-shell roots, with the coupling ratio set by the
Brandt trace over the color count. The Euclidean and Lorentzian sectors are democratically
distributed per node but kinematically biased in their inter-node coupling — the golden sector
is $\sigma_1/n_c = 4/3$ times more internally connected than cross-connected. *[computation]*
for all counts; *[identification]* for the Wick-rotation reading.

**The two shells ARE the quasicrystal — crystal and inflation at ratio $\varphi$ (2026-06-26).**
The Elser-Sloane projection IS the cut-and-project method that defines a quasicrystal (Elser
& Sloane 1987). The two shells are not abstract spectral sectors — they ARE the crystal and its
golden inflation, verified on all 240 roots (Sage `35_quasicrystal_shell_projection.sage`).

**The 3D inflation ratio is EXACTLY $\varphi$.** Projecting both shells to the physical 3D
subspace (the first three rows of $R$, the $H_3$ icosahedral directions):

$$\frac{\langle r \rangle_{\text{Shell 2}}}{\langle r \rangle_{\text{Shell 1}}}
= \frac{2.739}{1.693} = 1.618034 = \varphi$$

to six digits. Shell 2 IS the golden inflation of Shell 1. The two shells in 3D are two
concentric polyhedra at ratio $\varphi$: Shell 1 at the crystallographic (rational) radius,
Shell 2 at the quasicrystalline (golden) radius — the Penrose tiling's inflation factor
operating on the $E_8$ root system. *[computation]*

**The cross-shell fraction is EXACTLY $n_c/b = 3/7$.** Of the $6720 = 240 \times 56 / 2$ total
$E_8$ neighbor pairs (inner product $+1$):

| coupling | count | fraction | = |
|---|---|---|---|
| intra-Shell 1 (crystal↔crystal) | $1920$ | | |
| intra-Shell 2 (quasi↔quasi) | $1920$ | | |
| **intra-shell total** | **$3840$** | **$\sigma_1/b = 4/7$** | **$0.5714$** |
| **cross-shell (crystal↔quasi)** | **$2880$** | **$n_c/b = 3/7$** | **$0.4286$** |
| **total** | **$6720$** | $1$ | |

Match to $n_c/b$: **0.0000** — exact. The cross-shell coupling fraction IS the color count
over the frustration. The Fano partition $b = n_c + \sigma_1 = 3 + 4 = 7$ is the
shell-boundary decomposition:

- **$\sigma_1 = 4$ intra-shell neighbors per root**: the Bekenstein modes — couplings that
  stay WITHIN the same tiling sector (crystal↔crystal or quasicrystal↔quasicrystal). These
  are the modes that preserve the tiling, the modes the Bekenstein entropy counts ($1/\sigma_1
  = 1/4$), the modes the Ricci flow keeps in the cuboctahedral core.

- **$n_c = 3$ cross-shell neighbors per root**: the color modes — couplings that CROSS between
  the crystal and quasicrystal sectors. These are the modes that break the tiling symmetry,
  the modes that carry color charge, the modes that confine quarks (because a quark IS an
  inter-plane edge, §7.7.1b, and the inter-plane coupling crosses the shell boundary).

The total $\sigma_1 + n_c = 4 + 3 = 7 = b$ per root. Each root couples to $56 = b \times
\operatorname{rank}(E_8) = 7 \times 8$ neighbors, distributed as $\sigma_1 \times 8 = 32$
intra-shell and $n_c \times 8 = 24$ cross-shell. *[computation]*

**Gravity IS the cross-shell coupling.** The force at $q = b = 7$ (§9.1.2d) lives at the
crystal-quasicrystal boundary. The $n_c = 3$ cross-shell neighbor pairs per root ARE the
gravitational couplings — the force that connects the periodic (crystallographic, tiling,
Shell 1) sector to the aperiodic (quasicrystalline, non-tiling, Shell 2) sector. Gravity
couples crystal to quasicrystal; EM and the strong force couple within the crystal (Shell 1,
where the tiling closes); the weak force operates within the quasicrystal (Shell 2, where the
golden inflation acts and the orbit-a collapses).

The $b = 7$ that subtracts from every backbone ($\alpha^{-1} = 144 - 7$, Chapter 6) IS the
total crystal-quasicrystal boundary per root: $\sigma_1 + n_c = $ (modes that stay) + (modes
that cross) = the frustration. The frustration IS the boundary, and gravity IS the force at
the boundary. *[computation]* for all neighbor counts (exact on the 240 roots);
*[identification]* for the crystal-quasicrystal-gravity reading.

**The cascade produces 1 + 2 + 4 + 8 = 15 = H(167) shells — one per supersingular curve
(2026-06-26).** The Elser-Sloane golden fold at $d = 8$ gives 2 shells (Shell 1 and Shell 2,
proved above). Each higher cascade dimension introduces one additional factor of $E_8$
($E_8 \times E_8$ at $d = 16$, $3 \times E_8$ at $d = 24$), and each factor carries its own
golden fold. The total shell count at each rung is $2^k$ where $k$ is the number of factors
(Sage `36_cascade_shell_count.sage`):

| cascade rung | dim | lattice | factors | shells = $2^k$ |
|---|---|---|---|---|
| (unsplit) | — | — | $0$ | $2^0 = 1$ (the Eisenstein/photon, before any fold) |
| $d = 8$ | 8 | $E_8$ | $1$ | $2^1 = 2$ (the golden pair $\{1/\varphi, -\varphi\}$) |
| $d = 16$ | 16 | $E_8 \times E_8$ | $2$ | $2^2 = 4$ (heterotic fold) |
| $d = 24$ | 24 | $3 \times E_8$ | $3$ | $2^3 = 8$ (Leech fold) |

The cumulative total:

$$1 + 2 + 4 + 8 = 15 = H(167) = \dim(\mathrm{SU}(4)) = \text{first } \mathbb{CP}^3 \text{ Laplace mode}$$

**The cascade fold count IS the supersingular curve count.** Each shell at each level
corresponds to one of the 15 vertices of $B_2(167)$. The 15 supersingular curve types are the
15 shells of the three-level cascade, labeled by $\sigma_1 = 4$ binary fold digits:

- **bit 0** (the Eisenstein): photon (on) vs cuspidal (off) — before any fold
- **bit 1** (the $d = 8$ fold): Shell 1 (rational) vs Shell 2 (golden) — the orbit-a
- **bit 2** (the $d = 16$ fold): heterotic factor 1 vs factor 2
- **bit 3** (the $d = 24$ fold): Leech sector A vs sector B

$\sigma_1 = 4$ bits label $2^{\sigma_1} - 1 = 15$ nonzero types (excluding the null string).
And $2^{\sigma_1} = 16$ = the microstates per curve type = all 4-bit strings including the
null. *[computation]*

**The charpoly split $15 = 1 + 2 + 12$ refines as $15 = 1 + 2 + (4 + 8)$:**

| charpoly sector | cascade decomposition | Galois group |
|---|---|---|
| Eisenstein ($1$) | $2^0 = 1$ (unsplit) | trivial |
| orbit-a ($2$) | $2^1 = 2$ ($d = 8$ fold) | $C_2$ (dihedral, golden) |
| orbit-b ($12$) | $2^2 + 2^3 = 4 + 8$ ($d = 16 + d = 24$ folds) | $S_{12}$ (wild) |

**The orbit-b 12 = 4 + 8 splits at the isogeny threshold $|\lambda| = q = 2$ (2026-06-26).**
The 12 orbit-b eigenvalues of $B_2(167)$, sorted by $|\lambda|$, split EXACTLY into $\sigma_1 = 4$
with $|\lambda| > q$ and $\operatorname{rank}(E_8) = 8$ with $|\lambda| < q$ (Sage
`41_orbit_b_isogeny_threshold_split.sage`):

| group | eigenvalues | $|\lambda|$ range | count | = |
|---|---|---|---|---|
| **super-flip** | $\{+2.64, +2.41, -2.43, -2.55\}$ | $> q = 2$ | **4** | $\sigma_1$ |
| **sub-flip** | $\{+1.86, \ldots, -0.07, \ldots, -1.33\}$ | $< q = 2$ | **8** | $\operatorname{rank}(E_8)$ |

No eigenvalue sits ON $|\lambda| = 2$. The gap straddling $q$ is $0.55$ (nearest below: $1.86$,
nearest above: $2.41$). The threshold is the isogeny degree $q = 2$ — the integer that DEFINES
$B_2(167)$, not a fitted boundary. *[computation]*

**The super-flip modes sit at the Ramanujan circle's edges.** Their Hashimoto phases are
$\theta/\pi \in \{0.12, 0.18, 0.83, 0.86\}$ — clustered at the two ENDS of the phase range
(near the photon at $\theta = 0$ and near the antiphoton at $\theta = \pi$). The 8 sub-flip
modes spread across the MIDDLE ($\theta/\pi \in [0.27, 0.66]$). The $4 + 8$ split is EDGE vs
INTERIOR of the Ramanujan circle. *[computation]*

**The super-flip sum nearly vanishes.** The 4 super-flip eigenvalues sum to $0.072 \approx 0$;
the 8 sub-flip eigenvalues sum to $1.928 \approx 2 = \sigma_1^{(b)}$. Almost the entire orbit-b
trace $\sigma_1^{(b)} = 2$ is carried by the sub-flip (interior) modes. The super-flip modes
cancel in pairs ($+2.64$ against $-2.55$; $+2.41$ against $-2.43$) — they are the
matter/antimatter pairs at the Ramanujan boundary, paired by approximate Galois conjugation.
The sub-flip modes carry the net chirality. *[computation]*

**The resonance mechanism — why q = 2 is the natural boundary.** The complex-time partition
function $Z(t) = 1/(1 - e^{-t\lambda})$ at the hexagonal time $t = i\pi/Z_B$ (the up quark's
oscillation time, §7.7.1h) has $|Z| > 1$ (resonantly enhanced) for the 8 sub-flip modes and
$|Z| < 1$ (suppressed) for the 4 super-flip modes (Sage `40_orbit_b_split_complex_time.sage`).
The resonance pole sits at $\lambda = 0$ (the center of the Ramanujan circle); the sub-flip
modes are INSIDE the resonance window ($|1 - e^{-i\pi\lambda/6}| < 1$ iff $|\lambda| < q$), the
super-flip modes are OUTSIDE. **The hexagonal oscillation that gives the up quark its mass
(§7.7.1h) simultaneously partitions the orbit-b into the cascade's two fold groups** — the
resonance window IS the isogeny threshold. The same $q = 2$ that defines the flip, the qubit,
the Born rule ($1/q = 1/2$), and the Ramanujan bound ($2\sqrt{q}$) also draws the boundary
between the heterotic and Leech fold content. *[computation]*

**The physical reading: super-flip = heterotic ($d = 16$), sub-flip = Leech ($d = 24$).** The
$\sigma_1 = 4$ super-flip modes (frequency exceeding one flip, outside the resonance window)
are the $d = 16$ fold's contribution — the heterotic rung, where $E_8 \times E_8$ doubles the
cell and the Fano plane fills ($b = 7$ spin axes, §8.5.1). These modes sit at the Ramanujan
circle's edges (near the photon $\theta \approx 0$ and the antiphoton $\theta \approx \pi$) and
cancel in pairs — they are the matter/antimatter content at the boundary, carrying almost no
net trace. The $\operatorname{rank}(E_8) = 8$ sub-flip modes (frequency below one flip, inside
the resonance window) are the $d = 24$ fold's contribution — the Leech rung, where the third
$E_8$ factor adds and the rootless molten top is reached. These modes spread across the
Ramanujan circle's interior and carry almost the entire orbit-b trace
$\sigma_1^{(b)} = 2$. The total $4 + 8 = 12 = Z_A$, the FCC kissing number.
*[computation]* for the eigenvalue split and the resonance window; *[identification]* for the
cascade-rung assignment.

**The 4 super-flip modes ARE the 4 Bekenstein bits.** The $\sigma_1 = 4$ modes above the isogeny
threshold store the cascade's ADDRESS — each records a binary choice (above or below $q$ in one
of the four Hecke channels: Eisenstein, $d = 8$ golden, $d = 16$ heterotic, $d = 24$ Leech). They
cancel in pairs (sum $\approx 0$): paired matter/antimatter at the Ramanujan boundary, carrying
no net physics, only ADDRESS information — which of the $2^4 = 16$ microstates the system is in.
The $\operatorname{rank}(E_8) = 8$ sub-flip modes carry the CONTENT — the net trace
$\sigma_1^{(b)} = 2$, the chirality, the arrow of time, the physics that propagates. **The
paired part stores the address ($\sigma_1 = 4$ bits, one per fold). The net part carries the
content ($\operatorname{rank} = 8$ modes, the $E_8$ cell's degrees of freedom).** Bekenstein's
$1/\sigma_1 = 1/4$ counts ADDRESS bits per Planck area; the $8 = \operatorname{rank}(E_8)$
CONTENT modes per shell are what the address POINTS TO (the $8 + 8 = 16$ microstates per
supersingular curve, §4.5.2b). *[computation]* for the eigenvalue sums; *[identification]* for
the address/content reading.

**The Bekenstein entropy is 1 bit per cascade fold.** Each of the $\sigma_1 = 4$ folds stores 1
bit of information (the binary choice at each rung: which side of the golden conjugation). The
total entropy per curve type is $\sigma_1 = 4$ bits $= \log_2(16)$ microstates. The Bekenstein
coefficient $1/\sigma_1 = 1/4$ IS **one bit per fold per Planck area** — the information
density of the cascade measured in fold-bits. The $\sigma_1 = 4$ that is the Brandt trace, the
BPT photon-sphere radius, the Bekenstein denominator, and the FCC nearest-neighbor count is
simultaneously **the number of cascade folds that build the 15-vertex supersingular graph**.

The chain: 4 folds $\to 2^4 = 16$ microstates per type $\to 2^4 - 1 = 15$ nonzero types =
$H(167)$ supersingular curves $\to \log_2(16) = 4 = \sigma_1$ bits $\to 1/\sigma_1 = 1/4 =$
Bekenstein. The cascade fold count, the microstate count, the curve count, and the entropy
coefficient are one structure read four ways. *[computation]* for the shell counts and the
eigenvalue split; *[identification]* for the fold-bit and Bekenstein readings.

**The seriation across cascade dimensions.** The Elser-Sloane rotation acts on the 8D cell.
At higher cascade dimensions, the Myers-Perry equal-spin orbit radii are perfect squares of
framework constants, and the Fano plane's capacity to hold the spin planes determines whether
roots exist at each rung:

| $d$ | spins $S$ | photon $(S+1)^2$ | = | ISCO $(2S+1)^2$ | = | $1/(S+1)$ | Fano |
|---|---|---|---|---|---|---|---|
| $8$ | $3 = n_c$ | $16 = \sigma_1^2$ | trace² | $49 = b^2$ | frustration² | $1/4$ = Bekenstein | 3/7 (partial) |
| $16$ | $7 = b$ | $64 = \operatorname{rank}(E_8)^2$ | rank² | $225 = H(167)^2$ | class² | $1/8$ | **7/7 (full)** |
| $24$ | $11 = \beta_0$ | $\mathbf{144 = Z_A^2}$ | **THE CAVITY** | $529 = H(263)^2$ | muon class² | $1/12$ = Connes $\xi_0$ | ✗ overflows |

The fine-structure constant is the inter-dimensional orbit subtraction:

$$\alpha^{-1}_{\text{backbone}} = \underbrace{(S_{24}+1)^2}_{d=24\text{ photon sphere}} -
\underbrace{(2S_8+1)}_{d=8\text{ ISCO square root}} = 144 - 7 = 137$$

The EM coupling connects the Monster/Leech gravitational scale ($d = 24$, rootless, photon sphere
$= 144$) to the Kerr cell's confinement frustration ($d = 8$, rootful, $\sqrt{\text{ISCO}} = b = 7$).
And the entropy coefficient $1/(S+1) = 1/\sqrt{\text{photon sphere}}$ gives both the Bekenstein
$1/\sigma_1 = 1/4$ at $d = 8$ and the Connes Higgs coupling $1/Z_A = 1/12$ at $d = 24$ — one
formula at two cascade rungs. The Fano overflows at $d = 24$ ($\beta_0 = 11 > 7$ spin planes),
which is WHY the Leech is rootless: the gauge shadow cannot contain the matter prime's spin count.
*[computation]* (Sage `15_elser_sloane_rotation_brandt_spectrum.sage` §§5–9);
*[identification]* for the inter-dimensional orbit reading. The §7.7.1k0 derivation of the
orbit-radii table is developed in Chapter 7.

**Two complementary projections of the 8D cell.** The framework carries two independent projections:

| projection | direction | output | what it shows |
|---|---|---|---|
| $[111]$ (§4.1.8) | along the time/spin axis | Fano plane (2D) | color structure, gauge group |
| $\varphi$-fold (this section) | golden cut-and-project | $H_4 \oplus \varphi H_4$ (4D → 3D) | mass spectrum, quasicrystal |

The Fano projection kills the time axis and reveals the gauge/color content. The golden projection
kills the perpendicular space and reveals the mass/matter content. The Brandt spectrum lives in
both: the orbit-a eigenvalues $\{1/\varphi, -\varphi\}$ are entries of the rotation matrix (this
projection) and the chirality pair of the Fano shadow (§4.1.8, the prograde/retrograde orbital
directions). The two projections are complementary views of one object — the 8D extremal Kerr cell
on its $E_8$ lattice — and the Brandt matrix $B_2(167)$ is the arithmetic that encodes both.

### 4.5.2c The golden fold as Wick rotation — two shells, two sectors {#sec:golden-wick}

Applying the rotation matrix \eqref{eq:elser-sloane-rotation-matrix} to all 240 $E_8$ roots
reveals a sharp two-shell structure (Sage `21_kerr_orbits_under_golden_fold.sage`):

| shell | $|\pi_\||^2$ | exact $\in \mathbb{Q}(\varphi)$ | count | content |
|---|---|---|---|---|
| **Shell 1** | $4 = \sigma_1$ | $4 + 0\cdot\varphi$ (rational) | 120 | crystallographic |
| **Shell 2** | $4\varphi^2 \approx 10.47$ | $4 + 4\varphi$ (golden) | 120 | quasicrystalline |

**Shell ratio = $\varphi^2 = \varphi + 1$.** The golden recursion IS the ratio between the two
sectors of the projection. Shell 1 carries zero golden content in its norm (purely rational $4 =
\sigma_1$); Shell 2 carries the full golden scaling ($4\varphi^2 = 4(\varphi + 1)$, the orbit-a
recursion acting on the Brandt trace). *[computation]*

**The shells are combinatorially isomorphic.** Both have identical inner-product distributions:
60 antipodal pairs ($\langle\alpha,\beta\rangle = -2$), 1920 neighbor pairs ($+1$), 3240
orthogonal pairs ($0$), 1920 obtuse pairs ($-1$) — a perfect combinatorial mirror. All 120
antipodal pairs ($\alpha, -\alpha$) lie within the SAME shell (120 same-shell, 0 cross-shell).
The fold preserves the graph structure while scaling the metric by $\varphi^2$. *[computation]*

**The golden content flips by $\sqrt{q}$ between shells.** Decomposing each projected vector into
rational and $\varphi$-parts: Shell 1 has $|\varphi\text{-part}|/|\text{rational part}| = 0.706
\approx 1/\sqrt{2} = 1/\sqrt{q}$; Shell 2 has the ratio $1.417 \approx \sqrt{2} = \sqrt{q}$. The
ratio of ratios is $q = 2$ — the Ramanujan amplitude that connects the two shells' golden content
is the isogeny degree. *[computation]*

**This IS the Wick rotation.** The Wick rotation $t \to i\tau$ takes Minkowski (real time, the
propagating sector) to Euclidean (imaginary time, the confining sector). The golden fold does the
same at the root-lattice level:

- **Shell 1** ($|\pi|^2 = \sigma_1$, rational): the *Euclidean/crystallographic* sector. Integer
  norm, periodic tiling, the BPT orbit radii $\{1, 2, 4, 9\}M$ at integer positions. The
  "real" part of the Newman-Janis complex shift $z \to z + ia$.

- **Shell 2** ($|\pi|^2 = \sigma_1\varphi^2$, golden): the *Lorentzian/quasicrystalline* sector.
  Irrational norm, aperiodic tiling, the spin-corrected / frame-dragged orbits. The "imaginary"
  part of the Newman-Janis shift, carrying the extremal spin parameter $a = M/\sqrt{5}$.

The Newman-Janis shift for the extremal Kerr cell ($a = M$, $r_+/a = 1/\sqrt{5}$) maps
$\text{Shell 1} \to \text{Shell 2}$ by multiplying the norm by $\varphi^2 = \varphi + 1$ — the
golden recursion. The $\varphi^2$ is the square of the orbit-a eigenvalue $\varphi$, appearing as
a meson round-trip eigenvalue on the inter-plane blocks (§7.7.1c: the B↔R block has eigenvalues
$\{\varphi^2, 2, 1/\varphi^2, 0\}$). The Kerr-Schild double copy ($k_\mu \to k_\mu k_\nu$,
rapidity doubling $w \to 2w$, §4.1.9) squares the golden shift: one $\varphi$ for the gauge
solution, $\varphi^2$ for the gravitational. *[identification]* for the Wick/Newman-Janis reading;
*[computation]* for the shell structure, the golden-content flip, and the isomorphic
inner-product distributions.

**The Miller planes project to the golden shell.** All three Miller directions $[110], [101],
[011]$ project to norm$^2 = 4\varphi^2$ — they live in Shell 2 (the golden/Lorentzian sector).
The time axis $[111]$ projects to $(\varphi+1,\, \varphi+1,\, \varphi+1,\, 0)$ with norm$^2 =
3(\varphi+1)^2 = 3\varphi^4$, and all three Miller planes have $\cos^2(\text{Miller}, [111]) =
0.873$ in the projected space. The spatial/color structure lives in the quasicrystalline sector;
the rational shell carries the vacuum geometry. *[computation]*

**The projected distances are not uniform — they split by shell membership.** Root pairs at each
inner product produce MULTIPLE projected distances, depending on whether both roots are in Shell 1
(rational), both in Shell 2 (golden), or one in each. The projected distance-squared values are
all of the form $a + b\varphi$ in $\mathbb{Q}(\varphi)$, where $a$ is an integer and $b$ is a
multiple of 4 (Sage `22_wick_rotation_bpt_connection.sage` §1):

| $\langle\alpha,\beta\rangle$ | 8D dist² | 4D dist² values ($a + b\varphi$) | count |
|---|---|---|---|
| $+1$ (neighbors) | $2$ | $4 + 0\varphi = 4$ (same-shell) | 10/20 |
| | | $4 + 4\varphi = 4\varphi^2$ (cross-shell) | 10/20 |
| $0$ (orthogonal) | $4$ | $8 - 4\varphi,\; 8,\; 8+4\varphi,\; 8+8\varphi,\; 8+12\varphi$ | 1/4/6/4/5 |
| $-1$ (obtuse) | $6$ | $12 + 4k\varphi$ for $k \in \{1,2,3,4\}$ | 4/6/6/4 |
| $-2$ (antipodal) | $8$ | $16 + 0\varphi = 16$ (same-shell) | 10/20 |
| | | $16 + 16\varphi = 16\varphi^2$ (cross-shell) | 10/20 |

Two structural facts emerge. First, **same-shell pairs have rational projected distance**
($b = 0$), while **cross-shell pairs have golden-scaled distance** ($b > 0$). The fold sorts
neighbors and antipodals into a rational half and a golden half. Second, the orthogonal and obtuse
pairs fan out into a spectrum of golden multiplicities — the projection is NOT isometric; it
distorts the geometry in a $\varphi$-controlled way.

**The $\mathbb{Q}(\varphi)$-norms of the inflations are framework constants.** The algebraic norm
in $\mathbb{Q}(\varphi)$ — the product of a number $a + b\varphi$ with its Galois conjugate
$a + b(1-\varphi) = (a+b) - b\varphi$ — extracts the rational content. At each inner-product
value, this norm is a single framework integer (Sage `22_wick_rotation_bpt_connection.sage` §6):

$$\mathrm{Norm}_{\mathbb{Q}(\varphi)/\mathbb{Q}}(2 + \varphi) = (2+\varphi)(3-\varphi) = 5 = S$$
$$\mathrm{Norm}_{\mathbb{Q}(\varphi)/\mathbb{Q}}(2\varphi+3) = (2\varphi+3)(5-2\varphi) = 11 = \beta_0$$
$$\mathrm{Norm}_{\mathbb{Q}(\varphi)/\mathbb{Q}}(2) = 4 = \sigma_1$$

The computation of the middle identity: $(2\varphi + 3)(5 - 2\varphi) = 10\varphi - 4\varphi^2 +
15 - 6\varphi = 4\varphi + 15 - 4(\varphi+1) = 11$, using $\varphi^2 = \varphi + 1$. The norm
of $(2+\varphi)$: $(2+\varphi)(3-\varphi) = 6 - 2\varphi + 3\varphi - \varphi^2 = 6 + \varphi -
(\varphi + 1) = 5$. Both are exact. *[computation]*

| $\langle\alpha,\beta\rangle$ | inflation (cross-shell) | $\mathbb{Q}(\varphi)$-norm | = |
|---|---|---|---|
| $+1$ (neighbors) | $\varphi^2$ or $2$ | $\sigma_1 = 4$ | Brandt trace |
| $0$ (orthogonal) | spectrum around $2+\varphi$ | $S = 5$ | coplanar count |
| $-2$ (antipodal) | $\varphi^2$ or $2\varphi+3$ | $\beta_0 = 11$ | matter prime |

**The inflation norms are $\{\sigma_1, S, \beta_0\} = \{4, 5, 11\}$** — the Pythagorean legs
($\sigma_1 = 4$, $S = 5$) and the matter prime ($\beta_0 = 11 = 2S + 1$, the 24D spin count).
These sum to $\sigma_1 + S + \beta_0 = 20 = \sigma_1 \cdot S$ — the gauge-kinetic walk count
$N_{B_2}$ of Chapter 10 §10.1.3. The color count $n_c = 3$ (the other Pythagorean leg) is
ABSENT from the inflation norms because the golden fold acts WITHIN each color plane — it
preserves the color structure, so $n_c$ does not appear as a norm. The fold distorts lengths
by golden powers while leaving the three-color partition invariant. *[computation]*

**The Wick rotation angle — and why it is NOT the magic angle.** Treating the two shells as
components of a single vector in a 2D "Wick plane" (the Euclidean-vs-Lorentzian decomposition),
the rotation angle between them is

$$\theta_{\text{Wick}} = \arctan(\varphi) = 58.28°, \qquad
\cos^2\theta = \frac{1}{1+\varphi^2} = \frac{3-\varphi}{S}$$

where the last step uses $(1+\varphi^2)(3-\varphi) = 5 = S$ (verified exactly in
$\mathbb{Q}(\varphi)$, Sage `23_wick_vs_magic_angle_frustration.sage`). The $\cos^2$ of the Wick
angle IS $(3-\varphi)/S$ — the Galois conjugate of the coplanar count, divided by the coplanar
count itself. The magic angle of §4.1.3 is $\arccos(1/\sqrt{3}) = 54.74°$, with $\tan^2 =
2 = q$ (the isogeny degree). The Wick angle is $3.55°$ above it. The tan²-gap between them is
the **pentagonal frustration, geometrically derived** *[computation]*:

$$\tan^2(\theta_{\text{Wick}}) - \tan^2(\theta_{\text{magic}}) = \varphi^2 - q = (\varphi + 1) - 2
= \varphi - 1 = \frac{1}{\varphi}
\label{eq:wick-magic-gap}$$

**The tan²-gap is EXACTLY $1/\varphi$ — the orbit-a eigenvalue of $B_2(167)$.** The golden
recursion $\varphi^2 = \varphi + 1$ evaluated at the isogeny degree $q = 2$ gives $\varphi^2 - 2
= \varphi - 1 = 1/\varphi$: the quasicrystalline angle exceeds the crystallographic angle by the
orbit-a conjugate eigenvalue. Verified to $10^{-16}$ on the actual E₈ shell norms.

The two angles are $\arctan$ of the framework's two fundamental irrationals:

| angle | $\tan$ | $\tan^2$ | $\cos^2$ | source |
|---|---|---|---|---|
| magic ($54.74°$) | $\sqrt{q} = \sqrt{2}$ | $q = 2$ | $1/n_c = 1/3$ | cubic FCC lattice ($\mathbb{Q}(\sqrt{2})$) |
| Wick ($58.28°$) | $\varphi$ | $\varphi^2 = \varphi + 1$ | $(3-\varphi)/S$ | golden fold ($\mathbb{Q}(\sqrt{5})$) |
| **gap** ($3.55°$) | — | $\mathbf{1/\varphi}$ | $(n_c\varphi - \sigma_1)/H(167)$ | **the orbit-a eigenvalue** |

The magic angle is the Kerr horizon velocity $v = 1/\sqrt{q} = 1/\sqrt{2}$ at the critical
latitude (§5.5.9, the 60 leptoquark roots, the Ramanujan circle $|u| = 1/\sqrt{q}$, the critical
line $\operatorname{Re}(s) = 1/2$). The Wick angle is the golden fold's inter-shell angle. Their
gap IS the crystallographic restriction theorem expressed as an angular excess: the 5-fold
golden symmetry ($\varphi > 1$) cannot tile a periodic 3D lattice, and the irreducible angular
cost of this non-tiling is $1/\varphi$ in $\tan^2$.

**The two irrationals, the two fields, the two Coxeter families.** The magic angle lives in
$\mathbb{Q}(\sqrt{2})$ (the Ramanujan/isogeny field); the Wick angle lives in
$\mathbb{Q}(\sqrt{5})$ (the golden/orbit-a field). From §5.5.9 (velocity spectrum), the
$168 = |\operatorname{Aut}(\text{Fano})|$ colored $E_8$ roots split as $102$ in the
$\mathbb{Q}(\sqrt{5})$ family and $66$ in the $\mathbb{Q}(\sqrt{2})$ family. The magic angle
governs the $\mathbb{Q}(\sqrt{2})$ roots (the 60 leptoquarks at $v = 1/\sqrt{2}$); the Wick
angle governs the $\mathbb{Q}(\sqrt{5})$ roots (the 102 roots at $v = 1/\sqrt{5}$ and
$v = 2/\sqrt{5}$). The frustration gap $1/\varphi$ IS what separates the two families.

**This is the geometric origin of $\alpha^{-1} = 144 - 7$.** The cavity $N_{B_6} = 144$ counts
the crystallographic modes (at the magic angle, where the lattice can tile and close). The
frustration $b = 7$ counts the quasicrystalline excess modes (the gap between the magic and Wick
angles, where the golden 5-fold symmetry blocks closure). Their difference $137$ is the
electromagnetic coupling — the number of closed walks that survive after the frustration modes
are subtracted. The Hashimoto discriminant $\Delta_{\text{orbit-a}} = (-1)^2 - 4 \cdot 2 = -7$
(Chapter 6 §6.2) is the orbit-a polynomial's discriminant at the Chebyshev parameter — and
$|{-7}| = b$ is the integer manifestation of the tan²-gap $1/\varphi$ at the walk-count level.
*[computation]* for all identities (Sage `23_wick_vs_magic_angle_frustration.sage`);
*[identification]* for the $\alpha$ connection.

**The golden fold golden-sections the EM → YM Hecke step.** The unit Hecke step from $q = 2$
(EM) to $q = 3$ (strong/YM) spans $\tan^2 = 3 - 2 = 1$. The golden fold at $\tan^2 = \varphi^2$
splits this unit step into two golden parts (Sage `24_golden_partition_em_ym_gap.sage`):

$$\underbrace{\frac{1}{\varphi}}_{= 0.618 \text{ (EM → Wick)}} +
\underbrace{\frac{1}{\varphi^2}}_{= 0.382 \text{ (Wick → YM)}} = 1
\label{eq:golden-partition-em-ym}$$

since $1/\varphi + 1/\varphi^2 = (\varphi + 1)/\varphi^2 = \varphi^2/\varphi^2 = 1$. **The golden
ratio golden-sections the unit Hecke step** — dividing it in the unique ratio where the whole is
to the large part as the large part is to the small part. The EM→Wick gap is $1/\varphi$ (the
orbit-a eigenvalue); the Wick→YM gap is $1/\varphi^2$ (the orbit-a eigenvalue squared). The
golden fold IS the phase transition between confinement and deconfinement: below the fold ($q = 2$,
EM), the Ollivier-Ricci curvature is negative (confining, Chapter 7 §7.7.1f); above ($q = 3$, YM),
the curvature begins to flatten (asymptotic freedom). *[computation]*

**The $\mathbb{Q}(\varphi)$-norm of each force's gap from the golden fold IS the orbit-a
polynomial evaluated at the shifted Hecke frequency.** The $\mathbb{Q}(\varphi)$-norm of
$q - \varphi^2$ (the tan²-gap from the Wick fold to force $q$) simplifies to a universal
polynomial:

$$\mathrm{Norm}_{\mathbb{Q}(\varphi)/\mathbb{Q}}(q - \varphi^2) = (q - \varphi^2)(q - \bar\varphi^2)
= q^2 - 3q + 1 = (q-2)^2 + (q-2) - 1
\label{eq:norm-polynomial}$$

**This IS the orbit-a polynomial $T^2 + T - 1$ evaluated at $T = q - 2 = q - q_{EM}$** — the
golden minimal polynomial of $B_2(167)$, shifted by the EM isogeny degree. Evaluating at each
framework Hecke frequency:

| $q$ | force | $T = q - 2$ | $T^2 + T - 1$ | = | framework constant |
|---|---|---|---|---|---|
| $2$ | EM | $0$ | $-1$ | unit | the baseline |
| $3$ | strong / YM | $1$ | $+1$ | unit | **EM and YM are equidistant from the fold in norm** |
| $5$ | weak | $3$ | $11$ | $\beta_0$ | the QCD one-loop coefficient, the matter prime |
| $7$ | gravity | $5$ | $29$ | $m_8$ | the 8th $E_8$ Coxeter exponent, $H(349)$ (tau class number) |
| $11$ | ($\beta_0$) | $9$ | $89$ | $F_{11}$ | the 11th Fibonacci number |

**The orbit-a polynomial generates the force hierarchy.** The golden minimal polynomial of
$B_2(167)$ — the factor $T^2 + T - 1$ of the charpoly whose roots are $\{1/\varphi, -\varphi\}$
(Chapter 5 §5.3.3) — evaluated at each force's Hecke shift from EM, produces the framework constant
that organizes that force. At the EM and YM scales ($T = 0, 1$), the norm is $\pm 1$ (unit) — EM and
YM are the two closest forces to the golden fold, equidistant in norm. At the weak scale
($T = 3 = n_c$), the norm is $\beta_0 = 11$ — the matter prime that drives asymptotic freedom.
At the gravity scale ($T = 5 = S$), the norm is $m_8 = 29$ — the largest $E_8$ Coxeter exponent,
which is also the tau lepton's class number $H(349)$. The mass gap, the frustration, and the
golden partition are one object: the orbit-a polynomial at different Hecke depths.
*[computation]* for all norm values (Sage `24_golden_partition_em_ym_gap.sage` §§7–10);
*[identification]* for the force-hierarchy reading.

**The Newman-Janis shift is $\sigma_1 \cdot \varphi$.** The norm-squared difference between
the two shells is $|\text{Shell 2}|^2 - |\text{Shell 1}|^2 = \sigma_1\varphi^2 - \sigma_1 =
\sigma_1(\varphi^2 - 1) = \sigma_1 \cdot \varphi = 4\varphi \approx 6.47$. The Newman-Janis
complex shift $z \to z + ia$ that generates the Kerr geometry from Schwarzschild (Guevara-Ochirov-
Vines 2018 [@gov2018], §4.1.9) maps Shell 1 to Shell 2 with amplitude $\sigma_1\varphi$ — the
Brandt trace times the orbit-a eigenvalue. The norm ratio $\varphi^2 = \varphi + 1$ is the golden
recursion, and the double copy ($k_\mu \to k_\mu k_\nu$, rapidity $w \to 2w$, Monteiro-
O'Connell-White 2014 [@mow2014]) squares the shift: one golden fold for the gauge solution
(norm $\to \sigma_1\varphi$, the $\sqrt{\text{Kerr}}$), two for the gravitational (norm $\to
\sigma_1\varphi^2$, the full Kerr). The EM depth $n_e = 107$ (one golden fold from Planck) and
the gravity depth $2n_e = 214$ (two golden folds) are the $\varphi$-depth realization of this
shell-ratio doubling. *[identification]* for the double-copy reading; *[computation]* for the
shift magnitude and norm ratio.

**The jitterbug's two modes map onto the shell structure.** The 12 cuboctahedron vertices
$v(t=1) = \{(\pm 1, \pm 1, 0) \text{ cyclic}\}$ — which ARE the 12 $E_8$ roots with support in
coordinates $\{0, 1, 2\}$ — project through the rotation matrix as **6 to Shell 1** (rational,
$|Rv|^2 = \sigma_1 = 4$) and **6 to Shell 2** (golden, $|Rv|^2 = \sigma_1\varphi^2$). The split
is determined by the sign pattern: same-sign pairs $(+1,+1,0,\ldots)$ go golden (Shell 2);
opposite-sign pairs $(+1,-1,0,\ldots)$ stay rational (Shell 1). The relative phase between the
two nonzero coordinates IS the Wick rotation selector (Sage
`28_jitterbug_through_golden_fold.sage`). *[computation]*

The icosahedron ($t = \varphi$) projects BEYOND both shells — to norms $7 + 8\varphi \approx
19.9$ and $11 + 16\varphi \approx 36.9$, both larger than $\sigma_1\varphi^2 \approx 10.5$. The
octahedron ($t = 0$) projects BELOW Shell 1 — to norm $2 + \varphi \approx 3.62 < \sigma_1 = 4$.

| jitterbug state | $t$ | projected norm | location | physical mode |
|---|---|---|---|---|
| octahedron | $0$ | $2 + \varphi$ | below Shell 1 | **gravity** (compressed inward) |
| **cuboctahedron** | $1$ | $\sigma_1$ and $\sigma_1\varphi^2$ (6+6) | **ON both shells** | the **Higgs saddle** |
| icosahedron | $\varphi$ | $7 + 8\varphi$ and $11 + 16\varphi$ | beyond Shell 2 | **EM** (sheared outward) |

**The cuboctahedron is the ONLY jitterbug state that touches both shells simultaneously.** It is
the bridge between the Euclidean (Shell 1) and Lorentzian (Shell 2) sectors — the Higgs saddle of
§4.3.3, the flat-spacetime VEV, the $t = 1$ configuration from which the two physical modes
depart. Gravity compresses inward (below Shell 1): the octahedron at $|Rv|^2 = 2 + \varphi <
\sigma_1$ is the compression endpoint. EM shears outward (beyond Shell 2): the icosahedron at
$|Rv|^2 > \sigma_1\varphi^2$ is the shear endpoint. The jitterbug's two physical modes —
gravitational compression (Phase 1, irreversible, the cascade) and electromagnetic oscillation
(Phase 2, reversible, the breathing) — are the two DIRECTIONS away from the shell boundary, one
inward and one outward. *[computation]*

**The Weyl-Ricci curvature decomposition — conformal geometry + matter arithmetic = walk counts.**
The angular gap norm (the Weyl/conformal part) and the Hecke norm (the Ricci/matter part) are not
the same object — they are the **two components of the curvature** at each Hecke frequency, and
their SUM gives the walk-count integer that organizes each force (Sage
`26_weyl_ricci_curvature_decomposition.sage`, verified on the actual golden eigenform at level 167):

$$R(q) = \underbrace{q^2 - 3q + 1}_{\text{Weyl (conformal, geometric)}} +
\underbrace{\mathrm{Norm}(a_q(f_6))}_{\text{Ricci (matter, arithmetic)}}
\label{eq:weyl-ricci-curvature}$$

The **Weyl** part is $q^2 - 3q + 1 = T^2 + T - 1\big|_{T=q-2}$ — the orbit-a polynomial at the
shifted Hecke frequency, **universal** (depends only on $\varphi$ and $q$, independent of the
specific level 167). The **Ricci** part is $\mathrm{Norm}_{\mathbb{Q}(\varphi)/\mathbb{Q}}(a_q(f_6))$
— the $\mathbb{Q}(\varphi)$-norm of the golden eigenform's Hecke eigenvalue at prime $q$,
**level-specific** (depends on the modular form at level 167, carrying the arithmetic of the
supersingular $j$-invariants). Evaluated at the four framework Hecke frequencies:

| force | $q$ | Weyl: $q^2{-}3q{+}1$ | Ricci: $\mathrm{Norm}(a_q)$ | $R(q)$ | = |
|---|---|---|---|---|---|
| **EM** | $2$ | $-1$ | $-1$ | $\mathbf{-2}$ | $-q = -\sigma_1^{(b)}$ |
| **YM (strong)** | $3$ | $+1$ | $-1$ | $\mathbf{0}$ | **RICCI FLAT** |
| **weak** | $5$ | $11 = \beta_0$ | $+1$ | $\mathbf{12}$ | $Z_A$ (FCC kissing number) |
| **gravity** | $7$ | $29 = m_8$ | $5 = S$ | $\mathbf{34}$ | $\sigma_3$ (three-walk count) |

Every entry is a named framework constant: Weyl gives $\{-1, 1, \beta_0, m_8\}$, Ricci gives
$\{-1, -1, 1, S\}$, and the sum gives $\{-q, 0, Z_A, \sigma_3\}$. *[computation]* for all values.

**The YM vacuum is Ricci-flat.** At $q = 3$, the Weyl (conformal) curvature is $+1$ (from
$9 - 9 + 1 = 1$) and the Ricci (matter) curvature is $-1$ (from $\mathrm{Norm}(a_3) =
\mathrm{Norm}(\bar{a}_0) = a_0 \cdot \bar{a}_0 = -1$, the product of roots of $x^2 + x - 1$).
They **exactly cancel**: $R(3) = 0$. The mechanism is Galois conjugation — at $q = 3$ the golden
eigenform's Hecke eigenvalue is $a_3 = -a_0 - 1 = \bar{a}_0$ (the Galois conjugate of the $T_2$
eigenvalue $a_0 = 1/\varphi$), and its norm is the product of roots $= -1$ = the negative of the
Weyl. The strong vacuum is Ricci-flat because the geometry and the arithmetic are related by the
Galois involution of the golden field at the YM frequency. *[computation]*

**The proton mass is the full curvature at the gravitational frequency.** At $q = 7$:
$R(7) = 29 + 5 = 34 = \sigma_3 = \operatorname{Tr}(B_2(167)^3)$. The three-walk count that
gives the proton mass $m_p/m_e = \sigma_3 \cdot Q_b'(1) = 34 \times 54 = 1836$ (Chapter 7
§7.2.2) decomposes as the **largest $E_8$ Coxeter exponent** $m_8 = 29$ (the conformal part,
pure geometry) plus the **coplanar count** $S = 5$ (the matter part, arithmetic). The proton's
topological cost comes from BOTH the Weyl and the Ricci at the gravity scale: $29$ from the
cell's conformal structure, $5$ from the matter content at level 167. *[computation]*

**The weak scale is the FCC coordination.** At $q = 5$: $R(5) = 11 + 1 = 12 = Z_A$. The FCC
kissing number — the cuboctahedron vertex count, the most fundamental coordination integer — is
the full curvature at the weak scale. The Weyl part is $\beta_0 = 11$ (the QCD one-loop
coefficient), and the Ricci part is $+1$ (the unit, because $a_5 = -1 \in \mathbb{Z}$ at the
ramified prime $5 = S$ — the golden field's discriminant prime collapses the eigenvalue to a
rational integer, $\mathrm{Norm}(-1) = 1$). The weak force's matter content is trivial because
the ramification absorbs it. *[computation]*

**What the decomposition says about the four forces.** The Weyl part
$q^2 - 3q + 1$ is a monotonically increasing function of $q$, growing quadratically — the
conformal curvature gets stronger at deeper Hecke frequencies. The Ricci part
$\mathrm{Norm}(a_q)$ is bounded by $4q$ (Ramanujan: $|a_q| \leq 2\sqrt{q}$, so
$|\mathrm{Norm}(a_q)| \leq 4q$) — the matter curvature grows at most linearly. So at large $q$
(deep forces), the Weyl dominates: gravity ($q = 7$) is 85% conformal ($29/34$). At small $q$
(shallow forces), the Ricci can compete: EM ($q = 2$) is 50% matter. And at $q = 3$ (YM), the
matter exactly cancels the geometry — the strong force lives on the flat point where conformal
and arithmetic balance.

This decomposition connects the golden fold (the Wick rotation of §4.5.2c) to the mass spectrum
(Chapter 7) through the curvature at each force: the orbit-a polynomial provides the universal
conformal scaffold, the golden eigenform's Hecke norms provide the level-specific matter content,
and their sum at each Hecke frequency IS the walk-count integer that gives the physics at that
scale. *[computation]* for all curvature values (Sage
`26_weyl_ricci_curvature_decomposition.sage`); *[identification]* for the Weyl-Ricci, YM
Ricci-flat, and proton-decomposition readings.

**The decomposition at higher Hecke primes — universality and a second Ricci-flat point
(2026-06-26).** Extending the decomposition beyond the four forces to all primes $q \leq 47$
(Sage `29_weyl_ricci_higher_primes.sage`) reveals that the structural pattern is universal,
not confined to $\{2, 3, 5, 7\}$. The Weyl part $q^2 - 3q + 1$ remains strictly monotone
increasing (verified through $q = 47$), the Ricci part satisfies $|\mathrm{Norm}(a_q)| \leq 4q$
at every prime (the Ramanujan bound, Deligne 1974), and the Weyl dominance fraction
$|W|/|R(q)|$ grows monotonically from $1/2$ at $q = 2$ to $239/244$ by $q = 17$.

The extended table at the $E_8$ Coxeter exponent primes $\{7, 11, 13, 17, 19, 23, 29\}$:

| $q$ | Weyl | Ricci | $R(q)$ | Weyl ID | Ricci ID | $R(q)$ ID |
|---|---|---|---|---|---|---|
| $7$ | $29$ | $5$ | $34$ | $m_8$ | $S$ | $\sigma_3$ |
| $11$ | $89$ | $\mathbf{0}$ | $\mathbf{89}$ | $F_{11}$ | **Ricci-flat** | $F_{11}$ |
| $13$ | $131$ | $5$ | $136$ | | $S$ | $8 \cdot H(197)$ |
| $17$ | $239$ | $5$ | $244$ | | $S$ | |
| $19$ | $305$ | $-20$ | $285$ | | $-N_{B_2}$ | $15 \cdot m_6$ |
| $23$ | $461$ | $-1$ | $460$ | | $-1$ | $20 \cdot H(263)$ |
| $29$ | $755$ | $11$ | $766$ | | $\beta_0$ | |

**$q = 11$ is also Ricci-flat.** This is the second zero of the Ricci part, after $q = 3$ (YM).
The mechanism is the same $\varphi$-closure that §5.4.4b records: $a_{11}(f_6) = 0$ — the golden
eigenform's Hecke eigenvalue at $q = 11 = \beta_0$ is **exactly zero** (the matter prime is a
supersingular prime of the golden eigenform), so $\mathrm{Norm}(0) = 0$. Two Ricci-flat Hecke
frequencies exist: the YM scale ($q = 3$) and the matter prime ($q = 11 = \beta_0$), where
conformal geometry and matter arithmetic exactly cancel. At $q = 11$ the full curvature is
purely Weyl: $R(11) = 89 = F_{11}$, the 11th Fibonacci number — a golden-sequence integer
emerging from the purely conformal part at the matter prime. *[computation]*

**Three structural consequences of the higher-prime data.**

1. **The Ricci part sums to $\sigma_1$ across the four forces.** $\mathrm{Norm}(a_2) +
   \mathrm{Norm}(a_3) + \mathrm{Norm}(a_5) + \mathrm{Norm}(a_7) = (-1) + (-1) + 1 + 5 = 4 =
   \sigma_1 = \operatorname{Tr}(B_2(167))$. The total matter curvature across all four forces
   equals the Brandt trace — the matrix's own self-interaction count. *[computation]*

2. **The Ricci uses a tiny vocabulary.** Across the first 15 primes, the Ricci values are drawn
   from $\{-79, -71, -20, -1, 0, 1, 4, 5, 11, 31, 49\}$ — only 11 distinct values. Five of
   these are exact framework constants ($\{-1, 0, 1, 5, 11\} = \{-\text{unit}, \text{ss},
   \text{unit}, S, \beta_0\}$), and two more are framework products ($-20 = -\sigma_1 \cdot S =
   -N_{B_2}$, $4 = \sigma_1$, $49 = b^2$). The matter curvature draws from the framework's
   own integer palette.

3. **Weyl dominance is universal above $q = 5$.** At $q = 5$ (weak), the Weyl fraction is
   $11/12$. At $q = 11$ it reaches $89/89 = 1$ exactly (pure Weyl, since $\mathrm{Norm}(a_{11}) = 0$).
   At $q = 17$ it is $239/244$. By $q = 29$ it is $755/766$. **The deeper the Hecke frequency, the more the curvature is pure
   conformal geometry** — the matter arithmetic becomes negligible. Only at the EM scale ($q = 2$,
   $|W|/|R| = 1/2$) does the matter curvature contribute equally, and only at the YM scale ($q = 3$) does
   it cancel the geometry exactly. This is the structural reason the EM coupling is the most
   "interesting" — it is the one force where both components matter.

**The two Ricci-flat primes are the two $\varphi$-closure supersingular primes.** At $q = 3$:
$a_3 = \bar{a}_0$ (the Galois conjugate), $\mathrm{Norm} = -1$ (the product of golden
conjugates), cancelling $\mathrm{Weyl} = +1$. At $q = 11$: $a_{11} = 0$ (supersingular —
transparent), $\mathrm{Norm} = 0$, contributing nothing. Two different mechanisms produce
Ricci-flatness: Galois conjugation at $q = 3$ and supersingular vanishing at $q = 11$. The
third $\varphi$-closure prime $q = 47 = L_8$ has $a_{47} = 7 = b$ (§5.4.4b), with
$\mathrm{Norm}(7) = 49 = b^2 \neq 0$ — NOT Ricci-flat. The Boltzmann prime carries the
frustration into its Ricci curvature rather than cancelling it; its $R(47) = 2069 + 49 = 2118$,
overwhelmingly conformal. *[computation]* for the full table (Sage
`29_weyl_ricci_higher_primes.sage`, all primes $q \leq 47$).

### 4.5.3 Space, time, and the hidden dimensions

The Elser-Sloane projection gives the framework's reading of what space, time, and the higher dimensions *are*.

The 3+1 dimensions we observe are a projection of the 8D/16D/24D tower. The photon at the 24D rung is the $U(1)$ of $U(11)$ — the mode coherent across all $\beta_0 = 11$ spin planes of the rootless Leech vacuum (§4.4.2). At the 8D rung it is the Eisenstein $\lambda = 3$ mode of $B_2(167)$. What we measure in 3+1 is the $H_4$ shadow of these higher-dimensional objects. The 3+1 is not where the physics lives; it is what the physics looks like after the cascade compresses it.

- **Space (3D)** = the projected frozen roots — the FCC cuboctahedron as the 3D spatial slice of the $H_4$ parallel block.
- **Time** = the $[111]$ body diagonal — the projected bulk spin axis (§4.6).
- **Higher dimensions** = the perpendicular space $\varphi H_4$, still dynamically active as quasicrystal phasons. The "extra dimensions" are not compactified and hidden in the Kaluza-Klein sense; they are the perpendicular block of the cut-and-project — the phason sector whose dynamics contributes to the quantum structure developed in Chapter 11.

*[identification]* These readings are the framework's structural interpretation of the Elser-Sloane projection; the projection itself is a theorem-grade construction [@elser1987].

### 4.5.4 Boyle-Mygdalas: the Lorentzian extension to $(3+1)$D spacetime {#sec:boyle-mygdalas}

Boyle and Mygdalas [@boyle2026] (January 2026) extended the Elser-Sloane
construction to **spacetime**. They showed that the unique even self-dual Lorentzian
lattice $\mathbb{II}_{9,1} = E_8 \oplus \mathbb{II}_{1,1}$ ($E_8$ plus a 2D hyperbolic
plane carrying one time and one space dimension) projects by symmetric cut-and-project to
$(3+1)$-dimensional **Lorentzian quasicrystals**. An observer on the irrationally-sloped
$(3+1)$D slice sees infinite Minkowski spacetime — despite the universe being fully
compactified in 10D. The quasicrystal inherits discrete scale invariance with scale factor
$\lambda_0 \approx 1.176$ (a Salem number of degree 10, the Perron eigenvalue of the
$E_{10}$ Coxeter element). *[theorem]* for the projection construction.

**The Salem number IS the per-color golden fold (2026-06-25).** The Boyle-Mygdalas scale
factor $\lambda_0 = 1.17628\ldots$ matches $\varphi^{1/n_c} = \varphi^{1/3} = 1.17399\ldots$
to **0.20%** (`experiments/sage/ch12_cosmology/boyle_turok_integration_tests.sage`). The
quasicrystal inflates by one-third of a golden fold per discrete scale step — three steps
to one full golden fold — because $n_c = 3$ colors partition each step. The framework's
golden ratio $\varphi$ (from the orbit-a eigenvalues $\{1/\varphi, -\varphi\}$ of $B_2(167)$,
Chapter 5 §5.3.3) and the Boyle-Mygdalas Salem number (from the $E_{10}$ Coxeter element)
are the same irrational at different resolutions: $\lambda_0^{n_c} \approx \varphi$ to
$0.6\%$. The Elser-Sloane Euclidean projection $E_8 \to H_4 \oplus \varphi H_4$ (§4.5.1)
inflates by the full $\varphi$; the Lorentzian projection $\mathbb{II}_{9,1} \to
\mathbb{R}^{3,1}$ inflates by $\varphi^{1/n_c}$, one color-channel at a time. The
discrete scale invariance of the Lorentzian quasicrystal is the golden ratio
**distributed over three colors**. *[computation]* for the 0.20% match; *[identification]*
for the per-color reading.

**The seesaw mechanism for the hierarchy.** At $n = 6$ extra dimensions (precisely the
$\mathbb{II}_{9,1}$ compactification), Boyle-Mygdalas's volume seesaw reduces EXACTLY to
$M_\mathrm{EW}^2 \approx M_\mathrm{vac} \cdot M_\mathrm{Pl}$ — the observed hierarchy.
The framework's $G/\alpha = \varphi^{-214} \times 137$ (Chapter 12) and Boyle's seesaw are
**different parameterizations of the same hierarchy**: one from the lattice side (material
property ratio of FCC compression to shear), one from the quasicrystal embedding side
(volume seesaw of an irrationally-sloped slice). *[identification]*

### 4.5.5 The Bianchi dimensional ladder — two lifts of the same $E_8$ {#sec:bianchi-ladder}

The framework's crystallization stages $\{1, 2, 3\}$ (§4.3, at primes $\{2, 3, 5\}$)
match a second dimensional-lift structure, independent of Boyle-Mygdalas: the
**Bianchi / hyperbolic billiard ladder** of De Clerck-Hartnoll-Yang (DCHY 2507
[@dchy2507]), which extends Hartnoll-Yang's BKL cosmological billiard to higher
dimensions. BKL billiards exist at a ladder indexed by the integers of normed division
algebras:

| stage | prime | role in $\mathbb{Q}(\varphi)$ | billiard | root system | gravity | DCHY |
|---|---|---|---|---|---|---|
| 1 (1D pair) | 2 | first inert | $\mathcal{H}^2$ | $A_1 \oplus A_1$ | 4D | HY 2502 |
| **2 (2D hex)** | **3** | **second inert** | $\mathcal{H}^3$ | $A_2$ | **5D** | **DCHY §2.1** |
| 3 (3D FCC) | 5 | ramified | $\mathcal{H}^5$ | $C_2, G_2$ | 7D | predicted |
| (4, octonion) | — | — | $\mathcal{H}^9$ | $E_{10}$ | 11D | DHN 2002 |

**Stage 2 is DCHY's 5D gravity billiard.** The framework's 6 nearest-neighbor directions
in a hexagonal sheet ($Z_B = 6$) form the $A_2$ root system — the SAME mathematical
object as DCHY's equilateral-triangle billiard domain for 5D pure gravity. Two physical
pictures of one root system: the framework sees 2D crystallization of primons at $120°$
junctions; DCHY sees a superspace BKL billiard. *[identification]*

#### The ladder, checked against the sources, and what our object supplies (2026-09-04)

The table above was previously carried on our reading of these papers. It has now been
checked against the papers themselves, and three things need saying: what the ladder is in
the authors' own words, which of its cells we cannot source, and what our object contributes
at the end of it.

**The ladder, verbatim.** De Clerck-Hartnoll-Yang state it directly: *"there is a close
connection between the integers of normed division algebras $(\mathbb{R}, \mathbb{C},
\mathbb{H}, \mathbb{O})$ and generalised modular groups. The corresponding fundamental
domains are within $\mathcal{H}^2$, $\mathcal{H}^3$, $\mathcal{H}^5$ and $\mathcal{H}^9$
and all arise as the cosmological billiard of simple gravitational theories."* So the rungs
are indexed by the Hurwitz chain $1, 2, 4, 8$ — the same chain that forces $d = 8$ in §4.1 —
and not by anything we imposed. Their $\mathcal{H}^3$ rung is derived in the paper (5d
gravity, Eisenstein integers, *"a triangular lattice in $\mathbb{C}$, related to the root
system of the Lie algebra $A_2$"*), which is the cell our table attributes to DCHY §2.1 and
is correct as attributed.

**Three distinct objects, which must not be merged.** Hartnoll-Yang's billiard is
*four-dimensional vacuum gravity*: in their words, *"for four-dimensional gravity, the
billiard domain is half of the fundamental domain of $PSL(2,\mathbb{Z}) \subset
PSL(2,\mathbb{R})$ acting on the hyperbolic plane $\mathcal{H}^2$"*, with eigenmodes *"the
odd automorphic forms of $PSL(2,\mathbb{Z})$, known as Maaß waveforms"*. Damour-Henneaux-
Nicolai's $E_{10}$ is the $\mathcal{H}^9$ billiard of *eleven-dimensional* supergravity — a
different rung. Boyle-Mygdalas's Lorentzian quasicrystal is built on $II_{9,1} = E_{10}$,
i.e. on DHN's rung, not on Hartnoll-Yang's. And our substrate is $E_8$. Four objects, three
rungs, and the only thing shared across them is the *shape of the local Euler factor* — not
the billiard, not the lattice, not the automorphic forms. Merging Hartnoll's $\mathcal{H}^2$
with Boyle's $E_{10}$ because both are called "the BKL billiard" is an error we have made in
correspondence and should not repeat here.

**One cell we cannot source.** The table's root-system entry $A_1 \oplus A_1$ for the 4D rung
does not appear in either source; DCHY name the domain ($\mathcal{H}^2$, half the
$PSL(2,\mathbb{Z})$ domain) but not that root system. It should be treated as unsourced until
a citation is supplied, or replaced by the domain itself. *[open]*

**What our object supplies at the octonion end — and it is the load-bearing point.** DCHY close
their introduction by naming their own open problem: *"Our eventual objective is to develop a
primon gas description of the Maaß waveforms for eleven dimensional supergravity. The theory of
modular invariance over the octonians $\mathbb{O}$ remains to be fully developed."* The
octonion rung is where our substrate lives (§4.1: Hurwitz forces $d = 8$; §8: $G_2 =
\operatorname{Aut}(\mathbb{O})$), and the framework reaches the same class of object from the
other direction.

The comparison is exact at the level of the local factor and asymmetric in its status. Their
local Euler factor is
$$L_k^{(p)}(s) = \left(1 - c_p^k p^{-s} + p^{-2s}\right)^{-1}, \qquad c_p^k = 2\cos\theta_p^k,$$
and ours, from the Ihara zeta of the level-167 graph, is
$$\left(1 - a_f(q)\,u + q u^2\right)^{-1}, \qquad u = q^{-s}.$$
Under the substitution $v = \sqrt{q}\,u$ with $c = a/\sqrt q$ these are the *same polynomial*,
so $|u| = 1/\sqrt q$ — our Ramanujan circle — is their critical line $\mathrm{Re}(s) = 1/2$
*[computation, verified symbolically]*. But the two sides stand on different ground:

| | Hartnoll-Yang / DCHY | this framework |
|---|---|---|
| forms | Maaß, weight $0$, level $1$, **non-holomorphic** | weight $2$, level $167$, **holomorphic** |
| coefficients | *"not (generically) integer or rational numbers"*; angles *"believed to be essentially random"* | exact algebraic integers in $\mathbb{Q}(\sqrt5)$: $a_2$ with minimal polynomial $T^2+T-1$, $a_5 = -1$, $a_{11} = 0$, $a_{19} = 2\sqrt5$ |
| the bound $\lvert c_p\rvert \le 2$ | **assumed** — *"we assume the Ramanujan conjecture"* (their eq. 12) | $\lvert a_q\rvert \le 2\sqrt q$ — **Deligne's theorem** (1974) |
| Sato-Tate | conjectured | not needed; the spectrum is a finite algebraic set |

*[quotations from the sources; the coefficient values are computations, receipts
`11_qm_brandt_arithmetic/sage/67`, `68`]*

**So what.** Three consequences follow, and they are the reason this comparison is worth
making rather than admiring. *First*, every statement in this framework that rests on the
Ramanujan bound is theorem-grade where the corresponding statement in the billiard programme
is conditional. That includes the curvature cap of §4.6: reading curvature as the spectral gap
$3 - \lambda$, Deligne bounds it by $3 + 2\sqrt2$ at **every** level of the tower
(measured $4.618, 5.618, 5.511, 5.549, 5.629, 5.571, 5.601$ at $p = 23, \ldots, 349$, with the
bound independent of dimension), so unbounded BKL-type curvature oscillation has no
representation on the object at all. On the Maaß side the same control is an assumption.
*Second*, the coefficients here are computable exactly rather than statistically: where the
billiard programme has angles that are "believed to be essentially random" and appeals to
Sato-Tate for their distribution, the level-167 coefficients are elements of a fixed real
quadratic field, and quantities like $a_{11} = 0$ (the matter prime transparent to the golden
sector) are exact facts rather than samples. *Third*, this is what the framework can offer at
the rung DCHY name as undeveloped: not a derivation of the octonionic modular theory, but a
finite object on which the octonion-end arithmetic is already explicit, with the Euler factor
matching theirs and the bound proved instead of assumed. *[identification for the claim that
these are the same programme's two ends; theorem and computation for the individual entries]*

**What this does not give.** It does not supply the octonionic modular invariance DCHY are
after, does not derive their $\mathcal{H}^9$ billiard, and produces none of their dynamics. And
it leaves the framework's own $\mathcal{H}^5$ rung — stage 3, the 3D FCC at the ramified prime
$5$, marked "predicted" in the table above — only partly built. **Correction (2026-09-04):** an
earlier version of this paragraph said no one had constructed the quaternionic ($\mathcal{H}^5$,
7d) billiard. That is wrong at the level of the group and the domain. Feingold-Kleinschmidt-
Nicolai 2009 [0805.3018, Table 1] construct the even Weyl group of $A_4^{++}$, the 7d pure-gravity
billiard, as $\mathrm{PSL}_2(\mathbb{I})$ over the **icosians** with field $\mathbb{Q}(\sqrt5)$,
and the other rank-6 hyperbolics over the Hurwitz integers; the Galois involution
$\sqrt5 \to -\sqrt5$ is written into their matrix action as an outer automorphism (their
5.64–5.65), and their own $E_8$ realisation (§5.9) is the two-shell golden fold of §4.5.2c
(receipt `11_qm_brandt_arithmetic/sage/84_seam_numerics.sage` §2: $120$ roots of norm $1$,
$120$ of norm $\tau^2$). What remains undone is the **quantum** billiard on that rung — the
Wheeler-DeWitt eigenmodes, the $L$-functions and the primon gas on
$\mathcal{H}^5/\mathrm{PSL}_2(\mathbb{I})$ — which De Clerck-Hartnoll-Yang name as their next
step. So the reading of the jitterbug collapse as "BKL decrystallisation" (§4.5.10) is a
reading against a rung whose arithmetic exists, is golden, and whose dynamics does not yet
exist in the literature. It should not be attached to Hartnoll's $\mathcal{H}^2$ or to DHN's
$\mathcal{H}^9$, both of which are different theories in different dimensions. The full
account is in the seam subsection under §4.1.3b ("The seam: one trace formula, four terms,
three programmes"), item (viii). *[open]* for the quantum rung; *[theorem]* for FKN.

**167 is inert in BOTH Eisenstein and Gaussian integers.** $167 \equiv 2 \pmod{3}$ makes
it inert in $\mathbb{Z}[\omega]$ (Eisenstein); $167 \equiv 3 \pmod{4}$ makes it inert in
$\mathbb{Z}[i]$ (Gaussian). The Bianchi level $(167)$ in each ring has norm $167^2 =
27889$, giving a 3-dimensional hyperbolic manifold $\Gamma_0((167)) \backslash
\mathcal{H}^3$ of finite volume. The vacuum prime transfers cleanly to BOTH Stage-2
Bianchi settings. *[computation]*

**The volume identity.** $\operatorname{Vol}(\mathcal{H}^3 / \mathrm{PSL}(2,
\mathbb{Z}[\omega])) = \mathrm{Cl}_2(\pi/3)/6 \approx 0.16916$, where $\mathrm{Cl}_2$ is
the Clausen dilogarithm and $\mathrm{Cl}_2(\pi/3) \approx 1.01494$ is **Gieseking's
constant** — the volume of the regular ideal hyperbolic tetrahedron. The Clausen argument
$\pi/3 = 60°$ IS the Eisenstein / $A_2$ pairwise angle that the framework already uses
(the $120°$ contact angle's supplement). So the Stage-2 hyperbolic volume is the Clausen
dilogarithm evaluated at **the framework's own geometric invariant**. The Gaussian case
gives $\operatorname{Vol} = G/3 = \mathrm{Cl}_2(\pi/2)/3 \approx 0.3053$ (Catalan's
constant). Both Stage-2 volumes are Clausen at $\pi / (\text{ramified prime})$, divided by a
small integer. An earlier sub-conjecture $\operatorname{Vol} = \pi^2/(Z_A Z_B) = \pi^2/72$
was falsified (23% off; the L-value parity was wrong) — the Clausen form is the correct,
and arguably more structural, identity. *[computation]*

**The E₁₀ convergence at Stage 4.** Boyle-Mygdalas's spatial lift
$E_8 \hookrightarrow \mathbb{II}_{9,1}$ and the Bianchi ladder's octonionic endpoint
$\mathcal{H}^9$ converge on the **same** Kac-Moody algebra $E_{10}$ — proved by
Damour-Henneaux-Nicolai (2002) as the hidden symmetry of 11D supergravity
[@damour2002]. Two independent constructions (spatial embedding, superspace billiard)
meet at the same mathematical object. The framework sits at Stage 3, one rung below the
string-theory cap. Whether Stage 4 is physically realized by the framework or is only
the mathematical completion of the ladder remains open.
**Open problem.** *[identification]*

**Two complementary lifts.** The framework now has two dimensional-lift threads from $E_8$:

1. **Boyle-Mygdalas** (spatial): $E_8 \hookrightarrow \mathbb{II}_{9,1}$, cut-and-project
   to $(3+1)$D Lorentzian quasicrystal. Produces spacetime by irrational projection.
2. **Bianchi / DCHY** (superspace): Stages $\{1, 2, 3\} \leftrightarrow \mathcal{H}^{2,
   3, 5}$ BKL billiards over $\mathbb{R}, \mathbb{C}, \mathbb{H}$. Produces cosmological
   billiard dynamics per spatial point.

These are NOT the same construction — one is spatial, the other is superspace — but they
agree at $E_8$ (both start there) and converge at $E_{10}$ (Stage 4 = both endpoints). The
framework's 3D FCC crystal is the physical realization at Stage 3; the two lifts are the
two directions from which the framework's 3D physics can be *extended*, and the fact that
they meet at $E_{10}$ is independent evidence that $E_8 \to E_{10}$ is the natural
extension of the substrate. *[identification]*

**The Manin-Marcolli modular-curve cosmology.** An independent convergence from algebraic
geometry: Manin and Marcolli [@maninmarcolli2014] model the Big Bang kinematics via the
algebraic-geometric blowup of a point, with the chaotic Mixmaster (Bianchi IX) dynamics
encoded as geodesic flow on the modular curve $\mathrm{PSL}(2,\mathbb{Z})\backslash\mathbb{H}$
— continued fractions = BKL bounces = modular geodesics. Their subsequent work
[@fanfathizadehmarcolli2015] proves that the Seeley-de Witt coefficients of the spectral
action for Bianchi IX gravitational instantons are **vector-valued modular forms of weight 2**,
with each coefficient landing in a 1-dimensional space of cusp forms after multiplication by
the cusp form $\Delta$ of weight $12 = Z_A$. The framework's Brandt eigenvalues at level 167
ARE weight-2 modular forms on $\Gamma_0(167)$ via Jacquet-Langlands (Chapter 5 §5.5.5): the
same weight-2 modular forms appear in both programs as the fundamental spectral data — one
from the continuous heat kernel on Bianchi IX, the other from the discrete Hecke operator on
the supersingular graph. The modular-curve geodesic flow that encodes Manin-Marcolli's
Mixmaster is the same modular-curve structure the framework's prime-spacing rotation and comma
discrepancy ride (Chapter 14). *[identification]* for the convergence; *[theorem]* for the
Manin-Marcolli and Fan-Fathizadeh-Marcolli results (peer-reviewed, SIGMA 2014 and 2015).

### 4.5.6 The Boyle-Turok CPT-symmetric program — the Atkin-Lehner involution as the black mirror {#sec:boyle-turok-cpt}

The Boyle-Turok program — spanning the CPT-symmetric universe (Boyle-Finn-Turok 2018
[@boyle2018]), the gravitational fixed point (Boyle-Turok-Vaibhav 2025 [@btv2025]), the
CPT-symmetric Kähler-Dirac fermions (Boyle-Deng 2025 [@boyledeng2025]), the Lorentzian
quasicrystal (Boyle-Mygdalas 2026 [@boyle2026], §4.5.4), the free boundary condition
(Tzanavaris-Boyle-Turok 2026 [@tzanavarisboyleturok2026]), and the Krein-space ("perfect
square") quantization of four-derivative quantum gravity (Bateman-Turok; Holdom 2023-24) —
converges with the framework on a structural identification that sharpens each:

**The Atkin-Lehner involution $W_{167}$ IS the CPT mirror.**

Boyle-Turok's "black mirror" construction replaces the black-hole interior with a CPT-reflected
copy of the exterior — two copies of the spacetime glued at the horizon, no interior, the
horizon as a mirror that connects each point to its own CPT image. The involution $W$ satisfies
$W^2 = I$ and commutes with the time-evolution operator. The framework's Atkin-Lehner involution
$W_{167}$ on the Brandt module at level 167 has precisely these properties: $W_{167}^2 = I$
(verified, `lean/Framework/Brandt/CrossLevelAtkinLehner.lean`), and $[W_{167}, T_q] = 0$ for
every Hecke operator (Eichler 1955 — the Hecke algebra is commutative). The 15-dimensional
Brandt module decomposes under $W_{167}$ as

$$15 = \underbrace{13}_{W = +1,\;\text{time-symmetric}} + \underbrace{2}_{W = -1,\;\text{time-antisymmetric}}$$

The $W = +1$ sector ($N_+ = 13 = F_7$, the Fibonacci-7) contains the 13 modes that do not
distinguish forward from backward — the "exterior" in Boyle-Turok's language, the
self-symmetric physics. The $W = -1$ sector ($N_- = 2 = \sigma_1^{(b)}$) is exactly the
**golden eigenvalue pair** $\{1/\varphi, -\varphi\}$ — the roots of $T^2 + T - 1$, the
orbit-a sector of §5.3.3. **The arrow of time lives in these 2 modes** — the only part of the
Brandt spectrum that flips under $W$. The "mirror surface" where the CPT identification happens
is the golden sector itself: the two modes that carry chirality, the quasicrystal inflation, and
the lepton mass tower.

**Convention (verified, Sage `45_turok_krein_anomaly_tests.sage`; reconciles §5.3.7 and §5.5.7).**
The "$W = \pm1$" labels in the $13 + 2$ split are the level-prime Hecke / **root-number** sign
$U_{167} = a_{167} = \varepsilon$ — the *same* involution as §5.5.7's $U_p$, whose
$(N_+, N_-) = (13, 2)$ table this is — *not* the bare Atkin-Lehner eigenvalue $w_{167}$ that a
direct `atkin_lehner_operator` returns; the two differ by the weight-2 sign $\varepsilon =
-w_{167}$ (Atkin-Lehner-Li: $a_p = -w_p$ for $p \| N$). Computed on the two newform orbits and the
Eisenstein at level 167: the golden orbit ($\mathbb{Q}(\sqrt5)$, $a_2$ a root of $T^2 + T - 1$)
has $U_{167} = a_{167} = -1$ ($w_{167} = +1$, $\varepsilon = -1$); the wild orbit-b (degree 12)
*and the Eisenstein* both have $U_{167} = +1$ ($w_{167} = -1$ on orbit-b). So the $U_p/\varepsilon$
convention gives $N_+ = 13$ (Eisenstein $\oplus$ orbit-b), $N_- = 2$ (orbit-a) — the split used
here and in §5.5.7 — while the bare Atkin-Lehner gives $15 = 2_{\,w=+1} + 13_{\,w=-1}$ (orbit-a
*alone* vs. Eisenstein $\oplus$ orbit-b), with orbit-a as the $w = +1$ cotangent space of
$X_0^+(167)$, $\dim = g(X_0^+(167)) = 2$ (§5.3.7). Either way orbit-a is the 2-dimensional
chirality carrier; only the sign label flips, exactly as §5.5.7's `atkin-lehner-sign-convention`
note records. *[computation]*

**Four specific convergences with the Boyle-Turok program:**

1. **The BTV fixed point (Boyle-Turok-Vaibhav 2025).** The gravitational fixed point requires
   $n_1 = 12$ gauge bosons, $n_{1/2} = 48$ Weyl spinors, $n_0' = 36$ Fradkin-Tseytlin scalars,
   $n_0 = 0$ fundamental scalars. The framework derives all four: $n_1 = Z_A = 12$ (the Ricci
   flow 12-vertex cuboctahedral core, §4.6.6); $n_{1/2} = 48 = 3 \times 16$ (three shed vertices
   $\times$ 16 $E_8$ roots per curve type, the $240 = 15 \times 16$ partition of §4.1.8b);
   $n_0' = 36 = 42 - 6$ (the oriented Brandt module dimension 42 minus the $Z_B = 6$ interface
   modes, §5.5.6); $n_0 = 0$ (the Higgs is a lattice condensate, not a propagating scalar). The
   BTV fixed point is the Ricci flow's IR limit on $B_2(167)$. *[computation]* for the individual
   counts; *[identification]* for the "BTV fixed point = Ricci flow IR."

   The counts are over-determined by their *ratios*. The three anomaly coefficients of
   Boyle-Turok-Vaibhav (slide-level: vacuum energy $\propto 2n_A - 2n_F + n_{s,1} + 2n_{s,0}$;
   Euler $\propto 62n_A + \tfrac{11}{2}n_F + n_{s,1} - 28n_{s,0}$; Weyl$^2 \propto 12n_A + 3n_F +
   n_{s,1} - 8n_{s,0}$) define a $3 \times 4$ system whose nullspace is **one-dimensional**, with
   ray exactly
   $$(n_A : n_F : n_{s,1} : n_{s,0}) = (1 : \sigma_1 : 0 : n_c) = (1 : 4 : 0 : 3),$$
   so $n_F = \sigma_1 \cdot Z_A = 48$ and $n_{s,0} = n_c \cdot Z_A = 36$ — the two non-trivial
   multipliers are the framework's **Pythagorean legs** $(\sigma_1, n_c) = (4, 3)$ of §4.3.5,
   and all three anomalies vanish at $(n_A, n_F, n_{s,1}, n_{s,0}) = (12, 48, 0, 36)$ (verified,
   Sage `45_turok_krein_anomaly_tests.sage`). The forced $n_{s,1} = 0$ — *no fundamental
   dimension-one (two-derivative) scalar* — is Boyle-Turok-Vaibhav's statement that **the Higgs
   is composite**, which is the framework's $n_0 = 0$ read from the other side: the Higgs is the
   cuboctahedral lattice condensate of §4.3.3, not a propagating field. Two independent routes —
   anomaly cancellation and lattice condensation — to a Standard Model with no fundamental scalar.
   *[computation]* for the nullspace and the vanishing; *[identification]* for
   $(4,3) = (\sigma_1, n_c)$ and the composite-Higgs convergence.

2. **The free boundary condition (Tzanavaris-Boyle-Turok 2026).** Their free boundary condition
   excludes Kasner/BKL spacetimes but admits conformally regular ones. The framework's Ramanujan
   spectral gap $\Delta(q) = (\sqrt{q} - 1)^2 > 0$ at every Hecke frequency (a corollary of
   Deligne 1974, proved) is the arithmetic analogue: the supersingular isogeny graph is Ramanujan,
   so its dynamics cannot reach the singular (BKL) regime. The spectral gap prevents the
   Mixmaster chaos from condensing, just as the free boundary condition excludes Kasner-like
   initial data. Both enforce regularity — one from the boundary-condition side, the other from
   the spectral-gap side. *[theorem]* for the Ramanujan gap; *[identification]* for the
   free-boundary parallel.

3. **The CPT-symmetric Kähler-Dirac fermions (Boyle-Deng 2025).** Their "two-sheeted spacetime"
   with $PT$ symmetry or $i \leftrightarrow -i$ matches the Atkin-Lehner $W = \pm 1$
   decomposition: the $W = +1$ sheet is the time-symmetric exterior, the $W = -1$ sheet is the
   CPT-reflected copy. The Kähler-Dirac construction resolves the fermion doubling problem on the
   lattice — exactly the problem the framework's discrete Brandt operator must solve to describe
   fermions on the supersingular graph. The KD "reality condition" (forcing every particle on one
   sheet to be accompanied by a mirror anti-particle on the other) is the Fricke involution
   $\varepsilon_{\text{Fricke}} = -W$ acting on the cuspidal newforms — the root-number pairing
   $\varepsilon = +1$ (orbit-b, matter) and $\varepsilon = -1$ (orbit-a, chirality carrier).
   *[identification]*

4. **The Krein-space quantization (Bateman-Turok; Holdom 2023-24) IS the $B_2(167)$ metric.**
   The same Boyle-Turok line of work quantizes a four-derivative "perfect square" field
   $S = -\tfrac12\int d^4x\,(\Box\phi + \lambda(\partial\phi)^2)^2$ — whose free limit
   $(\Box\phi)^2$ has the exactly scale-invariant $1/k^3$ spectrum of the cosmological
   perturbations, the **dimension-zero scalar** (Boyle-Turok arXiv:2110.06258; the $n_{s,0}$ of
   point 1). It has negative-norm states, and is made causal and unitary by promoting the Hilbert
   space to a **Krein space**: split into positive- and negative-norm subspaces by a Krein
   operator $\kappa$ with $\kappa^2 = 1$, with a $\kappa$-symmetric Born rule $p_{f\leftarrow i} =
   \operatorname{tr}(S^\dagger \mathbb{P}_f S \mathbb{P}_i)$ satisfying $0 \le p \le 1$,
   $\sum_f p = 1$. The framework's $B_2(167)$ is exactly such a Krein space (Sage
   `45_turok_krein_anomaly_tests.sage`): its 15 eigenvalues are all real, with signature
   $(n_+, n_-) = (8, 7) = (\operatorname{rank}(E_8),\, b)$, index $n_+ - n_- = 1$, and
   $n_+ \cdot n_- = 56 = \dim(E_7\,\text{fund})$. The Krein operator is
   $\kappa = \operatorname{sign}(B_2(167))$ (verified $\kappa^2 = I$ to $10^{-15}$,
   $\operatorname{tr}\kappa = 1 = n_+ - n_-$), and $B_2(167)$ is self-adjoint with respect to the
   **positive-definite Brandt weight form** $D = \operatorname{diag}(w_i)$, $w_i = \tfrac12
   |\mathrm{Aut}|$ ($B D = D B^\top$, the conjugate $D^{-1/2} B D^{1/2}$ exactly symmetric): the
   Hilbert structure is the weight pairing, the Krein indefiniteness is carried entirely by
   $\operatorname{sign}(B)$ — precisely Turok's Hilbert-to-Krein promotion, realized on the
   supersingular graph. And the **arrow of time straddles the Krein boundary**: the
   $\varepsilon = -1$ (CPT-antisymmetric) sector is the golden pair $\{1/\varphi, -\varphi\}$,
   whose two members carry *opposite* Krein norm — $1/\varphi > 0$ (positive-norm),
   $-\varphi < 0$ (negative-norm). The one mode-pair that flips under CPT is the one that crosses
   the positive/negative-norm divide, and Turok's "hidden ghost parity" $\kappa$ on this pair is
   the Galois conjugation $\sqrt5 \to -\sqrt5$ swapping $1/\varphi \leftrightarrow -\varphi$
   (§4.5.2c). *[computation]* for the signature, $\kappa^2 = I$, the weight self-adjointness, and
   the straddle; *[identification]* for "$\kappa = \operatorname{sign}(B_2(167))$ is Turok's Krein
   operator" and the ghost-parity reading. The framework's longstanding reading "Krein
   $(8^+, 7^-)$ IS the metric signature" is thus the *same* Krein structure that makes Turok's
   four-derivative quantum gravity unitary — the negative-norm sector is not discarded but
   carried, the discrete analogue of circumventing the Ostrogradsky instability "by
   reinterpreting it."

5. **The perfect-square operator is $H^2$, and the Higgs is composite (Sage
   `46_perfect_square_H2_dim0_scalar.sage`).** Turok's dimension-zero scalar (point 4) is the
   *four-derivative* field $(\Box\phi)^2$ (the scale-invariant $1/k^3$ "dipole ghost"); the
   framework's $H = 3I - B_2(167)$ is the *two-derivative* graph Laplacian (§5.5.6, phonon
   $\omega^2 = 3 - \lambda$), so the perfect-square / dim-0 operator is the squared Laplacian $H^2$.
   Tested directly:
   - **The photon is the unique zero mode of $H^2$** ($H\mathbf{1} = 0$, $\dim\ker H^2 = 1$) — the
     dim-0 scalar's vacuum, and the massless **Goldstone** of §5.5.8's broken-closure $U(1)$.
   - **The sector energies are framework integers.** The two-derivative energies $\sum(3-\lambda)$
     split as $\{0,\ b,\ \sigma_3\} = \{0, 7, 34\}$ over (photon, orbit-a, orbit-b), summing to
     $\operatorname{Tr} H = 41 = \sigma_1^2 + S^2$; the four-derivative (perfect-square) energies
     $\sum(3-\lambda)^2$ split as $\{0,\ n_c^3,\ 2{\cdot}67\} = \{0, 27, 134\}$, summing to
     $\operatorname{Tr} H^2 = 161 = b\cdot H(263)$. **The golden orbit-a sector — the
     scale-inflation carrier, the natural dim-0 candidate — has perfect-square energy
     $\sum(3-\lambda)^2 = n_c^3 = 27 = |\det B_2(167)|$**: the Brandt determinant IS the golden
     sector's $(\Box\phi)^2$ energy, while its two-derivative energy is the frustration $b = 7 =
     144 - \alpha^{-1}$.
   - **Across the four forces (Sage `47_four_force_perfect_square.sage`).** Extending $H_q = (q+1)I
     - B_q$ to $q \in \{2, 3, 5, 7\}$, the golden orbit-a **two-derivative** energies
     $\sum((q+1) - \lambda)$ are $\{7, 9, 14, 21\} = \{b,\ n_c^2,\ \dim G_2,\ n_c\,b\}$ — four
     forced framework constants (the matter-sector products of $\{n_c, b\}$); the totals
     $\operatorname{Tr} H_q = \{41, 54, 82, 106\}$ include the proton-backbone factor $Q_b'(1) = 54$
     at YM and $\operatorname{Tr} H_q^2 = \{161, 264, 580, 928\}$ the gauge product
     $\operatorname{rank}(E_8)\,n_c\,\beta_0 = 264$ at YM. The orbit-a **four-derivative**
     (perfect-square) energies are clean only at the two forces nearest the golden fold: $\{27, 43,
     98, 223\}$ gives $n_c^3$ at $q=2$ and $2b^2$ at $q=5$, but primes $43, 223$ at $q = 3, 7$ — and
     the $q = 2$ identity $\text{(orbit-a 4-energy)} = |\det B|$ does **not** generalize
     ($|\det B_q| = \{27, 364, 55296, 62280\}$; the $27$ is the $n_c^3$ coincidence). So the
     perfect-square *operator* and its golden two-derivative spectrum extend cleanly to all four
     forces, while the four-derivative energy lands on a framework constant only at EM and weak. This
     is registered honestly, not forced. *[computation]*
   - **Scale-invariance from the conformal rotation $+$ a Wick rotation, not the bare graph.** Turok's
     free dim-0 scalar needs a homogeneous, scale-invariant ($1/k^3$) propagator. The framework's bare
     $(\Box\phi)^2$ Green's function $(H_q^2)^+$ is *not* flat — and not for any single force: the
     relative diagonal spread is $\{3.1,\ 2.1,\ 1.2,\ 1.2\}$ at $q = \{2, 3, 5, 7\}$ (EM/YM/weak/gravity),
     because $B_q(167)$ is not vertex-transitive (the two CM defect cells $j = 0, 1728$). **The bare
     arithmetic is not scale-invariant by itself** — that much is computed. The conformal
     Elser-Sloane rotation $R$ ($R R^\top = (5 + \sqrt5)\,I_4$ exactly, §4.5.2b — a conformal map
     preserves scale), together with a Wick rotation (§4.5.2c), sends all 240 $E_8$ roots onto exactly
     *two* norms — $\sigma_1 = 4$ (120 roots) and $\sigma_1\varphi^2$ (120 roots) — with every one of
     the 15 curves contributing $8 + 8 = \operatorname{rank}(E_8) + \operatorname{rank}(E_8)$
     (§4.5.2b's democratic per-node split). *[computation]* for the conformality and the $120 + 120$
     split.

     **Why exactly *two* shells — the two Viazovska packings.** The two-shell count is not an artifact
     of the rotation matrix: it is forced by the fact that $d = 8$ ($E_8$, Viazovska 2016) and $d = 24$
     (Leech, Cohn-Kumar-Miller-Radchenko-Viazovska 2017) are the **only two dimensions above $3$ where
     optimal sphere packing is proven** — the two magic-function dimensions. The golden fold $E_8 \to
     H_4 \oplus \varphi H_4$ encodes the $d = 8 \leftrightarrow d = 24$ relationship inside one $E_8$
     via $\varphi$, and the cascade of §4.4 (and the RH/YM proof papers, Chapters 15–16) runs
     $\mathrm{Leech}^{(24)} \to E_8^{(8)} \to \text{600-cell}^{(4)} \to \text{cuboctahedron}^{(3)}$. So Shell 1 (rational,
     Euclidean) reads as the $E_8$ / $d = 8$ / EM-crystal sector and Shell 2 (golden, Lorentzian) as
     the Leech / $d = 24$ / gravity sector (consistent with "gravity is the cross-shell coupling",
     §4.5.2c). The shell counts are *nested*, not competing: the binary fold ($\mathbf{2}$, the
     Viazovska pair) is fundamental; $1 + 2 + 4 + 8 = 15$ is the cascade fold-counting (one shell per
     supersingular curve, §4.5.2b); $15 = Z_A + n_c = 12 + 3$ is the Ricci-flow surgery (the $d = 3$
     FCC shadow, §4.6.6); and $Z_A = 12$ is the cuboctahedron kissing shadow at $d = 3$. The qubit /
     binary structure of the whole framework ($q = 2$, the flip, $2\sqrt q$) traces back to there being
     exactly *two* optimal packings. *[theorem]* that exactly two optimal packings exist above $d = 3$
     (Viazovska; CKMRV); *[identification]* for "Shell 1 $\leftrightarrow d = 8$, Shell 2
     $\leftrightarrow d = 24$" (the shells arise from one $E_8$ via the fold, so the dimension-labelling
     is a reading, not a literal $d = 24$ projection).

     **The flattening — proven (2026-06-29).** The two shells are *not* flat individually — that is
     the point. The conformal rotation $R$ sends each $E_8$ root to one of two shell norms $|R r|^2
     \in \{\sigma_1,\ \sigma_1\varphi^2\} = \{4,\ 6 + 2\sqrt5\}$ (golden-valued, in
     $\mathbb{Z}[\sqrt5]$); the Wick rotation is the **Galois conjugation** $\sqrt5 \to -\sqrt5$
     (§4.5.2b derivation chain step 3; §11.6.4), giving the conjugate projection $\bar R$ with
     $|\bar R r|^2 \in \{4,\ 6 - 2\sqrt5\}$ — also two shells. Neither is flat. But the **field norm**
     — the rotation times its Wick conjugate — is
     $$|R r|^2 \cdot |\bar R r|^2 \;=\; \mathrm{Norm}_{\mathbb{Q}(\sqrt5)/\mathbb{Q}}\!\big(|R r|^2\big)
     \;=\; 16 \;=\; \sigma_1^2 \qquad \textbf{exactly, for every one of the 240 } E_8\textbf{ roots.}$$
     Verified in exact $\overline{\mathbb{Q}}$ arithmetic (Sage `51_rotation_wick_flatten.sage`,
     independently re-checked in `52_rotation_wick_verify.sage`): $\min = \max = 16$, $0$ of $240$
     roots differ; by hand on $e_0 + e_1 \mapsto R(e_0{+}e_1) = (\varphi^2, \varphi, 1, 0)$,
     $|R r|^2 = 4\varphi^2 = 6 + 2\sqrt5$, and $(6+2\sqrt5)(6-2\sqrt5) = 36 - 20 = 16$. **The rotation
     alone is two shells; the Wick alone is two shells; the two together are flat** — the Galois norm
     collapses the golden two-shell structure to the single rational integer $\sigma_1^2 = 16$, the
     same $16 = 2^{\sigma_1}$ that is the microstate count per supersingular curve (§4.1.8b).
     *[theorem]* (Galois-norm identity, exact on all 240 roots). The Moxness $H_4$-folding block
     $\Pi$ of Schmidt, Irwin, and Urakhchina (2026) [@schmidt2026] is an **independent external
     realization of this conjugate fold $\bar R$**: on the same 240 roots $\Pi$ is conformal with
     $\Pi\,\Pi^\top = (5 - \sqrt5)\,I_4$ and lands the shell pair $\{4,\ 6 - 2\sqrt5\}$ at ratio
     $\varphi^2$ — the Galois image of $R$'s $\{4,\ 6 + 2\sqrt5\}$ — reproducing this same
     field-norm collapse to $16 = \sigma_1^2$ (Sage `56_moxness_fold_vs_elser_sloane_R.sage`;
     §4.5.2b). *[computation]*

     **The dim-0 physics label — forced by CPT/Galois invariance (2026-06-30).** The field norm is
     not an arbitrary choice of "which $k$": it is the *only observable*. The Wick projection $\bar R$
     is **exactly the Galois automorphism** $\sigma : \sqrt5 \to -\sqrt5$ acting on the momentum —
     $|\bar R r|^2 = \sigma(|R r|^2)$ for *all* 240 roots (Sage `53_dim0_galois_invariant_observable.sage`,
     exact in the number field $\mathbb{Q}(\sqrt5)$) — so the field norm IS the algebraic norm
     $\mathrm{Norm}_{\mathbb{Q}(\sqrt5)/\mathbb{Q}}(|R r|^2) = 16 \in \mathbb{Q}$. *[theorem]*. Now the
     physics: in the framework the Galois map $\sqrt5 \to -\sqrt5$ IS the Wick rotation IS
     matter$\leftrightarrow$antimatter / $\mathcal{CPT}$ (§4.5.2b derivation step 3; §11.4.3), so **any
     observable must be $\mathcal{CPT}$/Galois-invariant — it must lie in the fixed field
     $\mathbb{Q}$.** The Shell-2 momentum $|R r|^2 = 6 + 2\sqrt5$ is golden (degree 2 over $\mathbb{Q}$,
     on 120 of the 240 roots) — it is *not* rational, so it **cannot be the measured momentum**; its
     only Galois-invariant form is the field norm. The physical dim-0 momentum$^2$ is therefore
     *forced* to be the field norm $= 16$, and the dim-0 $(\Box\phi)^2$ propagator
     $1/(\text{field norm})^2 = 1/256$ is flat — scale-invariant, $n_s \approx 1$.
     *[identification, principled]* — it invokes one physics principle (observables are
     $\mathcal{CPT}$-invariant), not an arbitrary choice. The **one premise** that remains, named
     honestly: that the rotated $E_8$ roots *are* the dim-0 momentum modes (the framework's
     $E_8$-as-momentum setup, §4.4) — assumed here, not proved. (The earlier position-space test — the
     $(H_q^2)^+$ vertex diagonal, Sage 48/50, broadly inhomogeneous — was the *wrong* object:
     scale-invariance is not positional; it lives in the $\mathcal{CPT}$-invariant field norm, where it
     is exact.)

   This gives the composite Higgs of point 1 its **mechanism**. Turok's $n_{s,1} = 0$ (no
   fundamental two-derivative scalar) is, on the framework side, the Higgs as the emergent *radial*
   mode of §5.5.8's closure Landau functional $F(\delta) = -\tfrac{a}{2}|\delta|^2 +
   \tfrac{b}{4}|\delta|^4$: the photon is the massless Goldstone (the flat $\chi$ direction round
   the brim), the lepton the massive radial mode, the Higgs VEV the cuboctahedral jitterbug saddle
   $t = 1$ (§4.3.3). Four readings — anomaly cancellation ($n_{s,1} = 0$, point 1), Landau radial
   mode (§5.5.8), lattice condensate ($n_0 = 0$, point 1), jitterbug saddle (§4.3.3) — one composite
   Higgs with no fundamental scalar. (The $n_{s,0} = 36$ dim-0 *count* is the distinct
   oriented-module structure $42 = 1 + 28 + 13$ minus the $Z_B = 6$ interface of §5.5.6, not $H^2$
   on the 15-vertex graph.) *[computation]* for the $H^2$ spectra, sector energies, the per-force
   propagator spreads, the conformality $R R^\top = (5+\sqrt5)I_4$, and the $120 + 120$ split under
   that rotation, and the **rotation-$\times$-Wick field-norm flatness** ($|R r|^2\,|\bar R r|^2 =
   \sigma_1^2 = 16$ exactly on all 240 $E_8$ roots, Sage `51_rotation_wick_flatten.sage` /
   `52_rotation_wick_verify.sage`); *[identification]* for the perfect-square / Goldstone /
   composite-Higgs readings and the **dim-0 physics label** of that flatness (that the field norm is
   Turok's scale-invariant $k$-quantity — the one step not yet proven).

**The Ward identity ties points 4 and 5 together (Turok slide 16; Sage
`46_perfect_square_H2_dim0_scalar.sage` §5).** Turok's QG $\to$ PS $\to |\varphi|^4_4$ correspondence
is anchored by a Ward identity: *diffeomorphism invariance restricts the form of the Lagrangian in
the UV* to the single-coupling perfect-square form (slide 16, on the QG node — "single coupling,
cf. gauge theory"). The framework's Ward identity is the **row-sum conservation**
$B_2(167)\,\mathbf{1} = 3\,\mathbf{1}$ — the 3-regularity of §5.1.5, current conservation, the
constant/Eisenstein mode as the conserved photon current — and it does the same three jobs at once:
(i) it **protects the photon** as the massless zero mode of $H$ and $H^2$ (the Goldstone of point 5,
$H\mathbf{1} = 0$); (ii) combined with Gershgorin it forces $H = 3I - B_2 \succeq 0$ (every
eigenvalue $\le 3$, the self-loop diagonal $\{1, 2, 1\}$ summing to $\sigma_1 = 4$, the photon
saturating the Gershgorin bound at $\lambda = 3$) — the **positivity** that makes the Krein
quantization of point 4 unitary (the $\mathrm{deligne\_ramanujan\_psd}$ positivity, proved
Gershgorin $+$ Ward); and (iii) it **IS time** in the framework's emergent-relativity reading — the
identity-protected Eisenstein mode is the $[111]$ time axis (§4.6.2, Chapter 11). So Turok's Ward
identity (diffeo invariance $\to$ perfect-square Lagrangian) and the framework's Ward identity
(row-sum conservation $\to$ protected photon $+$ positivity $+$ time) are the same conservation law:
the principle that restricts the action to the perfect-square form, protects the massless mode, and
underwrites the Krein positivity. *[computation]* for $B\mathbf{1} = 3\mathbf{1}$ and the Gershgorin
bound; *[identification]* for the Ward-identity convergence.

**What the convergence adds.** The framework supplies what the Boyle-Turok program leaves as
free parameters: the specific level $p = 167$ (forced by Theorem 1.6.L, §5.4); the specific
matter content ($n_0' = 36 = 42 - 6$, derived from the oriented Brandt module); and the
quantitative couplings ($\alpha^{-1} = 137$ from the Banach saddle, Chapter 6). Boyle-Turok
supplies what the framework has as identification-grade: the physical mechanism for the CPT
pairing (the horizon as a free boundary); the gravitational RG framework that produces the
$\{12, 48, 36, 0\}$ as a fixed point (not just as framework integers); and the continuum
limit (the Kähler-Dirac construction on the lattice). The two programs are complementary,
not competitive: one works from the continuum with free parameters, the other from the discrete
with forced integers. *[identification]* for the structural convergence; the individual
BTV/TBT/BD results are *[theorem]* (peer-reviewed).

---

## 4.6 The arrow — gravity reduces, roots freeze in {#sec:the-arrow}

### 4.6.1 Top-down, not bottom-up

This section is the spine of the chapter. The framework's dynamical picture runs
**top-down**, not bottom-up: the 24D Leech is the *molten, uncompressed top* of the
descent (high-dimensional, free, rootless, no crystallization yet); **gravity is the
dimension-reducing force** that compresses the bulk downward, freezing roots in as
it descends.

| rung | dim | phase | what freezes |
|---|---|---|---|
| 24 | Leech | molten, free, rootless | — (the start) |
| 16 | $E_8 \times E_8$ | shear freezing in | 480 roots; EM switching on |
| **8** | **$E_8$** | rootful — *the cell* | EM-shear; $\alpha$ lives here |
| 3+1 | FCC | frozen floor | what we see |

The framework reads gravity as the **Damour bulk-viscosity** $\zeta < 0$ press on
$[111]$ — a runaway compression that drives the dimensional reduction. We sit on the
3+1 frozen floor and see the projection. *[identification]*

This is the technical content of "gravity as dimensional reduction": gravity is not
a force *on* spacetime but the *process that produces* spacetime by compressing the
higher-dimensional bulk. Chapter 12 develops the cosmological consequences (the
cosmological constant as the lowest non-zero compression mode; the elastic-modulus
duality between EM shear $\alpha$ and gravity compression).

**The world-crystal program, realized.** This reading is not new in kind — it sharpens a
lineage developed as background in Chapter 2 §\ref{sec:emergent-gravity} (Sakharov → Kleinert
→ Li → the framework's fixed FCC primon lattice). It goes back to **Sakharov's induced
gravity** [@sakharov1967], the 1967 proposal
that the Einstein-Hilbert action is not fundamental but *induced* by the quantum fluctuations
of the vacuum — gravity as a residual elastic response of the underlying medium rather than a
primitive field. **Kleinert's "world crystal"** [@kleinert1987; @kleinert2005] gave that idea a
concrete lattice form: general relativity as the *elasticity of a Planck-scale crystal*: matter
is a source of
lattice **defects** (dislocations and disclinations), and the mathematical analogy between
such defects and spacetime curvature reproduces Einstein's equations. The framework *is* a
world crystal in this sense, but with the lattice **fixed** — the FCC primon crystal of §4.3,
not a generic one: gravity is the **compression (bulk) modulus** and electromagnetism the
**shear modulus** of one substrate (the two jitterbug branches off the cuboctahedral saddle,
§4.3.3), with the quantitative compression-to-shear ratio $G/\alpha = \varphi^{-214} \cdot
137$ developed in Chapter 12 (§12.2). What the exceptional arithmetic of $B_2(167)$ adds to
Kleinert's general program is *predictivity* — the specific moduli, the discrete spectrum, the
forced integers.

A recent independent convergence is worth recording. Ledner's *synergetic lattice field
theory* [@ledner2021] builds the Standard Model's particles as **local deformations of a
universal lattice whose structural unit is Fuller's Vector Equilibrium** — which is precisely
the **cuboctahedron**, the framework's flat-spacetime jitterbug configuration (§4.3.3, the VE
at $t = 1$). That an independent program, starting from Fuller's synergetic geometry rather
than from supersingular arithmetic, lands on the same cuboctahedral lattice unit with matter
as its local deformations is the same kind of convergence anchor as the Boyle-Mygdalas
Lorentzian quasicrystal (§4.5) and the Ecker-Grumiller spacetime crystal (§4.6.4): a separate
route to the framework's substrate. *[identification]* — the world-crystal realization and the
SLFT convergence are physical readings, not derivations; the elastic-modulus values are
developed in Chapter 12 and the cuboctahedral substrate is the geometry of §4.3.

**The causal-medium convergence (Chronon Field Theory).** The most direct modern parallel is
Li's *Chronon Field Theory* [@binli2026], which derives the Lorentzian metric, the causal
structure, and the invariant speed from the coherent phase of a single timelike covector
$\Phi_\mu$ (the "Temporal Coherence Principle") — geometry emergent, not quantized, exactly the
stance of this chapter. Three of its features converge on the framework's substrate sharply
*[identification]*:

1. the invariant speed is a *constitutive property of the medium*, $c_\Phi = \sqrt{J/\lambda}$
   — the continuum form of the framework's Eisenstein eigenvalue $= c$ as a graph invariant
   (the row sum is $3$ from every vertex, so every frame sees the same walk budget; Chapter 11
   §11.6.3);
2. matter is a **stable vorticity defect** of the alignment field (a quartic-stabilized
   soliton) — the continuum form of the framework's matter-as-lattice-defect (§4.6.3), with
   the quartic stabiliser playing the role of the framework's trapping threshold;
3. — most pointedly — the **Co-Moving Concealment Principle**: the medium has a preferred local
   causal direction, yet exact Lorentz invariance survives *because every observer, clock, and
   probe co-emerges from the same medium*. This is precisely the resolution the framework's
   preferred $[111]$ spin axis (§4.6.2) requires — a substrate with a distinguished direction
   need not break Lorentz invariance, provided the observers are themselves excitations of the
   substrate.
4. the **emergence hierarchy** itself (ChFT Fig. 5): the layers run *chronon $+$ TCP $\to$
   emergent geometry (Einstein-Hilbert, $G_{\text{eff}} = (8\pi J)^{-1}$) $\to$ emergent gauge
   structure (holonomy of the transverse bundle, $F_{\mu\nu}$) $\to$ quantum mechanics (WKB
   $\to$ Hamilton-Jacobi $\to$ Schrödinger, with a *geometric* $\hbar$)* — the same arc, in the
   same order, as the framework's **substrate** (this chapter) $\to$ **operator** $B_2(167)$
   (Chapter 5) $\to$ **gauge group** (Chapter 8) $\to$ **QM-from-flips** (Chapter 11). Here
   $G_{\text{eff}} = (8\pi J)^{-1}$ is the continuum statement of the framework's "$G$ is set by
   the substrate stiffness" (Chapter 12) and the geometric $\hbar$ is the continuum form of
   "$\hbar$ = the action of one flip" (Chapter 11). ChFT's degree-of-freedom analysis further
   recovers *exactly* the two transverse-traceless graviton polarizations with no ghosts or
   extra modes — the consistency any substrate-gravity must meet (Chapter 12).

ChFT reaches this from a continuum coherence principle; the framework reaches the *same*
conclusion from the discrete Eisenstein walk budget — an independent convergence on the single
hardest objection to any preferred-frame substrate. (ChFT even finds a Navier-Stokes relaxation
of causal misalignment, echoing the framework's 24D Navier-Stokes reading of Chapter 13.)
This completes the emergent-gravity
lineage the framework sits in: Sakharov's induced gravity → Kleinert's world crystal → Li's
chronon medium → the framework's fixed FCC primon lattice, each making "spacetime is the elastic
response of a deeper medium" more specific, the framework most of all by pinning the medium to
$B_2(167)$.

**The framework is the more specific realization, not the derivative one.** This convergence runs
framework-as-stronger. Chronon Field Theory is a *continuum effective theory* with free parameters
(the stiffness $J$, vorticity $\kappa$, constraint $\lambda$) and, by its own statement, "does not
attempt a detailed derivation of specific gauge groups or matter representations [and] leaves [them]
to future work." The framework supplies exactly what ChFT defers: a *discrete* medium fixed to the
operator $B_2(167)$ with **no free parameters**, from which the gauge group (Chapter 8), the mass
spectrum (Chapter 7), and $\alpha$ (Chapter 6) follow as integer data. The value of the convergence
is therefore not that the framework leans on ChFT — it is that an *independent* effective-theory
analysis, from the continuum side, lands on the framework's qualitative substrate (emergent metric,
the CCP, a universal cone, the substrate→geometry→gauge→QM hierarchy), while the framework pins the
quantitative content from the arithmetic side. ChFT reaches the right *structure*; the framework
reaches the *numbers*. *[identification]* — a convergence, weighted accordingly.

**A shared falsifiable signature — where the framework is consistent and stronger.** ChFT's one
concrete prediction is a weak *universal-cone* vacuum dispersion $\omega^2 = c^2 k^2[1 + \alpha(\ell
k)^2]$ — the *same* cone for every channel (gravitational, electromagnetic, matter), sharply unlike
the sector-dependent cones of Lorentz-violating models — bounded by fast-radio-burst timing
($\ell \lesssim 10^{-28}$ m) and by GW170817's one-part-in-$10^{15}$ photon/graviton speed match.
The framework shares the universal-cone structure (every excitation rides the one Eisenstein cone,
Chapter 11 §11.6.3), and on this test it is comfortably consistent — and stronger than ChFT — for
two reasons.

*The fundamental scale is Planck, not hadronic.* The framework's discreteness lives at distinct
**nodes** that must not be conflated. The *fundamental* Kerr-cell pixel is **Planck-scale**
($\sim 10^{-35}$ m — the sub-Planck Kerr geometry of §4.1; Kleinert's world-crystal spacing is
likewise Planck-order), sitting some seven orders *below* ChFT's coherence bound, so the fundamental
discreteness produces no observable dispersion. The hadronic $\sim 0.66$ fm figure is **not** the
fundamental lattice spacing but a far coarser, *emergent collective* scale — plausibly a higher-order
function of the $\approx 428$-node electron-closure structure (§4.3.4, $N_e = \sigma_1 n_e = 428$),
the $E_8$/primon bound state rather than the Kerr pixel. The precise scale hierarchy — how the
Planck-scale Kerr pixels assemble up through the collective node counts to the emergent hadronic
$\sim 0.66$ fm — is identification-grade and **not yet worked out**. Three framework-internal lenses
plausibly govern it, none yet developed:

- **the double-copy doubling** (the leading candidate): the gauge/EM coupling sits at $\varphi$-depth
  $n_e = 107$ and the gravitational coupling at $2 n_e = 214$ — the Kerr-Schild *double copy*
  (gauge$^2 =$ gravity, Monteiro-O'Connell-White [@mow2014]; §4.1.9, `lean/Framework/Substrate/CellAmplitudeAnchors.lean`
  `double_copy_gravity_depth`, $2 \cdot 107 = 214$). The Planck/gravity node may therefore be the
  *double copy* of the gauge node — the gravitational scale literally "double" the gauge scale in
  $\varphi$-depth;
- **the $\approx 428$-node electron-closure** collective (§4.3.4, $N_e = \sigma_1 n_e = 428$), the
  $E_8$/primon bound state as the coarser assembly;
- a methodological parallel to **lattice QCD** (the BMW / Budapest-Marseille-Wuppertal supercomputer
  calculations), where physical hadronic scales are extracted by continuum extrapolation from a
  finite lattice spacing — the framework's nodes as the discretization.

Working out which of these — most likely the double-copy doubling — fixes the Planck-pixel $\to$
hadronic hierarchy is open.

*The dispersion-response is forced, not a free parameter.* Where ChFT carries a free coherence length
$\ell$ and a free coefficient $\alpha$, the framework's analogue is *computed*. The way the lattice
responds when one cell flips — "how the rest of the lattice feels one hop" — is exactly the
**resolvent** $\operatorname{Tr}[B(\beta I - B)^{-1}] = \sum_k \sigma_k/\beta^k$, the closed-walk
series ($\sigma_k = \operatorname{Tr} B^k$ = the perturbation reaching $k$ cells out), and these are
the *vacuum corrections* that build $\alpha^{-1}$ beyond the $137$ backbone (Chapter 6). We verify
the identity on the actual $B_2(167)$: at $\beta = 137$ both sides equal $0.031875065404$ to machine
precision — the $\alpha$ partition shift
(`experiments/sage/ch04_substrate/resolvent_is_lattice_response.sage`). The residues of $(\beta I -
B)^{-1}$ at the eigenvalues of $B_2(167)$ are how each mode answers a single flip, and they are
*forced* (det $A = -768$, `lean/Framework/Alpha/DetAForcedMatrix.lean`), not fitted. So the
framework's propagation-response and its fine-structure corrections are **one object** — the
lattice's forced response to a flip — where ChFT has a free dispersion parameter.

### 4.6.2 The $[111]$ axis carries four readings

The single dynamical property of the Kerr cells is **spin**. The bulk has a
**preferred spin** — a net chirality, a handedness to the high-dimensional rotation.
This single fact cascades into four identifications, all of which are therefore the
**same axis** $[111]$ *[identification]*:

1. **ABC stacking handedness.** The bulk's preferred spin gives the FCC its
   3-start screw a definite sense — ABC stacking, not ACB. The FCC is chiral
   because the bulk spin chose the handedness.

2. **The flow of time.** That handedness *is* the arrow of time — and is *why there
   is an arrow*. An unchiral spin oscillates forward/back without flow; the bulk's
   preferred spin breaks T-symmetry into a genuine forward direction. The arrow
   comes from the chirality, not from any coarse-graining or entropy increase.

3. **The gravity / compression axis.** The $[111]$ body diagonal is the direction
   along which gravity compresses (the Damour press of §4.6.1). Compressing $[111]$
   compresses the projected spin-flow itself — **which is why gravity bends time**.

4. **The photon mode.** The $[111]$ axis is the Eisenstein $\lambda = 3$ eigenvector
   of $B_2(167)$ (Chapter 5 §5.3.2) — the unique mode that is simultaneously the
   common Hecke eigenvector, the Perron-Frobenius top eigenvector, and the
   Kuramoto-synchronization vector. One direction, three spectral roles.

$$[111] = \text{bulk spin} = \text{ABC stacking} = \text{time's arrow} = \text{gravity}
\label{eq:111-four-readings}$$

— one axis, four readings, because they *are* the bulk preferred spin. This is the
framework's deepest unification of gravity, time, and the photon: they are three
faces of the bulk's chirality cast along the body diagonal.

### 4.6.3 Energy, mass, and the photon as defects {#sec:energy-mass-photon-defects}

The substrate's excitations are classified by their defect structure:

- **Energy = the cells flipping.** Each $\pm 1$ jitterbug flip is one quantum of
  action; the maximum flip rate is the Eisenstein eigenvalue $C = 3$ (the lattice
  light-speed). This is developed formally in Chapter 5 §5.5.4 via the Hamiltonian
  $H = 3I - B_2$.

- **The photon** is the $[111]$/Eisenstein uniform mode: phase-aligned on every
  cell, no compression load (the three colors balance), running free at $c$.
  Massless.

- **Mass = a color defect.** Break the color balance — introduce a defect in the
  color charge — and the three colors no longer cancel; a standing compression
  freezes in, and that compression *is* mass. Gravity (the medium's resistance to
  energy flow) couples to it.
  *(2026-09-05: the Ricci-flow surgery makes this concrete — the vacuum level sheds one cell of each force ring with trace
  $3 + 1$, the balanced surgery; each lepton level sheds an unbalanced subset, a colour defect of it; §4.6.7, receipt 132.)*

- **Matter as a hierarchy of defects** of increasing topological dimension: photon
  (free shear, no defect) $\to$ lepton (point defect) $\to$ quark (Miller-plane
  defect with $1/3$ winding $= \mathbb{Z}_3$ triality, confined) $\to$ proton
  (3-quark knot).

The defect-mode wave equation has been built explicitly (Chapter 11
§2): an attractive defect of strength $V$ on the 3-regular 2-isogeny graph traps a
localized bound state **iff $V > V_c = (q-1)/\sqrt{q}$, $= 1/\sqrt{2}$ at the flip $q = 2$** [formula corrected per receipt 057 + §4.6.3; the general-$q$ law coincides with $1/\sqrt{q}$ only at $q = 2$]. Below threshold $\to$ no
trap $\to$ massless (the photon). Above threshold $\to$ matter, with binding energy
$=$ mass, localized on the defect $+$ its 12 kissing neighbours (a 13-cell cluster,
$N_+ = 13$). *[theorem]* for the trapping bound (via Ramanujan/Deligne);
*[identification]* for the mass-as-color-defect reading. The threshold's value at the flip, $V_c(2) = 1/\sqrt{2}$, is the same $\sqrt{2}$ as the Koide/Hashimoto modulation and the
quantum amplitude — the single integer $q = 2$ threading the framework (Chapter 11).

**The $6\pi$ colour braid — light is what closes, mass is what doesn't.** The
mass-as-colour-defect reading sharpens into a closure mechanism that ties the photon,
confinement, and gravity together (consistent with the collective-closure
count of §4.3.4). The three colours cycle chirally around $[111]$ (the ABC stacking, §4.6.2),
each Fano colour line carrying phase $2\pi$, so a full traversal of all three is a **$6\pi$
braid**: $\sum_{c\in\{R,G,B\}} \phi_c = 3\cdot 2\pi = 6\pi \equiv 0 \pmod{2\pi}$. Whether the
braid *closes* decides the excitation *[identification]* (the geometric closure is exact; the
particle reading is the framework's):

| braid condition | cell state | particle | gravity |
|---|---|---|---|
| **balanced** ($\sum\phi_c \equiv 0$) | cuboctahedron (sprung) | **photon** ($\lambda=3$ uniform mode) | sources none locally |
| 1-colour deficit ($-2\pi/3$) | golden phase | **lepton** (point defect, $\mathbb{Z}_6 = \mathbb{Z}_3\times\mathbb{Z}_2$) | massive |
| 2-colour deficit | jitterbug-twisted | **quark** (Miller-plane defect) | confined |
| 3 fractional windings closing | near-octahedron knot | **proton** (colour-singlet knot) | massive, colour-neutral |
| full collapse | octahedron $\to$ point | black-hole singularity | — |

**The lepton's deficit closes *toroidally* — a defective photon.** The lepton row deserves a
mechanism. A colour-neutral but cell-deficient braid carries *no net colour*, so unlike a quark
it needs no partner to neutralise — instead the unclosed $6\pi$ loop **bends back on itself and
wraps into a torus**, the trapped residue (the $2\pi/143$ deficit of §4.3.4) becoming its mass.
This is the framework's reading of the long-standing "the electron is a photon with toroidal
topology" picture [@williamson1997]; and the experiments where a photon confined in a
liquid-crystal cavity acquires both a real effective mass and a polarisation-as-spin-½ with
spin-orbit coupling [@rechcinska2019]. The deepest agreement is spin-½ itself: Williamson's
electron-photon must wind **twice** ($4\pi$) before its path closes — the geometric form of
exactly the double cover the framework encodes as the central-$\mathbb{Z}$ of $B_3$ over
$\mathrm{PSL}(2,\mathbb{Z})$ (Chapter 7 §7.2.9) and spectrally as the $\sqrt q$ metaplectic cover
(Chapter 11); two independent routes to spin-½ from the same $4\pi$ closure. So the free-vs-confined
split is *one* principle, set by the defect's
*type*: **colour-neutral-but-deficient $\to$ toroidal self-closure $\to$ free massive lepton;
single-colour-deficient $\to$ net colour $\to$ confined quark.** And the $6\pi = 3\cdot 2\pi$ that
decides all of it factors as the **order-3 torsion** of the modular group ($\mathrm{PSL}(2,\mathbb{Z})
= \mathbb{Z}/2 * \mathbb{Z}/3$, the $j=0$ colour cell) times the **central-$\mathbb{Z}$ twist
quantum** of the braid group $B_3$ over $\mathrm{PSL}(2,\mathbb{Z})$ (charge/spin; Chapter 7
§7.2.9) — *whether that central twist closes over the colour torsion is the photon/matter switch*
(integer closure $\to$ photon; fractional residue $\to$ toroidal lepton or confined quark).
*[identification]*

Two consequences, both already implicit in the substrate mechanism (§4.6.1):

- **Light does not self-source gravity.** Gravity is the cell's *compression response to a
  colour-braid imbalance* (§4.6.1). A free photon's braid is exactly balanced
  ($6\pi \equiv 0$), so it exerts zero compression strain on the colour-symmetric lattice and
  sources no gravity from its own rest frame — it *follows* whatever lattice strain other
  (mass-carrying, colour-defect) sources have created, which is why light lenses in others'
  fields but does not curve spacetime locally. Its relation to gravity is *passive* (geodesic),
  not *active* (source).
- **The proton is the perfect $\mathbb{Z}_3$ confinement trap.** A single quark carries
  fractional colour winding $2\pi/3$ on one Fano line; its braid is broken, the cell cannot
  close its colour cycle around it, the compression response diverges, and the quark is
  **confined**. The proton is the unique three-quark state whose windings sum to a full
  closure, $3\cdot\tfrac{2\pi}{3} = 2\pi \equiv 0$ — colour-neutral at the aggregate yet held by
  the strongest possible trap (breaking any one internal $\mathbb{Z}_3$ coupling re-opens the
  braid and re-triggers full compression). This is why $\sim 99.5\%$ of the proton mass is
  *binding* — the trapping energy of the 3-fold closure, backbone $\sigma_3 \cdot Q_b'(1) =
  34\cdot 54 = 1836$ (Chapter 7, `lean/Framework/Brandt/MassBackbones.lean`) — not the bare
  quark masses.

The closure arithmetic is the collective-closure count of §4.3.4: the colour period $n_c = 3$
and the phase period $Z_A^2 - 1 = 143$ close together at $\operatorname{lcm}(3, 143) = 429$
(the photon), one short at $428$ (the electron). The $6\pi$ colour braid is the colour-period-$3$
factor of that same lcm — the geometric face of "light is what closes, mass is what doesn't"
(`lean/Framework/Substrate/CollectiveClosure.lean`).

### 4.6.4 Independent convergence — the critical-collapse "spacetime crystal" {#sec:ecker-grumiller-convergence}

The framework's central substrate hypothesis — *spacetime is a crystal, with a timelike
lattice vector that is the arrow of time* — has just been reached from the opposite
direction, in numerical relativity, by Ecker, Ecker, and Grumiller [@ecker2026] (*Phys.
Rev. Lett.* **136**, 191401, 2026). Constructing analytic **discrete self-similar (DSS)**
solutions of the Einstein-massless-Klein-Gordon equations in the large-$D$ expansion,
they interpret Choptuik's critical-collapse solution as *"(conformal to) a spacetime
crystal where the lattice vector $\partial_\tau$ is timelike in the region between the
centre and the self-similar horizon, spacelike beyond it, and lightlike on the
horizon."* This is an independent-construction parallel to the framework's substrate, on
four points *[identification]*:

1. **Spacetime crystal with a timelike lattice vector.** Their DSS lattice vector
   $\partial_\tau$ (timelike in the past region) is the gravitational-critical-collapse
   counterpart of the framework's $[111]$ body diagonal — the timelike lattice vector
   that *is* the arrow of time (§4.6.2). Two independent routes to "spacetime is a
   crystal and time is its timelike lattice direction."
2. **Large-$D$.** They expand in $1/D$; the framework's substrate lives at large $D$ (the
   8D cell, the $24\to16\to8$ cascade). Their Choptuik exponent $\gamma \to \tfrac12$ as
   $D \to \infty$ (a continuous-self-similar limit) sits beside the framework's
   golden/$\varphi$ self-similarity of the Elser-Sloane projection (§4.5).
3. **A Lorentz factor in the lattice data.** Their free function $\beta(\tau)$ that
   encodes the whole solution is, by their own identification, a **Lorentz factor**
   $\beta = 1/\sqrt{1 - (\partial_\tau \psi_0)^2}$ — converging with the framework's
   reading of relativity as the walk budget on the Eisenstein mode (§4.6.3, Chapter 5).
4. **The near-singularity / BKL regime.** Their object is gravitational critical collapse
   — black-hole-formation threshold, approach to a naked singularity. That is the same
   regime as the framework's "gravity reduces dimensionality" arrow (§4.6.1) and the
   Hartnoll-Yang BKL conformal primon gas that the Chapter 5 keystone (Theorem 1.6.K,
   §5.5.5) identifies with $B_2(167)$.

**Honest scope.** This is convergence, not derivation: Ecker-Ecker-Grumiller build a
*continuum* critical-collapse solution via the large-$D$ expansion, while the framework's
crystal is the *discrete* supersingular lattice $B_2(167)$. The shared structure —
spacetime crystal, timelike lattice vector, Lorentz-factor encoding, large-$D$, discrete
self-similarity near a gravitational singularity — is the same kind of independent anchor
as the Boyle-Mygdalas Lorentzian quasicrystal (§4.5) and the Hartnoll-Yang primon gas
(§5.5.5): a peer-reviewed 2026 result, built with no knowledge of the framework, that
names the gravitational critical solution a *spacetime crystal with a timelike lattice
vector*. We tested the convergence directly
(`experiments/sage/ch04_substrate/ecker_grumiller_spacetime_crystal_test.sage`): the
paper's leading-order DSS solution is symbolically self-consistent (3/3), the lattice
vector $\partial_\tau$ verifiably flips timelike → null → spacelike across the
self-similar horizon (the structural match), and the echoing-period example reproduces
($A = 15.9476$). The same test *rejects* the tempting numerical coincidences — $\gamma \to
\tfrac12$ vs the framework $\tfrac12$, the factor 3 vs $n_c$, the minimum viable dimension
$D = 49 = b^2$ / $D = 52 = \dim F_4$, $A \approx \sigma_1^2 = 16$ — as vocabulary density
(45% framework-integer density in $[45,55]$, none independently derived). We therefore
keep this as a **qualitative** convergence anchor only and add no numerical
Ecker-Grumiller "prediction." Chapter 12 develops the gravitational side (gravity as the
compression mode, the BKL decrystallization cascade) where this convergence is most
directly load-bearing.

### 4.6.5 The mode gas is a blackbody — the thermal/IR rung {#sec:blackbody-rung}

There is a thermal rung sitting *between* energy and electromagnetism, and getting its
causal order right matters. The primon-gas
thermodynamics this rung rests on — the grand-canonical ensemble, the Bose-Einstein /
Planck law, and the Julia ↔ Hartnoll-Yang convergence — is established as background in
Chapter 2 §\ref{sec:condensed-matter-vacuum}. A flip is energy; the
**statistics** of many flips is thermal; the **shear** a flip induces on the surrounding
lattice is EM; a **trapped** flip is matter. In one line:

$$\text{flip (energy)} \;\to\; \text{flip statistics (thermal/Boltzmann)} \;\to\;
\text{induced shear (EM)}; \qquad \text{trapped flip} \to \text{matter}.
\label{eq:thermal-causal-order}$$

So a flipping black hole is **intrinsically thermal** — the horizon's flip-microstates
are exactly what the Bekenstein-Hawking entropy counts (Chapter 12 §12.4.1). What makes
this more than an analogy is that the framework's thermal rung is *exact*. Picture the
vacuum as a Fock space of $H(167) = 15$ bosonic oscillator modes — the Hartnoll-Yang
primon gas (Theorem 1.6.K, Chapter 5 §5.5.5). Formally, the **same** partition function
that produces $\alpha$, the $g$-2, and the masses,

$$Z_p(q) = \sum_{i} \frac{1}{1 - q\,\lambda_i}, \qquad
\lambda_i = \text{eigenvalues of } B_2(167),
\label{eq:Zp-bosonic-gas}$$

is a bosonic gas whose mode occupation is **identically the Planck / Bose-Einstein law**:

$$n_i = \frac{q\,\lambda_i}{1 - q\,\lambda_i} = \frac{1}{e^{\varepsilon_i} - 1},
\qquad \varepsilon_i = -\ln(q\,\lambda_i)
\label{eq:bose-einstein-occupation}$$

— because $e^{\varepsilon_i} = 1/(q\lambda_i)$ makes $1/(e^{\varepsilon_i}-1)$ collapse to
$q\lambda_i/(1-q\lambda_i)$ exactly. This is not a fit: on the real $B_2(167)$ spectrum
the occupation matches the Bose-Einstein law to $\sim 10^{-16}$ across every positive
mode (`experiments/sage/ch04_substrate/blackbody_bose_einstein_Zp.sage`, after
Sage `04_substrate/sage/12_blackbody_bose_einstein.sage`). The **photon is the Eisenstein $\lambda = 3$ mode** —
the softest (lowest-$\varepsilon$) mode — and $Z_p$ diverges as $q \to 1/3$, a
Bose-Einstein **condensation onto the photon** (numerically $Z_p \approx H(167) = 15$ at
the physical off-resonance coupling $q = \alpha \approx 1/137$, rising past $10^3$ as
$q \to 1/3$). The framework's "blackbody IR" is therefore literal: the IR thermal
spectrum of the flip statistics is an exact Planck blackbody, with the photon mode as the
condensate. *[computation]* (an exact identity, Sage-confirmed on the real spectrum).

These mode energies are the same quantization scale that gives the framework its $\hbar$.
The $\varepsilon_i = -\ln(q\lambda_i)$ are **discrete** precisely because the Brandt
spectrum $\{\lambda_i\}$ is discrete, and that discreteness is the origin of quantization:
one jitterbug flip is one quantum of action, so $\hbar$ is the action of a single cell-flip
(developed in Chapter 11 §11.4). So the *same* $\varepsilon_i$ that fix
the blackbody spectrum here fix the quantum of action — the thermal rung and the
quantum-mechanical rung read one discrete flip-spectrum two ways.

Three readings sit on top of this exact result *[identification]*: **Wien** — the flip
*rate* sets the temperature ($q = e^{-s}$ plays the role of $e^{-1/T}$), so faster-flipping
black holes glow bluer ($\lambda_{\text{peak}} \propto 1/\text{flip rate}$); **piezoelectric
vacuum** — the chiral, non-centrosymmetric $[111]$ screw converts mechanical compression
into photon emission, so $\alpha$ reads as the vacuum's piezoelectric coupling (EM output
per mechanical flip); and **time quasicrystal** — the never-stopping jitterbug is a
ground state that oscillates forever, and this blackbody is what it
emits (time-crystal background, Chapter 2 §\ref{sec:time-crystals}). The rigorous statistical backbone — that Boltzmann/Gaussian behavior *emerges*
from counting prime "species" — is the Erdős-Kac theorem, developed honestly in Chapter
13 §13.6.5; and the thermal scales themselves sit at the $\varphi$-shell depth
$-L_8 = -47$, mirror to gravity's $+214$ across the vacuum prime (Chapter 12 §12.1.2).

### 4.6.6 Ricci flow on $B_2(167)$ — gravity, EM, entropy, and the arrow {#sec:ricci-flow-surgery}

The chapter's central claim — gravity is the dimension-reducing compression of the bulk
(§4.6.1) — has a precise realisation as **discrete Ricci flow on the Brandt graph**. Running
the Ollivier-Ricci flow on $B_2(167)$ to convergence produces the cuboctahedron, separates
shear from compression, fixes the Bekenstein coefficient, and derives the arrow of time from
the Weil conjectures. No prior work has computed Ollivier-Ricci curvature or the Münch
W-entropy on a supersingular isogeny graph; this is the first such computation.

**The Ollivier-Ricci curvature.** The Ollivier-Ricci curvature $\kappa(u,v)$ — defined via
Wasserstein-1 optimal transport between the random-walk measures at adjacent vertices — takes
values in $(1/3)\mathbb{Z}$ on any 3-regular graph (forced by total unimodularity of the
transport polytope), with $|\kappa| \leq 2/3$ (a two-line optimal-assignment argument: route
$v \to b$ and $a \to u$ at cost 1 each, leaving one $a \to b$ leg at distance $\leq 3$; tight
at $K_4$ and the 3-regular tree). On $B_2(167)$, the curvature takes four values:
$\kappa \in \{-2/3, -1/3, 0, +1/3\}$, with multiplicities $(5, 4, 6, 4)$ on the 19 undirected
edges. The curvature is **mixed**, not all-positive. *[theorem]* for the quantisation and bound
(cubic-graph geometry); *[computation]* for the values at $p = 167$
(`experiments/sage/ch04_substrate/236_ollivier_ricci_charge_quantum.sage`).

**The curvature quantum $1/3$ and the color count $n_c = 3$.** The curvature step $1/(q+1)$
is generic to any $(q+1)$-regular graph — the $1/3$ on $B_2(167)$ follows from $q = 2$, not
from physics. But the REASON $B_2(p)$ is 3-regular is physical: each supersingular curve has
exactly $q + 1 = 3$ isogenies of degree $q = 2$ (counting multiplicities), which is the number
of 2-isogenies from an elliptic curve over $\overline{\mathbb{F}_p}$. The coincidence $q + 1 =
n_c = 3$ — the EM Hecke degree equals the QCD color count — is what makes the curvature quantum
equal to $1/n_c$. On the $T_3$ graph (strong force, $q = 3$, degree 4), the curvature quantum
would be $1/4 = 1/\sigma_1$; on $T_5$ (weak, $q = 5$, degree 6), it would be $1/6 = 1/Z_B$.
Each force's curvature quantum is the reciprocal of its Hecke degree — a framework coordination
integer. The curvature quantum does NOT carry independent physics beyond what the Hecke degree
already encodes; its value is a consequence of graph regularity, not a new observable.
*[theorem]* for the quantisation (any regular graph); *[identification]* for the $1/n_c$ reading.

**The W-entropy is monotone (Deligne $\Rightarrow$ second law).** The Münch W-functional
$W(t) = t\,I(t) + N(t)$ (where $I$ is the Fisher information and $N$ the Nash entropy of
the heat kernel $u(t) = e^{-tL}\delta_{v_0}$) is **monotone non-increasing** on $B_2(167)$,
verified from all 15 starting vertices. The chain:

$$\text{Deligne (Weil/RH)} \;\Rightarrow\; \text{Ramanujan bound } |\lambda_{\text{cusp}}|
\leq 2\sqrt{q} \;\Rightarrow\; \lambda_1 > 0 \;\Rightarrow\; \text{Li-Yau gradient estimate}
\;\Rightarrow\; \frac{dW}{dt} \leq 0 \;\Rightarrow\; \text{entropy increases monotonically}$$

Every link is a published theorem (Deligne 1974; Pizer 1990; Bauer-Horn-Lin-Lippner-Mangoubi-Yau
2015; Münch 2017). The arrow of time on the isogeny graph — the irreversibility of the heat
flow — is a corollary of the Weil conjectures. *[computation]* for the W-monotonicity
verification; *[theorem]* for each link in the chain. The Friedan identification (Ricci flow =
RG flow) reads $W$ as Zamolodchikov's $c$-function: the number of effective degrees of freedom
decreases monotonically from UV to IR, a consequence of the Ramanujan property
(`experiments/sage/ch04_substrate/236g_munch_W_entropy.sage`).

*(Precision, 2026-09-05 — `Refs/notes/ricci_flow_on_graphs_literature_2026-09-05.md`.)* Three things about this paragraph, from
the cited papers' abstracts. (i) $W(t) = tI(t) + N(t)$ here is the Ni-type entropy of the **heat flow** on the fixed graph, and its
non-increase on $B_2(167)$ from all 15 starting vertices is a *computation* (236g); it is not a statement about the Ricci flow of
edge weights of §4.6.6, and cannot stand in for Perelman's $\mathcal W$ under that flow. (ii) The link "$\lambda_1 > 0 \Rightarrow$
Li–Yau" is not a theorem: the graph Li–Yau inequality of Bauer–Horn–Lin–Lippner–Mangoubi–Yau needs a curvature-dimension
condition (non-negative curvature), not a spectral gap, and $B_2(167)$ has nine negatively curved edges at the Brandt weights
(§4.6.7 Theorem C). (iii) Münch–Wojciechowski (arXiv:1712.00875) prove that a lower bound on Ollivier curvature is equivalent to
Lipschitz decay of heat-equation solutions; they define no flow of weights and no W-entropy. The chain "Deligne $\Rightarrow$
$\lambda_1 > 0 \Rightarrow$ Li–Yau $\Rightarrow dW/dt \le 0$" is therefore re-tiered: the endpoints are a theorem (Deligne) and a
computation ($dW/dt \le 0$ on $B_2(167)$, heat flow); the middle is open. Chapter 15's uses of this chain are in stale text (Tom,
2026-09-05) and are flagged, not edited. *[computation for the monotonicity on $B_2(167)$; the general statement is open]*

**The continuum version: Connes' spectral action positivity.** The $W$-monotonicity above
is the discrete avatar of a positivity condition in the Chamseddine-Connes spectral action
[@chamseddineconnes1996]: their cutoff function $\chi$ is chosen positive ($\chi \geq 0$,
$\chi(x) = 1$ for $x$ near zero), which ensures the spectral action
$S = \operatorname{Tr}\chi(D/\Lambda)$ is positive — the $a_0$ (cosmological/entropy) term
is positive, and the action is bounded below. The chain connecting the three levels is:

$$\underbrace{\chi \geq 0}_{\text{Connes (continuum)}} \;\Leftrightarrow\;
\underbrace{\frac{dW}{dt} \leq 0}_{\text{Perelman (flow)}} \;\Leftrightarrow\;
\underbrace{\text{Münch } W \text{ non-increasing on } B_2(167)}_{\text{framework (discrete)}}$$

All three are the same positivity condition at different levels of discretization: the
spectral action is positive because the cutoff is positive; the entropy is monotone because
the spectral gap is positive (Deligne); the arrow of time exists because the positivity
prevents the heat from flowing backwards. Connes' $\chi \geq 0$ is the continuum reason the
vacuum is stable; the framework's $\lambda_1 > 0$ (Ramanujan) is the discrete reason. The
confinement number $\varepsilon/\lambda_1 = 5.4$ (§4.6.7) measures how far the discrete
positivity exceeds the diffusion rate — geometry crystallises before heat can wash it away
BECAUSE the spectral gap is positive, which is BECAUSE $\chi \geq 0$ in the continuum
limit. *[identification]* (Chapter 2 §2.7b develops the full Connes correspondence).

**The surgery: $15 = 12 + 3 = Z_A + n_c$.** Running the normalised Ricci flow
($dw(e)/dt = -\kappa(e)\,w(e)$, total weight preserved) to convergence, four edges collapse to
zero weight: three pendant edges connecting weakly-tied vertices $\{0, 11, 12\}$ to the bulk,
plus the triangle edge $(7, 8)$. Cutting at the collapsed edges (discrete Perelman surgery)
decomposes $B_2(167)$ into **one 12-vertex core plus three isolated vertices**:

| piece | vertices | reading |
|---|---|---|
| core | $\{1,2,3,4,5,6,7,8,9,10,13,14\}$ | $Z_A = 12$ (FCC cuboctahedron) |
| shed | $\{0, 11, 12\}$ | $n_c = 3$ (color markers) |

The 12-vertex core carries: **all** of the golden eigenvector weight (orbit-a: $\varphi$ and
$-1/\varphi$ — core fractions $1$ and $1$ exactly); $\mathbf{4/5}$ of the Eisenstein (photon) weight; determinant $\det = 21 = n_c \cdot b$;
zero triangles (the flow killed the only one). The three shed vertices carry self-loop trace
$1 + 0 + 2 = 3 = n_c$.

*(2026-09-05.)* The Eisenstein fraction is the $\ell^2$ weight of the all-ones eigenvector, so $4/5 = 12/15$ is the vertex
count itself; the same $12/15$ is the cell's Kerr/CFT charge per quantum of angular momentum, $c_i/J_i = 12/(n_c S)$ — the
surgery read as the map from the ultraviolet constituent count to the infrared central charge (§4.1.4d). *[identification]*

**The FCC cuboctahedron is the IR fixed point of Ricci flow on $B_2(167)$.** The 12 vertices
of the core ARE the $Z_A = 12$ nearest neighbours of the FCC lattice — the cuboctahedron of
§4.3.1. The substrate of this chapter is not an input: it is what the Ricci flow on the
arithmetic operator of Chapter 5 converges to. The flow *derives* the geometry from the
arithmetic. *[computation]* for the surgery and the spectral data
(`experiments/sage/ch04_substrate/236i_surgery_decomposition.sage`).

**Gravity absorbs EM.** The flow's dynamics IS the shear/compression dichotomy of §4.3.3.
Positively-curved edges ($\kappa = +1/3$, the triangle — the EM/shear modes) lose weight under
the flow and eventually collapse. Negatively-curved edges ($\kappa = -2/3$, the bottleneck
edges — the compression modes) absorb weight. Gravity grows as EM dies: the compression
strengthens as the shear is absorbed. This is not two forces — it is one flow running in one
direction, converting shear into compression. The cuboctahedral saddle of §4.3.3 is the
fixed-point geometry that remains after the shear modes have been fully absorbed.

**The Bekenstein coefficient $1/4 = 1/\sigma_1$ from the trace split.** The Brandt trace
$\operatorname{Tr} B_2(167) = \sigma_1 = 4$. After surgery: $\operatorname{Tr}(\text{core})
= 1$ (one self-loop survives, at vertex 14), $\operatorname{Tr}(\text{shed}) = 3 = n_c$. The
Bekenstein entropy coefficient is

$$\frac{1}{\sigma_1} = \frac{\operatorname{Tr}(\text{core})}{\operatorname{Tr}(\text{full})}
= \frac{1}{4}$$

— the fraction of the Brandt trace that the Ricci flow keeps in the geometric core. One out of
four trace units survives; three go to the color labels. *[computation]* for the trace split;
*[identification]* for the Bekenstein reading. This connects to Chapter 12 §12.4.1's "entropy
counts what is dimensionally absent": what is absent after surgery is the $n_c = 3$ color trace,
and the entropy per unit area counts what remains.

**The $\alpha_G$ prefactor factorises through the surgery.** The gravitational coupling
(Chapter 12 §12.1.2) has prefactor $S^2/n_c^3 = 25/27$. This factorises through the surgery
determinant: $\det(\text{core}) = 21 = n_c \cdot b$, $|\det(\text{full})| = 27 = n_c^3$, and

$$\frac{S^2}{n_c^3} = \frac{S^2}{\det(\text{core})} \cdot
\frac{\det(\text{core})}{|\det(\text{full})|} = \frac{25}{21} \cdot \frac{21}{27}
= \frac{25}{27}$$

The surgery determinant $n_c \cdot b = 21$ mediates between the EM interface $S^2 = 25$ and the
gravitational determinant $n_c^3 = 27$. The vertex compression ratio is $12/15 = \sigma_1/S =
4/5$ — the Pythagorean leg-to-hypotenuse ratio. *[computation]* for the determinant data;
*[identification]* for the $\alpha_G$ factorisation.

**Surgery across the cascade.** Running the Ricci flow on each cascade and particle prime:

| $p$ | role | dim | core | shed | $\det(\text{core})$ | core reading |
|---|---|---|---|---|---|---|
| $23$ | seed | 3 | 2 | 1 | $-1$ | $q$ |
| $67$ | spacetime | 6 | 6 | 0 | $-6$ | $Z_B$ (intact) |
| $107 = n_e$ | electron depth | 10 | 10 | 0 | $-24$ | $T_4$ (intact) |
| $\mathbf{167}$ | **vacuum** | **15** | **12** | **3** | $\mathbf{+21}$ | $\mathbf{Z_A}$ |
| $197$ | electron | 17 | 15 | 2 | $-4$ | $H(167)$ |
| $263$ | muon | 23 | 21 | 2 | $-50$ | $n_c \cdot b$ |
| $349$ | tau | 29 | 27 | 2 | $-32$ | $n_c^3$ |

*(Exact-map precision, 2026-09-05 — receipts 123/123b, §4.6.7 Theorem G.)* This table was computed with curvature
recomputed every 50 steps (`236j`), which receipt 122e showed to be run-length dependent. With the exact map the
$167$, $263$ and $349$ rows are unchanged, but $197$ is core $16$, shed $\{16\}$ (the $\rho$ cell only), and $107$ is core
$7$, shed $3$ (not "no surgery"). The readings "electron core $= H(167) = 15$" and "every particle level sheds
exactly $q = 2$" therefore do not hold and are withdrawn; "muon core $= n_c b = 21$" and "tau core $= n_c^3 = 27$"
survive as numbers. The collapse of the three bridges at $167$ is confirmed, but not as a static-sign effect: two of them
start at curvature exactly $0$ and die by the relative mechanism of §4.6.7 Lemma B (Theorem C there).

The spacetime and electron-depth primes ($p = 67, 107$) need no surgery — they are already geometric.
The vacuum ($p = 167$) is the unique level with positive core determinant: $+21 = n_c \cdot b$,
while all others are negative. The particle levels each shed $q = 2$ vertices: the electron's
core ($15$) is the full vacuum graph; the tau's core ($27 = n_c^3$) equals the full Brandt
determinant. *[computation]* for the surgery data
(`experiments/sage/ch04_substrate/236j_gravity_from_flow.sage`). The core sizes
$\{2, 6, 10, 12, 15, 21, 27\}$ are framework integers; however, these are distinct graphs at
distinct primes — their vertex sets are not nested by inclusion, and the "Russian dolls" picture
(12 $\subset$ 15 $\subset$ 21 $\subset$ 27) does not hold as a graph embedding.

**What we claim and what we do not.** The Ollivier curvature quantisation ($1/3$ steps) and
bound ($|\kappa| \leq 2/3$) are theorems for all 3-regular graphs, not specific to $B_2(167)$.
The W-monotonicity follows from Deligne's theorem via published intermediate results. These are
generic. What is specific to $B_2(167)$: the surgery topology ($15 = 12 + 3$), the core's
spectral content (golden at $100\%$), the determinant $21 = n_c \cdot b$, and the trace split
$4 = 1 + 3$. The identification of the 12-core as the cuboctahedron, of the flow as gravity,
and of the trace ratio as the Bekenstein coefficient is *[identification]*-grade — the
framework's reading, not a derivation from first principles. The curvature distribution
(multiplicities at each $\kappa$ value) is arithmetic content that reduces to the walk counts
$\sigma_k$ (Chapter 14); the range is cubic-graph geometry. **The continuous analogue** of this
surgery is the Tosatti-Weinkove-Yang (2014) Chern-Ricci flow on elliptic bundles: TWY prove
that the flow collapses elliptic fibers exponentially and converges to the Kähler-Einstein
metric on the base — the 3 shed vertices = fiber, the 12-vertex cuboctahedron = base. The
discrete edge-weight decay matches TWY's exponential prediction with $R^2 = 0.9997$
(Chapter 15 §15.10.7).

### 4.6.7 Structural consequences — what the flow unlocks {#sec:ricci-consequences}

The surgery and W-monotonicity computations of §4.6.6 are not isolated — they connect to
the α derivation (Chapter 6), the particle spectrum (Chapter 7), the gauge group (Chapter 8),
the Lagrangian (Chapter 10), gravity (Chapter 12), the Riemann hypothesis (Chapter 14), and
Yang-Mills (Chapter 15). This section traces those connections.

**The attractor property, tested (2026-09-05; receipt `11_qm_brandt_arithmetic/sage/121`).** Ferrara–Kallosh–Strominger
1995 (`Refs/papers/ferrarakalloshstrominger1995`, read whole) describe the extremal $N = 2$ black hole as a soliton
whose moduli obey a first-order flow in $\rho = 1/r$ "into the core of the black hole" until they "run into a fixed
point", each fixed point "surrounded by a finite basin of attraction", and — the attractor property — "the locations
of the fixed points depend on the charges but not on the asymptotic values of the moduli fields" (their eqs. 19–20
and the paragraph after). Moore 1998 (`Refs/papers/moore1998`, §2.5) recasts the same flow as the minimisation of
$|Z|^2$ (Theorem 2.5.1: stationary points are minima) and, in Remark 1, obtains it from the spherically symmetric
static reduction of the supergravity action — the flow is the radial BPS form of the Einstein–Maxwell–scalar
equations. The thesis has so far used the *endpoint* of that mechanism (§4.1.9, Chapter 12 §12.1.3: the
supersingular cells as attractor moduli, the framework as the attractor-flowed discrete endpoint). Receipt 121 tests
the *dynamics*: is the Ollivier–Ricci surgery of §4.6.6 an attractor flow in FKS's sense, i.e. is its fixed point
independent of where the flow starts? Twenty-eight runs of the same flow from different starting weights:

| starting point | runs | shed set | core |
|---|---|---|---|
| Brandt weights (baseline) | 1 | $\{0, 11, 12\}$ | 12 |
| uniform off-diagonal weights (every edge $1$) | 1 | $\{0, 11, 12\}$ | 12 |
| off-diagonal noise $\pm 10\%, \pm 30\%, \pm 60\%$, six seeds each | 18 | $\{0, 11, 12\}$ | 12 |
| self-loops scaled by $0, \tfrac12, 2, 5$ | 4 | $\{0, 11, 12\}$ | 12 |
| self-loops moved to random vertices, four seeds | 4 | $\{0, 11, 12\}$ | 12 |

Twenty-eight of twenty-eight reach the same decomposition, with the same four dead edges in all but one run (one
$60\%$ seed keeps the $(7,8)$ triangle edge and still decomposes identically). *[computation]* Two things follow.
First, the fixed point is independent of every continuous initial datum, which is the attractor property verbatim.
Second, at $167$ it is independent even of the self-loops — the Brandt trace, which §4.6.6 reads as the charges —
so what fixes the fixed point there is the $2$-isogeny adjacency alone: the arithmetic of the graph, which already
carries the CM fingerprint of the shed cells (receipt 94). At the lepton levels (receipt 121b: baseline, uniform
weights, self-loops removed, self-loops moved twice, at $197, 263, 349$) fourteen of fifteen runs reach the baseline
decomposition — shed $\{0,16\}$ / core $15$ at $197$, $\{0,19\}$ / $21$ at $263$, $\{27,28\}$ / $27$ at $349$ — and the
one exception is a moved-self-loop run at $197$ in which vertex $0$ stays in the core (shed $\{16\}$, core $16$). So the
self-loops carry a weak charge-like influence that can tip a marginal cell, and the adjacency dominates: forty-two of
forty-three runs across four levels, every continuous perturbation and every self-loop removal included. In FKS's
sentence the "charges" are, for this flow, the isogeny structure first and the self-loop trace second. So the surgery is an attractor flow whose attractor points are the CM
cells (each shed cell an isolated fixed point in its own basin) and whose remaining basin is the cuboctahedron —
and since the FKS fixed point is the near-horizon geometry, this is the mechanism behind §4.1.4d's finding that the
flow's yield is the horizon's Kerr/CFT charge: the flow's endpoint *is* the near-horizon count. What this does and
does not establish: the flow is thereby identified with the radial BPS equation, a first-order form of the
Einstein–Maxwell–scalar system for extremal solutions, not with the full field equations (Chapter 11 §11.6.8d stays
open). *[identification for "the surgery is the attractor flow"; computation for the 28/28 at 167 and 14/15 at the lepton
levels, receipts 121, 121b]*

**Toward a proof of the attractor property (2026-09-05; receipts 122, 122b, 122c).** What follows separates what is
proved from what is measured. Write $w_e > 0$ for the edge weights, $\kappa_e(w)$ for the Ollivier curvature of edge $e$
in the weighted graph (unweighted graph distance, weighted vertex measures $\mu_i = w_{i\cdot}/\deg_i$), and $\Phi$ for
one step of the normalised flow: $w_e \mapsto s\,w_e(1 - \delta\,\kappa_e(w))$ with $s$ fixing $\sum_e w_e$.

*Lemma A (fixed points are constant-curvature weightings).* $w$ is a fixed point of $\Phi$ iff $\kappa_e(w)$ takes one
value on every edge with $w_e > 0$. *Proof.* $s(1 - \delta\kappa_e) = 1$ for every live $e$ forces $\kappa_e = (1 -
1/s)/\delta$, independent of $e$; conversely constant $\kappa$ gives $s = 1/(1 - \delta\kappa)$ and $\Phi(w) = w$. $\square$

*Lemma B (death is relative).* For any two edges, $\log\dfrac{w_e(n)}{w_f(n)} = \log\dfrac{w_e(0)}{w_f(0)} +
\sum_{k<n}\log\dfrac{1 - \delta\kappa_e(w(k))}{1 - \delta\kappa_f(w(k))}$ exactly; the normalisation cancels. Hence
$w_e/w_f \to 0$ iff the running sum diverges to $-\infty$, i.e. iff $\kappa_e$ exceeds $\kappa_f$ persistently along
the trajectory. An edge dies when its curvature stays *above the curvature of the surviving core*, whatever its sign.
*Proof.* Multiply the update rule and take logarithms. $\square$

*Theorem C (exact initial curvatures; computer-assisted, rational LP).* At the Brandt weights the curvatures of the
19 edges of $B_2(167)$'s $2$-isogeny graph are, exactly: $+\tfrac13$ on $(0,1), (7,8), (7,13), (8,13)$; $0$ on
$(2,11), (3,4), (3,6), (4,5), (5,6), (9,12)$; $-\tfrac13$ on $(4,8), (6,7), (10,14), (13,14)$; $-\tfrac23$ on
$(1,2), (1,3), (2,9), (5,10), (9,10)$. At uniform weights only $(0,1)$ changes, to $+\tfrac16$; with the self-loops
removed, to $0$. *Consequence, a rigorous negative:* the dead set $\{(0,1), (2,11), (7,8), (9,12)\}$ is **not** the set
of initially positive edges, nor the top four by curvature — the triangle partners $(7,13), (8,13)$ start at $+\tfrac13$
and survive, the bridges $(2,11), (9,12)$ start at $0$ and die. No static sign argument proves the surgery; by Lemma B
any proof must control the curvatures *along* the flow. *[computation, exact]*

*Proposition D (no symmetry to break).* The automorphism group of the graph has order $2$, and the orbit of $(7,8)$ is
$\{(7,8), (6,8)\}$; neither triangle partner is in it. The flow's selection of $(7,8)$ from the triangle is forced by
the graph, not a spontaneous choice. *[computation, exact]*

*Observation E (discretisation).* Recomputing curvature every 50 steps, as receipts 94, 121, 121b do, reaches the same
decomposition but not a fixed point: the weighted mean curvature alternates $-0.239 / -0.189$ with period 500 steps. Chapter 15 §15.10.6's "Phase 2, the eternal EM breathing of the core" is this period-500 cycle read as physics; under the exact
map there is no breathing — the flow converges to the fixed point of Theorem F (flag 124; Chapter 15 is stale and is flagged, not
edited). And on the flow's parameter: it is radial depth $\rho = 1/r$ in the attractor reading of §4.6.7, not time; time in the
thesis is the Ward-protected photon mode of Chapter 11 §11.6.6, Pillar 1, and the two are consistent.
The surgery outcome is robust to this; the fixed point is not. Receipt 122c runs the exact map (curvature every step).

*Theorem F (the fixed point, and local Banach; computation-grade).* The exact map from the Brandt weights converges
(relative change $< 10^{-9}$ at step 2694) to the same decomposition, and at the limit **all fifteen surviving edges
carry the same curvature** $\kappa^* = -0.217613$, spread $9\times10^{-8}$ — Lemma A's fixed point, realised: the
cuboctahedron core ends as a constant-negative-curvature weighting, the discrete analogue of an Einstein metric. The
Jacobian of $\Phi$ there (log-weights of the live edges, normalisation projected out) has spectral radius $0.9936 < 1$
(receipt 122d, the maximum over all projected eigenvalues, identical at step sizes $10^{-3}, 10^{-4}, 10^{-5}$; every
eigenvalue real) with its leading eigenvalues positive: the fixed point is a **local contraction** with monotone approach at
$\approx 0.74\%$ per step. This is the Banach fixed-point theorem holding in a neighbourhood, and the positivity of the
eigenvalues is the "signs" that theorem needs. The fixed-point weights, relative to the largest: $(5,10)\ 1.000$;
$(10,14)\ 0.875$; $(13,14)\ 0.766$; $(9,10)\ 0.568$; $(4,5) = (5,6)\ 0.538$; $(4,8) = (6,7)\ 0.531$; $(7,13) = (8,13)\
0.519$; $(3,4) = (3,6)\ 0.307$; $(1,3)\ 0.306$; $(2,9)\ 0.295$; $(1,2)\ 0.241$ — the equal pairs are Proposition D's
automorphism; no closed forms are claimed for them. *[computation]*

*Theorem G (one fixed point; computation-grade, receipt 122d).* Under the exact map the attractor is a single
weighting, not merely a decomposition: from uniform weights, from $\pm 60\%$ noise, from the self-loops moved to random
vertices, and from the self-loops removed, the flow at $167$ reaches the *same* fifteen fixed-point weights to within
$7 \times 10^{-9}$ of the largest and the same $\kappa^* = -0.217613$. The self-loops do not enter the fixed point at all.
*[computation]* **And a correction found by the same check.** At $197$ the exact map keeps vertex $0$ in the core — the
decomposition is core $\{0, \ldots, 15\}$, shed $\{16\}$, $\kappa^* = -0.314247$ — from both the Brandt weights and the
moved-self-loop start; the shed $\{0, 16\}$ of receipts 94, 118 and 121b was the 50-step-recompute artefact, and the
"exception" in 121b was the exact answer. Consequently every decomposition and yield of receipts 94 and 118 at primes other
than $167$, the sentence "the flow sheds only sheet-swap-invariant CM cells at all 76 primes" (receipt 96, seam item), the
yield table of §4.1.4d, and the lepton-level cores $15, 21, 27$ are **provisional until recomputed with the exact map**
(receipt 123). *Outcome of receipt 123:* the exact surgery differs from receipt 94 at 16 of the 76 primes ($107, 109, 113, 127, 131, 137, 157, 181, 193, 197, 233, 269, 293, 307, 313, 347$); $167$, $263$, $349$ are unchanged and $197$ is corrected as above; the yield-$4/5$ set is $\{113, 167, 227\}$ and the core-$12$ set $\{131, 151, 157, 167\}$. The CM identification rerun on the exact shed sets (receipt 123c, receipt 94's fingerprint step): **all 97 shed cells across the 76 primes are class-number-one CM cells, none is not** (96 before receipt 123b added one at $347$) — the seam statement "the flow sheds only CM cells" survives the exact map and is now stated at 97/97; at $167$ the shed discriminants are $\{-3, -4, -7\}$ as before, at $197$ $\{-3\}$, at $263$ $\{-3, -4\}$, at $349$ $\{-7, -28\}$; the shed-discriminant multiset over all primes is $-3$: 26, $-4$: 25, $-7$: 24, $-163$: 8, $-28$: 6, $-16$: 5, $-12$: 4, then $-27, -19, -43, -67$: 2 each, $-8$: 1. The "sheet-swap-invariant" qualifier of receipt 96 was established on the 50-step sets and is provisional for the 16 changed primes only. At $167$ the exact map and the 50-step map agree, so the $12/15$ and everything built on it stand.

**Two swings on the tower (2026-09-05; receipts 126, 127).**

*The shed law (receipt 127).* With the exact-map shed sets of receipt 123c, count for each class-number-one CM
discriminant $D$ how often its cell is present on $B_2(p)$ and how often the surgery sheds it, over the 76 primes:

| $D$ | present | shed | rate | ring |
|---|---|---|---|---|
| $-3$ | 39 | 26 | $0.667$ | $\mathbb Z[\omega]$ — strong (receipt 108) |
| $-4$ | 39 | 25 | $0.641$ | $\mathbb Z[i]$ — EM |
| $-7$ | 41 | 24 | $0.585$ | $\mathbb Z[\tfrac{1+\sqrt{-7}}{2}]$ — gravity |
| $-163$ | 46 | 8 | $0.174$ | |
| $-28, -16, -12$ | 41, 39, 39 | 6, 5, 4 | $0.146, 0.128, 0.103$ | |
| $-8, -19, -27, -43, -67$ | 42, 39, 39, 35, 36 | 1, 2, 2, 2, 2 | $\le 0.057$ | |
| $-11$ | 41 | 0 | $0.000$ | |

The three cells the flow sheds are the CM cells of the three imaginary force rings of receipt 108 — strong, EM,
gravity — at rates $0.59$–$0.67$; every other class-number-one cell is shed at most a quarter as often, and the
$-11$ cell never. The force rings are $70\%$ of all shed events ($75$ of $107$ cell-discriminant matches) at $23\%$ of
presences. The selection is not the splitting of $2$ in the ring (inert $-3$ sheds at $0.667$, inert $-11$ at $0$;
$-8$, with a degree-$2$ endomorphism and hence a self-loop, sheds once in $42$) and not the conductor. The fourth ring
of receipt 108, $\mathbb Z[\varphi]$, is real, has no CM cell to shed, and is what survives: the golden polynomial
$T^2 + T - 1$ is in the core's characteristic polynomial (§4.6.7 above). So the surgery sheds the three imaginary
force rings and keeps the weak one — the same split as "cells are moduli" gave for the seam, now as a rate law
across the tower. *[computation for the rates; identification for the force reading; the mechanism that singles out
$|D| \in \{3, 4, 7\}$ is open]*

*The leaf law, and the onset of curvature at $107$ (receipts 128, 128b).* Call a vertex of the simple $2$-isogeny graph a
*leaf* if it has exactly one distinct neighbour. The CM cells with an automorphism of order $> 2$ ($D = -3, -4$) or with
$2$ split ($D = -7$) have degenerate $2$-isogeny classes and are leaves; the other class-number-one cells are not. Two
facts, one proved and one measured, turn the shed law above into a mechanism.

*Lemma L (bridge curvature of a loop-free leaf; exact).* If $v$ is a leaf with neighbour $u$ and no self-loop, then
$\mu_v = \delta_u$, every point of the support of $\mu_u$ lies within distance $1$ of $u$, and
$W_1(\delta_u, \mu_u) = 1 - \mu_u(u)$; hence $\kappa(u,v) = \mu_u(u)$, the self-loop fraction at $u$, which is $\ge 0$
with equality iff $u$ carries no loop. *Proof.* Immediate from the definition. $\square$ Verified by exact LP for all $36$
loop-free leaves at the Brandt weights across the tower. This is why Theorem C found the bridges $(2,11)$ and $(9,12)$
at curvature exactly $0$: their attachment vertices have no loops. Combined with Lemma B, a loop-free leaf is shed
whenever the surviving core stays negatively curved, and is kept whenever the core ends Ricci-flat (then
$\kappa_{\text{bridge}} \to 0$ as the loops decay and there is nothing to lose against).

*The two regimes (measured, 70 primes with $H \ge 3$).* At every prime $p \le 103$, and at $131$, the exact fixed point is
**Ricci-flat**, $\kappa^* = 0$, nothing is shed and every leaf is kept ($19$ primes, $|\kappa^*| \le 0.05$). At every prime
$p \ge 107$ except $131$ the fixed point is **negatively curved** and **every leaf is shed** — $51$ of $51$. The first
negatively curved prime, and the first surgery, is $p = 107$ ($\kappa^* = -0.125$), the "electron rung" of the cascade
table; $167$ ($\kappa^* = -0.218$) sits inside the curved phase. The number $107$ is also the electron depth
$n_e = Z_A n_c^2 - 1$ at which Chapter 12 places the EM coupling — a coincidence of a prime level with a depth exponent,
recorded and not read. The shed set equals the leaf set exactly at $36$ primes
including $167, 197, 263$; at $15$ primes ($107, 109, 113, 139, 149, 173, 181, 211, 227, 241, 251, 257, 269, 347, 349$)
the flow also sheds vertices inside the $2$-core of the graph (at $349$, vertex $27$ beside the leaf $28$; at $269$,
five), so the surgery is leaf pruning plus a second mechanism at those levels that is not characterised. The "shed =
complement of the $2$-core" refinement does no better than the leaf law ($36/55/51$ for equality, $\subseteq$, $\supseteq$).
*[Lemma L theorem-grade; the regimes and the $51/51$ computation-grade; the persistence of the core's negativity along
the flow — the one step between this and a proof of leaf shedding — remains measured, not proved]*

*The onset is dynamical, and its criterion is the cycle rank (receipts 129, 129b).* The flat/curved split is not a
static property of the graph: negatively curved edges are present at the Brandt weights from $p = 47$ on ($47, 59, 79,
83, 89, 101, 103$ all carry them), and at every one of those primes the flow *flattens* them — the fixed point is
Ricci-flat. At $107$ the flow cannot: for the first time a level carries curvature the flow cannot remove. What decides it
is the cycle rank $b_1 = E - V + 1$ of the simple $2$-isogeny graph: **the fixed point is Ricci-flat iff $b_1 \le 3$ and
negatively curved iff $b_1 \ge 4$, at all 70 primes** — the largest $b_1$ among the flat levels is $3$ ($79, 97, 131$),
the smallest among the curved is $4$ ($107, 127$). A level with at most three independent cycles can be flowed flat; a
fourth cycle forces curvature that survives to the fixed point, sheds the leaves, and creates the attractor points. The
boundary sits between $n_c = 3$ and $\sigma_1 = 4$; recorded, not read. The reading this supports (Tom, 2026-09-05):
the levels are the Hecke frequencies, a shed CM cell is an attractor point — a BPS state, a resonance — and negative
curvature is what makes particles: below the threshold no level can hold one, above it every level sheds its force-ring
cells, and the three lepton levels sit inside the curved phase with $\kappa^*$ deepening up the ladder. The
neighbouring theorem is Lin–Lu–Yau's classification of Ricci-flat graphs of girth $\ge 5$ (2014); the statement here —
that the normalised flow admits a Ricci-flat fixed point iff $b_1 \le 3$ — is a conjecture with 70 cases and no proof.
*[computation for the $70/70$; identification for the particle reading; the criterion as a theorem is open]*

*The second mechanism is the first one, one isogeny out (receipt 131).* Of the $22$ non-leaf vertices shed at the $15$
exceptional primes, $15$ are the CM cells of the **conductor-$2$ or conductor-$3$ orders over a force ring** — $D = -12$
over $-3$, $-16$ over $-4$, $-28$ over $-7$, $-27$ over $-3$ — and each is adjacent to the shed leaf of its own maximal order
(the $2$- or $3$-isogeny between the order and the maximal order is an edge of the graph): the leaf goes, and its cover
goes with it. At $349$ the shed pair is $\{27, 28\}$ = the $-28$ cell hanging on the $-7$ leaf; at $181$, $\{12, 13\}$ = $-28$ on
$-7$; at $113$, $-12$ on $-3$; at $139$, $211$, $227$, $251$, $-16$ on $-4$. The remaining $7$ are at three primes — $109$ (one
vertex labelled $-8/-67$), $269$ (four, labelled $-19$ and $-163$ three times) and $347$ (two labelled $-43/-67$) — where the
fingerprint identification is degenerate (three distinct vertices cannot all be the single $j(-163) \bmod 269$) and no
mechanism is claimed. So the shed law reads, in full: *the surgery removes the three imaginary force rings' cells and their
small-conductor covers, and nothing else that it can be shown to remove.* *[computation; identification for "cover goes
with its leaf"]*

*Colour balance and the shed (receipt 132; Tom's question, 2026-09-05).* §4.6.3 defines the balance: the photon is the
$[111]$ mode on which "the three colours balance", and mass is a colour defect — break the balance and a compression
freezes in. Tabulating the exact-map shed at every curved prime by the rings it removes and the self-loop trace it carries:
the **vacuum's shed is the balanced one** — one cell of each force ring, $\omega$, $i$, $\sqrt{-7}$, with trace split
$3 + 1$ (the colour trace shed, the Bekenstein unit kept) — and it occurs at exactly three primes, $167, 311, 383$. Every
framework lepton level sheds an *unbalanced* subset: $197$ the $\omega$ cell alone (trace $0 + 1$), $263$ $\omega$ and $i$
($1 + 1$), $349$ $\sqrt{-7}$ and its conductor-$2$ cover ($2 + 1$). In §4.6.3's language each is a colour defect of the
vacuum's balanced surgery, and the three defects are different in kind — the colour ring alone, the two corners, the
gravity ring doubled. The limit of this, stated plainly: the defect types are not unique to the leptons — $\omega$ alone is
also shed at $137, 233, 281, 317, 389$, $\omega$ with $i$ at $179, 191, 239, 359$, $\sqrt{-7}$ with its cover at $181$ — so
the shed *classifies* the curved levels into defect types and places the vacuum as the balanced one, but does not by
itself select $197, 263, 349$ from the curved phase; that selection still comes from the masses (Chapter 7). One observation, recorded with its circularity: the
thesis's other marker of the lepton levels, $H(p) \in \{17, 23, 29\}$ (the $E_8$ Coxeter exponents, §4.1.7), is shared by
$191, 199$ ($H = 17$) and $269, 271$ ($H = 23$), whose sheds are $\{i,\omega\}$, $\{\sqrt{-7}, i\}$, a large set, $\{\sqrt{-7}, i\}$;
so the pair of conditions "$H$ an $E_8$ exponent *and* the level's defect type" picks out exactly $197, 263, 349$, one each —
but the defect types were read off the leptons themselves, so this is consistency, not selection. *Three generations, read in this table (Tom's question):* each generation's defect is
dominated by one imaginary force ring in the order of its discriminant — $\omega$ ($|D| = 3$) for the electron, $i$ ($|D| = 4$)
added for the muon, $\sqrt{-7}$ ($|D| = 7$) for the tau — which is the mass order; the shed trace runs $0, 1, 2$ up the ladder with
the vacuum at $n_c = 3$; and the fourth force ring $\mathbb Z[\varphi]$ is real, has no CM cell, and cannot be shed — a structural
count of three. This is a candidate route to the §4.9 open problem "exactly three generations", recorded at identification
grade: it is read off three primes, a three-element order agrees with the mass order one time in six by chance, and the muon's
defect is two rings while the tau's is one ring doubled. It becomes a derivation only if the lepton levels are selected
independently and the defect law then holds as a prediction. The share of
the uniform (photon) mode removed by the surgery is $|\text{shed}|/H$: $1/5 = 1/S$ at $167$, $1/17, 2/23, 2/29$ at the
lepton levels. *[computation for the table; identification for the colour-defect reading]*

*The defect type is arithmetic (receipts 134, 134b; Tom: "the golden primes are fenceposts, the generations are energy
levels, something must be different").* Which force-ring cells a level *has* is theorem-grade: the $\omega$ cell ($j = 0$)
is supersingular iff $p \equiv 2 \pmod 3$, the $i$ cell ($j = 1728$) iff $p \equiv 3 \pmod 4$, the $\sqrt{-7}$ cell iff $p$ is
inert in $\mathbb Q(\sqrt{-7})$. **In the curved phase the force rings shed are exactly the force-ring cells present — $50$
of $50$ primes.** So a curved level's defect type is its *corner class* $(p \bmod 12,\ (p/7))$, not anything read off the
masses: the vacuum is (both corners, inert), the electron ($\omega$ only, split), the muon (both corners, split), the tau
(neither, inert). This is §7.4's Dirac residue seen from the flow — the muon and the vacuum both have both corners, which is
"the maximum Dirac chiral structure" there — and it is what differs between the generations. The eight corner classes
each contain five to eight curved primes below $400$; the levels are one member each of four of them. *The fenceposts.*
The golden primes below $1000$ are $23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677$ ($11$ of $163$; $H = 3, 6, 10, 15,
17, 17, 22, 33, 39, 42, 57$). By corner class: (both, inert) $167, 251, 383$; (both, split) $23, 107, 191$; ($i$ only) $67, 199,
499$; ($\omega$ only, inert) $461, 677$. So the vacuum's class holds three fenceposts and $167$ is its first; the muon's class
holds three fenceposts and the muon is its non-closing member — the sense in which the muon is "a bit special", it has the
fenceposts' corner structure and fails only the closure, with remainder $-392T - 419$; and **no golden prime below $1000$
has the electron's class or either tau class** — those generations live in classes that never close in this range
(observation; a class is $\tfrac18$ to $\tfrac14$ of the primes, so the absence of $\sim 4$ expected fenceposts is suggestive,
not decisive). A pattern checked and *refuted*: every golden prime below $400$ has $p \equiv 3 \pmod 4$, but $461$ and
$677$ do not; recorded as a negative. *[theorem-grade for the presence conditions; computation for the $50/50$ and the
fencepost table; identification for the generation reading]*

*The chase: a mass-free selection of the levels (receipts 133, 133b).* Tom asked whether the framework's levels can be
picked out of the tower without the masses. The ingredients the thesis already owns: the golden closure $T^2 + T - 1 \mid
\operatorname{charpoly} B_2(p)$ (Chapter 7 §7.2 — exact at the vacuum, failing at the leptons with the remainder as mass),
the Dirac residue $p \equiv -1 \pmod{12}$ (§7.4), the $E_8$ exponents $H(p) \in \{17, 23, 29\}$ (§4.1.7), and §7.5.7's threefold
uniqueness of $197$, which had been checked only among the four levels. Evaluated at every prime below $400$, together with
tonight's flow invariants: the golden factor divides $\operatorname{charpoly} B_2(p)$ at exactly $\{23, 67, 107, 167, 191, 199,
251, 383\}$. **The vacuum is selected by one rule:** golden closure $\wedge$ balanced surgery (one cell of each force ring,
trace $3 + 1$) $\wedge$ curved phase holds at exactly $\{167, 383\}$, and $167$ is the first; each condition is a pre-existing
notion, two of them computed here for all primes without reference to $167$. The second vacuum-like level, $383$, has
$H = 33 = n_c\beta_0$ — data. **The leptons are reproduced, not selected:** within its $E_8$-exponent class each is unique by
one criterion — $197$ is the only $H = 17$ level at which golden closure fails ($191$ and $199$ close), $263$ the only $H = 23$
level with the Dirac residue, $349$ alone at $H = 29$ — three different criteria, hence a description of the assignment rather
than a principle; every single mass-free rule tried returns $11$–$14$ primes. The flow invariants are necessary conditions all
four levels satisfy — curved, core trace $1$ (the Bekenstein unit kept), sheds drawn from the force rings — and no more.
*Correction, same night (grep before listing gaps):* a mass-free selection principle for the tower **already exists in the thesis**
— Chapter 5 §5.4.5, the curve route: the four FCC point counts select $E_{197}$ uniquely among good-reduction curves, and its point
counts at $167, 263, 349$ factor into framework constants and select the tower *[computation for the counts; identification for the
reading]*; the paragraph above was searching for what §5.4.5 provides. Tonight's corner classes are §5.4.5's Gaussian $2 + 2$ split
($\{167, 263\}$ inert, $\{197, 349\}$ split in $\mathbb Z[i]$) extended by the $\omega$ and $\sqrt{-7}$ conditions, and the flow data
are consistent with the curve route without adding a second principle. *[computation; the "first vacuum" reading is
identification]*

*Theorem P (persistence of negativity shed the leaves; receipt 130).* Write $\bar\kappa_w = \sum_e w_e\kappa_e / \sum_e w_e$ for
the weight-averaged curvature. One step of the normalised flow rescales by $s = 1/(1 - \delta\,\bar\kappa_w)$ exactly
(verified to $10^{-15}$ at every step of every trajectory below), so an edge's share of the total weight changes by
$(1 - \delta\kappa_e)/(1 - \delta\bar\kappa_w)$ — it shrinks iff $\kappa_e > \bar\kappa_w$ — and a self-loop's share changes by
$s$ — it shrinks iff $\bar\kappa_w < 0$. *Hence: if $\bar\kappa_w(n) < 0$ for all $n$, every self-loop decays geometrically and
every loop-free leaf, whose bridge has $\kappa = \mu_u(u) \ge 0 > \bar\kappa_w$ by Lemma L, is shed.* *Proof.* The two
identities and Lemma B. $\square$ The hypothesis, along the exact trajectories: at $167, 197, 263, 349$ the weighted mean
curvature starts at exactly $-3/20, -5/18, -26/99, -13/42$, never exceeds its starting value, and ends at $\kappa^*$; every
leaf bridge is below $10^{-6}$ of the largest weight by steps $1604, 865, 880, 763$. So **at the four framework levels the
shedding of every leaf is a theorem whose one hypothesis is computer-verified with margin $\ge 0.15$**. Two facts keep the
hypothesis honest: it is dynamical, not a sign at $t = 0$ — $107$ starts at $\bar\kappa_w = +1/42$ and ends curved and
shedding, $131$ starts at $-1/8$ and ends flat with nothing shed — so the cycle-rank criterion, not the initial mean, predicts
the end state; and the static prediction "shed iff every incident edge has $\kappa_e(0) \ge \bar\kappa_w(0)$" is close to a
necessary condition (shed $\subseteq$ predicted at $66$ of $70$ primes; exact at $167$, $263$, $349$) but not a sufficient one
(exact at only $21$). The all-prime persistence table (receipt 130b, exact map at all 70 primes): at every one of the $48$ primes whose
weighted mean curvature starts negative it *stays* negative to the stopping point — $48$ of $48$ — and at $68$ of the $70$ it
never exceeds its starting value (the exceptions are $29$, which starts positive, and $131$, which rises from $-1/8$ toward
$-0.0086$ without crossing). Three levels start non-negative and are driven negative, $107, 109, 113$ — the onset primes.
So Theorem P's hypothesis holds, as far as the computed trajectories go, at every prime where it could: **at all $48$
negative-start primes, and at the three onset primes after their crossing, every loop-free leaf is shed** — with one
consequence that is a prediction rather than a confirmation: at $131$ the mean stays negative but tiny, so Theorem P
says its three leaves $\{0, 6, 11\}$ must be shed on a long enough run (rate $\propto 0.0086$), which the convergence test
of receipt 123 stopped too early to see. Receipt 130c ran $131$ and $71$ to $200\,000$ steps, and both questions were
answered at once. *The prediction holds:* the three bridges at $131$ decay monotonically to $4 \times 10^{-6}$, $9 \times 10^{-9}$ and
$9 \times 10^{-5}$ of the largest weight, $\bar\kappa_w$ negative at every one of the $200\,000$ steps. *The criterion survives:*
$\bar\kappa_w$ does not settle at a negative constant but goes to zero from below, $\approx -55/n$, so the fixed point is
Ricci-flat, $\kappa^* = 0$, as $b_1 = 3$ predicts; $71$ behaves the same way. What the two phases differ in is the *rate*: in
the curved phase ($b_1 \ge 4$) the leaves die geometrically, at rate $|\kappa^*| > 0$; in the flat phase ($b_1 \le 3$) they die
algebraically, as a power law, because the margin in Theorem P's hypothesis itself tends to zero. Theorem P holds in both;
the phase controls the rate. In the particle reading of the cycle-rank paragraph this is the difference between a
resonance and a threshold state — a curved level sheds its force-ring cell exponentially, with a width $\propto |\kappa^*|$,
a flat level only as a power law, with no width. *[Theorem P theorem-grade; its hypothesis computation-grade with margin at
the four levels, at $48/48$ negative-start primes, and to $200\,000$ steps at $131$ and $71$; the width reading is identification]*

*The gap under the exact flow — two conventions, and the mirror mode (receipts 135, 135b).* Chapter 15 §15.10.6 and Chapter 7
§7.7.1k0h say the spectral gap *increases* under surgery; the letter to Turok's group said the same of the flow. At the exact fixed
point, with the true eigenvalues of $B_2(167)$ and the fixed-point core as random walks scaled to Perron eigenvalue $3$: the
**upper gap** $3 - \lambda_2$ goes $0.361 \to 0.721$ (surgery alone) $\to 0.880$ (fixed point) — the normalised-Laplacian gap of
Chapter 15's convention, $0.120 \to 0.293$, does increase, and that claim stands. The **absolute gap** $3 - \max|\lambda|$ over
all non-Perron modes, which is the Deligne convention, goes $0.361 \to 0.103 \to 0.059$: the flow drives the most negative
eigenvalue toward $-3$, $-2.549 \to -2.897 \to -2.941$, the mirror of the photon, without reaching it (the core keeps odd cycles,
girth $4$). Deligne's bound does not apply to a reweighted graph, and it is not violated by one. So: the physical gap opens
and the ghost-side mode — the Krein-negative sector of Chapter 11 §11.6.6, Pillar 2 — is driven to the near-mirror of the
massless mode. In the four-derivative language of Turok–Anderson–Herzog–Bateman §5 that is ghost parity emerging at the fixed
point of the gravitational parent, and it is the form the "gap grows" sentence should take when it goes back to them.
*[computation for the spectra; identification for the ghost-parity reading]*

*Where this sits in the literature, and what a proof would need (2026-09-05).* The published theory of the flow this
subsection uses (abstracts read, full papers not — `Refs/notes/ricci_flow_on_graphs_literature_2026-09-05.md`):
Bai–Lin–Lu–Wang–Yau (arXiv:2010.01802) prove existence and uniqueness for the continuous-time normalised Ollivier–Lin–Lu–Yau
flow on weighted graphs and convergence only for star graphs with $\ge 3$ leaves; Bai–Hua–Lin–Liu (arXiv:2509.22140) settle
trees, where the flow reaches zero curvature with positive weights only on caterpillar trees; Lin–Lu–Yau (arXiv:1301.0102)
classify unweighted Ricci-flat graphs of girth $\ge 5$ (paths, $C_{n \ge 6}$, dodecahedral, Petersen, half-dodecahedral — Petersen
has $b_1 = 6$, so the "flat iff $b_1 \le 3$" criterion above is a property of the isogeny graphs under this flow, not of graphs in
general). No monotone functional along the weight flow is known to us or, from these abstracts, to the literature; the W-entropy the
thesis had been citing for that role is the heat-flow entropy (§4.6.6 precision). So the attractor property stands as: Lemmas A, B, L
proved; the fixed point and its local contraction computed; the cycle-rank phase criterion and the leaf law measured at 70/70 and
51/51; the global basin and a Lyapunov quantity open, with the star and tree results as the nearest theorems.

*The Einstein constant across the tower (receipt 126).* $\kappa^*(p)$ at the 63 converged primes decreases from
$-0.218$ at $167$ toward $-0.45$ to $-0.50$ near $400$; the best two-parameter descriptions are $-0.67 + 5.3/\sqrt p$
($R^2 = 0.83$) and $1.00 - 0.24\log p$ ($R^2 = 0.89$, no finite limit), with $1/H$, $1/p$ and $1/|\text{core}|$ fits
giving limits between $-0.43$ and $-0.47$. No model is clean and the $p \to \infty$ limit is not pinned; the
continuum $\Lambda$ is *not* determined by this. Recorded: $\kappa^* = -0.500000$ exactly at $p = 397$ (spread
$2.5 \times 10^{-7}$), a curiosity. *[computation; no claim]*

*Theorem H (the fixed point is a discrete Einstein weighting; receipt 124).* Call a weighting of a graph *Einstein* if its
Ollivier curvature is one constant $\Lambda$ on every edge — the discrete form of $\mathrm{Ric} = \Lambda g$, the vacuum
Einstein equation with cosmological constant. Lemma A says the fixed points of the normalised flow are exactly the Einstein
weightings *[theorem]*. Receipt 124 pins the cell's: the exact map from the Brandt weights converges (relative change
$< 10^{-13}$ at 4125 steps) with the self-loops and dead edges at $0$ — the fixed point is a weighting of the twelve-vertex
core alone — and at it the optimal Kantorovich potentials of every live edge are integers (the transportation polytope is
totally unimodular), so the fixed-point conditions $1 - \langle u_e, \mu_i\rangle - \langle v_e, \mu_j\rangle = \Lambda$
are rational equations in the weights. Newton in 60-digit arithmetic with the potentials fixed gives
$$\Lambda = \kappa^* = -0.217613107814716235233196101520432217246489979\ldots$$
(residual $2\times10^{-61}$; the potentials re-verified optimal at the refined point by exact LP). $\kappa^*$ is therefore an
algebraic number, but not a small one: PARI's `algdep` finds no vanishing polynomial of degree $\le 8$ with coefficients
below $10^{6}$ (the degree-8 candidate has coefficients $\sim 2\times10^6$ and residual $3\times10^{-56}$, consistent with
noise) — it is not a framework constant and no closed form is claimed. The sign is what matters: $\Lambda < 0$, the
anti-de Sitter sign of the near-horizon throat that the attractor flow ends on (FKS's Robinson–Bertotti geometry),
and the value sharpens Chapter 11 §11.6.7's "negatively curved substrate, not Ricci-flat" ($\langle\kappa\rangle \approx
-0.175$ from the older recomputed-$\kappa$ run) to the exact constant. Across the tower the Einstein constant of the core
is $-0.2176, -0.3142, -0.3792, -0.4122$ at $167, 197, 263, 349$ (receipt 123), decreasing with the level — data.
*Precision (receipt 125b):* the constancy is with respect to the ambient distance the flow uses — the full graph's,
with the shed vertices still carrying distance. With the core's intrinsic distance only the three vertex pairs around the
killed triangle edge $(7,8)$ change, and the curvature is $\kappa^*$ on twelve edges, $1.164\kappa^*$ on $(4,5), (5,6)$ and exactly
$2\kappa^*$ on $(7,13), (8,13)$: Einstein everywhere except a scar at the removed triangle. *[computation for the value; theorem for "fixed point $\Leftrightarrow$ Einstein"]*

*Receipt 123b (the fifteen slow primes to 30000 steps).* Only $347$ changes decomposition (five cells shed, all CM);
$71, 131, 367$ still do not meet the $10^{-9}$ test — $71$ and $131$ are within $2\times10^{-3}$ of Ricci-flat on every
edge, where the flow's drive vanishes, and $367$'s decomposition $\{0, 7\}$ is stable; $331$ stops with a curvature spread
of $0.012$ and is recorded as such. With these, receipt 123c counts $97$ shed cells over the 76 primes, all class-number-one
CM. *[computation]*

*What a full proof still needs.* The global basin: that every positive initial weighting reaches this fixed point.
Lemma B reduces it to controlling the curvature ordering along trajectories; Theorem F gives the local contraction;
receipts 121/121b give 42 of 43 starting points across four levels. A global Banach argument would need a contraction
bound for $\Phi$ on the whole simplex in a projective metric, and $\Phi$ is only piecewise smooth (the LP changes
basis where edges die), so that bound, if it exists, is not uniform. *Open.* The honest status of "the surgery is an
attractor flow": Lemmas A–B and Propositions C–D theorem-grade; the fixed point and its local stability
computation-grade; the global statement measured, not proved.

**The golden polynomial survives into the core.** The characteristic polynomial of the
12-vertex core submatrix (rows and columns restricted to the core vertices) factors as

$$\chi_{\text{core}}(T) = (T^2 + T - 1) \cdot Q_{10}(T)$$

where $T^2 + T - 1$ is the orbit-a minimal polynomial with roots $\{1/\varphi, -\varphi\}$, and
$Q_{10}$ is an irreducible degree-10 factor. The golden eigenvalues survive surgery — they are
eigenvalues of BOTH the full $B_2(167)$ and the 12-core. The Hashimoto discriminant
$\Delta_{\text{orbit-a}} = (-1)^2 - 4q = -7$ (Chapter 6 §6.2) is computable entirely from the
core's spectrum. *[computation]* for the factorisation
(`experiments/sage/ch04_substrate/238b_core_effective_action.sage`).

**$\alpha^{-1} = $ UV walks $-$ IR geometry.** The α backbone (Chapter 6 §6.2) is

$$\alpha^{-1}_{\text{backbone}} = \underbrace{N_{B_6}}_{\text{UV: full-graph walk count}} -
\underbrace{|\Delta_{\text{orbit-a}}|}_{\text{IR: core's golden forcing}} = 144 - 7 = 137$$

The cavity $N_{B_6} = 144$ is a global walk count (walks traverse all 15 vertices including the
shed); the frustration $b = 7$ is an IR invariant (the golden polynomial lives in the core).
The fine-structure constant measures how much the full vacuum's walk structure exceeds the
geometric content that the Ricci flow preserves — the modes that are NOT pure geometry. This
is why α is the EM coupling: it counts non-geometric modes. The resolvent trace at
$\beta^* = 137$ splits 29% core / 71% shed — most of the self-energy correction lives in the
UV (shed) vertices. *[computation]* for the resolvent split; *[identification]* for
"$\alpha^{-1}$ = UV $-$ IR."

**The Bekenstein vertex is orbit-a-blind.** Vertex 14 — the unique core vertex with a
surviving self-loop (Tr(core) = 1) — has **zero** orbit-a eigenvector component: both golden
eigenvectors vanish there. The Bekenstein coefficient $1/\sigma_1$ is a **trace property**
(counting endomorphisms), not a chirality property (golden-ratio interference). Entropy counts
microstates; α measures interference. They live in complementary sectors:

| | Bekenstein ($1/\sigma_1$) | Fine structure ($\alpha$) |
|---|---|---|
| vertex | 14 (orbit-a $= 0$) | all (orbit-a carries the derivation) |
| operation | trace (counting) | resolvent (interference / walk sum) |
| sector | IR (core-resident) | UV (needs full graph) |

*[computation]* for the eigenvector vanishing
(`experiments/sage/ch04_substrate/238e_vertex_14_arithmetic.sage`).

This "trace, not operator" split is the discrete face of Witten 2026's holographic result
that the Ryu-Takayanagi area is a *function* on quantum states, not an area *operator*
[@witten2026]: a central area operator cannot be defined in continuum perturbative gravity
(smearing on the codimension-2 surface is UV-divergent), but it is well-defined as a
**finite-dimensional-matrix trace** — exactly what $\operatorname{Tr}(\text{core})$ is here.
The framework's Bekenstein-from-trace-split and Witten's area-as-state-function are the
discrete and holographic-QEC faces of one statement (Chapter 12 §12.4.1). *[identification]*

**Particles are the UV vertices the flow strips.** The cascade surgery table (§4.6.6) shows
that each particle prime sheds $q = 2$ vertices: the electron ($p = 197$) flows to core = 15
(the vacuum graph's vertex count); the muon ($p = 263$) to core = 21 = $n_c \cdot b$ (the
vacuum core's determinant); the tau ($p = 349$) to core = 27 = $n_c^3$ (the full vacuum
determinant). The electron IS the vacuum geometry plus $q = 2$ vertices of kinematic
structure — those 2 vertices carry the mass, the Dirac propagation, the particle identity.
Strip them (run to IR) and you recover the vacuum. Mass is UV structure; the binary flip
$q = 2$ is what distinguishes a particle from empty space. The tau saturates the gravitational
determinant (core = $n_c^3 = 27 = |\det B_2(167)|$), connecting the heaviest lepton to the
gravitational scale $\alpha_G = \varphi^{-214} \cdot 25/27$. *[computation]* for the cascade
surgery data; *[identification]* for the particle-as-UV-structure reading.

**Note (2026-06-21, post-computation):** The claim "the electron IS the vacuum geometry" above
is overclaimed. Computation (`238b_core_effective_action.sage`) shows core(197) ≠ B₂(167):
det = −4 (not −27), trace = 0 (not 4), golden polynomial T²+T−1 does NOT divide core(197)'s
charpoly, graphs are not isomorphic (21 vs 19 edges). The vertex-count match (both 15) is
numerical only. §4.6.6's caveat ("Russian dolls does not hold as graph embedding") applies.
What IS structural: all particle primes shed exactly q = 2 anomalous-multiplicity vertices.

**The core's resolvent saddle sits at $Z_A$.** The 12-core submatrix's resolvent
$\operatorname{Tr}[(zI - B_{\text{core}})^{-1}] = 1$ has its saddle at $z^* \approx 12.31
\approx Z_A$. On the full graph, the Banach saddle is at $\alpha^{-1} = 137$. The RG flow /
Ricci flow runs the effective coupling from UV ($\sim 137$, weak) to IR ($\sim 12$, strong) —
a ratio $137/12.3 \approx 11.1 \approx \beta_0^{(n_f=3)}$. The Ricci flow IS the QCD running,
viewed geometrically: the coupling strengthens as the flow compresses the graph from 15 to 12
vertices. At the IR fixed point, the effective scale is the kissing number itself.
*[computation]* for the saddle; *[identification]* for the running-coupling reading.

**W-monotonicity is universal — the second law holds at every prime.** The Münch W-entropy is
monotone non-increasing on $B_2(p)$ for all 18 primes tested (cascade, particle, and 12
control primes with $\dim \leq 25$). The chain
Deligne $\Rightarrow$ Ramanujan $\Rightarrow$ $\lambda_1 > 0$ $\Rightarrow$ W-monotone
is a consequence of all $B_2(p)$ being Ramanujan (Pizer 1990), so universality is expected —
but this is the first computational verification across multiple levels. The arrow of time and
the second law are not fine-tuned to $p = 167$; they are generic to the arithmetic of
supersingular isogeny graphs. The same mechanism that resolves Poincaré ($d = 3$
geometrization via W-monotonicity) operates at every prime. *[computation]* for the 18-prime
verification (`experiments/sage/ch04_substrate/238d_W_entropy_cascade.sage`); *[theorem]* for
each link in the chain (Deligne 1974; Pizer 1990; Bauer-Horn-Lin-Lippner-Mangoubi-Yau 2015;
Münch 2017).

**The Fano partition IS the trace partition.** The gauge/matter Fano partition of Chapter 8
§8.5.2 is $b = n_c + \sigma_1 = 3 + 4$: three gauge lines through the horizon (propagating)
plus four matter lines not through (trapped). After surgery: shed trace = 3 = $n_c$ (the gauge
lines leave), core trace = 1 (one matter unit survives geometrically out of $\sigma_1 = 4$).
The Ricci flow PRODUCES the gauge/matter split that Chapter 8 assumes.

**The photon deforms on curved spacetime.** On the full 3-regular graph, the photon is the
constant eigenvector: $B \cdot \mathbf{1} = 3 \cdot \mathbf{1}$ (Goldstone mode, translation
invariance, exactly massless). The 12-core is NOT regular — four vertices have degree 2,
eight have degree 3. The constant vector is no longer an eigenvector; the Perron eigenvalue
drops from 3 (flat) to 2.833 (curved). The photon on the IR geometry is the deformed Perron
vector, concentrated at the degree-3 vertices (less curvature). This is photon propagation on
curved spacetime: the mode follows geodesics, avoiding curvature concentrations, acquiring a
gravitational frequency shift $\delta\lambda/\lambda \propto (3 - 2.833)/3 = 5.6\%$. The shift
vanishes on the full (flat, regular) graph — as it should: no gravity, no redshift.
*[computation]* for the core spectrum; *[identification]* for the gravitational-shift reading.

**The Poincaré mechanism is universal, the S³ topology is specific.** W-monotonicity (the
engine of Perelman's proof) holds at every prime — so the mechanism that resolves 3-manifold
topology operates generically on supersingular graphs. But $p = 167$ is the UNIQUE cascade
prime with positive core determinant ($+21$, vs negative at all other levels). The S³
coordination shell (the cuboctahedron) emerges specifically at the vacuum because only the
vacuum's IR geometry is "well-oriented" (positive-determinant, no parity obstruction). Other
levels converge under Ricci flow, but their cores have $\det < 0$ — the topology is
different. **The mechanism is universal; the specific S³ output is the vacuum's privilege.**

**Gravity and EM are one flow in two phases.** Running iterated surgery on every cascade and
particle prime reveals a universal two-phase pattern: **Phase 1 (gravity):** the flow compresses
the graph, shedding vertices. This is irreversible, topological, produces spacetime from
arithmetic. **Phase 2 (EM):** the surviving core **breathes** — edge weights oscillate between
positive and negative curvature directions, but the graph never disconnects. This is the
jitterbug of §4.3.2: the cuboctahedron flexes continuously between icosahedral (shear) and
octahedral (compression) without breaking. The topology is frozen; the geometry lives.

Every prime exhibits the same pattern: one compression, then eternal breathing. The compression
is finite (one round of surgery); the breathing is infinite (the core oscillates forever).
The core sizes at which each prime stabilises are framework integers:

| $p$ | role | compression chain | breathing core | reading |
|---|---|---|---|---|
| $23$ | seed | $3 \to 2$ | $2$ | $q$ |
| $67$ | spacetime | $6 \to 6$ | $6$ | $Z_B$ (already stable) |
| $107 = n_e$ | electron depth | $10 \to 10$ | $10$ | $T_4$ (already stable) |
| $\mathbf{167}$ | **vacuum** | $\mathbf{15 \to 12}$ | $\mathbf{12}$ | $\mathbf{Z_A}$ |
| $197$ | electron | $17 \to 16$ | $16$ | $2\operatorname{rank}(E_8)$ |
| $263$ | muon | $23 \to 21$ | $21$ | $n_c \cdot b$ |
| $349$ | tau | $29 \to 27$ | $27$ | $n_c^3$ |

The spacetime and electron-depth primes ($p = 67, 107$) are already at their breathing fixed points —
pure EM, no gravity compression needed. The vacuum ($p = 167$) compresses once ($15 \to 12$)
and then breathes: the cuboctahedron is the saddle from which the jitterbug runs. The particle
levels each compress once (shedding $q = 2$) and then breathe at their core size.

This is why gravity is an event (collapse, singularity, the arrow of time) and EM is a field
(oscillation, wave, time-reversal symmetric): gravity is Phase 1 (irreversible topology change),
EM is Phase 2 (reversible geometric oscillation). They are not two forces — they are two phases
of one flow on one operator. The jitterbug of §4.3.2 is Phase 2 viewed geometrically; the
dimensional reduction of §4.6.1 is Phase 1 viewed physically. The Ricci flow unifies them.
*[computation]* for the iterated surgery across all primes
(`experiments/sage/ch04_substrate/238_cascade_jitterbug.sage`); *[identification]* for the
gravity/EM two-phase reading.

**Confinement is the permanence of Phase 1 — the Ricci flow outruns the
heat.** The Ricci flow decay rate for the core↔shed bridge edges is
$\varepsilon = 0.653$ (converged at $dt = 0.001$, $R^2 = 0.9997$ exponential
fit; receipt 241). The heat-kernel spectral gap is $\lambda_1 = 0.120$. The
ratio

$$\frac{\varepsilon}{\lambda_1} = \frac{0.653}{0.120} = 5.4$$

is the **confinement number**: the geometric compression (Ricci flow →
surgery → cuboctahedron) runs $5.4 \times$ faster than thermal
equilibration (heat kernel → uniform distribution). This ratio determines
whether the universe has structure or is featureless.

If $\varepsilon/\lambda_1 < 1$, the heat would equilibrate before geometry
could form. Every initial perturbation would dissipate before the Ricci flow
could compress it into a localised excitation. No particles, no confinement,
no matter — just a thermal bath at every scale. But at $\varepsilon/\lambda_1
= 5.4$, **geometry wins the race**: the cuboctahedron crystallises as the IR
fixed point before the heat kernel can wash it away. The flow closes the
bridge edges exponentially (Tosatti-Weinkove-Yang's Theorem 1.1 guarantees
this is the only long-time behaviour for the topology), and the shed vertices
become permanently localised excitations on the frozen geometry.

The mechanism, step by step:

1. **The flow starts.** All 19 edges have equal weight. The curvature
   distribution $\kappa \in \{-2/3, -1/3, 0, +1/3\}$ biases the flow:
   positively-curved edges (the triangle, the EM/shear modes) **shrink**;
   negatively-curved edges (the bottleneck bridges, the compression modes)
   **grow**.

2. **The bridge edges collapse.** The three core↔shed edges — $(0,1)$ with
   $\kappa = +1/3$, $(2,11)$ and $(9,12)$ with $\kappa = 0$ — lose weight
   exponentially. The positively-curved bridge $(0,1)$ collapses $30 \times$
   faster than the zero-curvature bridges: at $t = 10$, $w(0,1) = 0.000\,18$
   vs $w(2,11) = 0.005\,2$. Positive curvature is the engine; the
   normalisation (preserving total weight) redistributes the lost weight to
   the negatively-curved edges, making the process **self-reinforcing**.

3. **The cuboctahedron locks in.** At $t \approx 5$ ($\sim 8$ Ricci-time
   units), the core↔shed weight has dropped below $1.4\%$ of total. The
   12-vertex core carries $>98\%$ of the weight. Its geometry is frozen —
   the edge weights within the core have stabilised to their breathing fixed
   point. The flow has **produced the FCC cuboctahedron from the arithmetic**.

4. **The shed vertices are confined.** The three shed vertices
   $\{0, 11, 12\}$ are now connected to the core by edges of negligible
   weight. They cannot propagate freely — the bridge is closed. Each shed
   vertex carries one unit of trace: $\operatorname{Tr}(\text{shed}) = 3 =
   n_c$. The three confined degrees of freedom ARE the color charges. They sit
   ON the cuboctahedral geometry but cannot escape into it — the bridge edges
   that would carry them have been killed by the flow.

5. **Phase 2 cannot reopen the bridges.** The breathing mode (Phase 2 = EM)
   oscillates the edge weights within the core — the jitterbug
   $\text{cuboctahedron} \leftrightarrow \text{icosahedron}$ flexes the core
   geometry continuously. But it never regenerates the collapsed bridge edges.
   The topology change of Phase 1 is permanent. **Confinement is
   irreversible** — not because of a potential barrier, but because the Ricci
   flow has removed the topology that would carry deconfinement.

**The confinement number $\varepsilon/\lambda_1 = 5.4$ has a geometric
reading.** The three ingredients are:

- $\varepsilon = 0.653$: the curvature-driven Ricci flow rate, which depends
  on the curvature distribution of ALL edges (not just the bridges). The
  flow is faster than any single edge's bare decay because the normalisation
  produces geometric amplification: weight lost by shrinking edges is
  redistributed to growing edges, which amplifies the curvature contrast,
  which further accelerates the shrinking edges. This feedback loop is the
  discrete version of TWY's maximum-principle argument (Chapter 15 §15.10.7).

- $\lambda_1 = 0.120$: the heat-kernel mixing rate, which is the spectral gap
  of the graph Laplacian $L = I - P$. This is the rate at which a point mass
  spreads to the uniform distribution — purely diffusive, no curvature
  feedback.

- The ratio $\varepsilon/\lambda_1 = 5.4$: the geometric acceleration of
  Ricci flow over diffusion. On the specific graph $B_2(167)$, the curvature
  feedback amplifies the compression by a factor of $5.4$. Both $\varepsilon$
  and $\lambda_1$ depend on the graph's spectrum and the curvature
  distribution — i.e. on the walk counts $\sigma_k$ and the Brandt matrix
  entries — which are arithmetic data. **The confinement number is an
  arithmetic invariant of the quaternion algebra $\mathcal{O}_{167}$.**

The closest framework ratio to $\varepsilon$ is $S/(Z_B + S/n_c) = 5/(6 +
5/3) = 15/23$ (within $0.08\%$ of the converged value). Whether this is exact
or a near-miss requires analytical derivation of the Ricci flow's fixed-point
rate on cubic Ramanujan graphs — an open problem. If exact, the confinement
rate is the class number $H(167) = 15$ divided by the seed prime $p_1 = 23$ —
the vacuum dimension over the cascade's starting point, which would close a
loop between the IR geometry (15-vertex surgery) and the UV cascade origin
(the $d = 3$ rung at $p = 23$). *[computation]* for $\varepsilon$ and
$\varepsilon/\lambda_1$ (`experiments/sage/ch04_substrate/241_twy_exponential_decay.sage`,
`241b_twy_thermal_connection.sage`); *[identification]* for the confinement
reading and the $15/23$ near-match.

**The Boltzmann constant from one helical turn.** The thermal IR fixed point
(Chapter 15 §15.11) sits at depth $L_8 = 47 = $ the eighth Lucas number.
The Ricci flow at rate $\varepsilon$ strips degrees of freedom from UV to IR;
the $W$-entropy (the discrete Zamolodchikov $c$-function) decreases
monotonically. The time for the flow to suppress a mode by $\varphi^{-47}$
(the thermal suppression factor) is

$$t_{\text{thermal}} = \frac{47 \cdot \ln\varphi}{\varepsilon}
= \frac{L_8 \cdot \ln\varphi}{\varepsilon}$$

If $\varepsilon \approx 30/47 = h(E_8)/L_8$ (within $2.2\%$ of the converged
value — a coarser match than $15/23$, but carrying a different physical
story), then

$$t_{\text{thermal}} = \frac{47^2 \ln\varphi}{30} = \frac{L_8^2 \ln\varphi}{h(E_8)}$$

and $L_8 \cdot \varepsilon = h(E_8) = 30$: the thermal depth times the Ricci
flow rate equals the $E_8$ Coxeter number. The Coxeter number is the helical
period of the pentagon-hexagon frustration ($360°/12° = 30$ hexagonal layers
per full helical turn, §4.3.7). So the Boltzmann constant's exponential
suppression $\varphi^{-47}$ would measure the gravitational compression
accumulated over **one helical turn** of the $E_8$ frustration at the Ricci
flow rate — the thermal depth is the time cost of one full frustration cycle.

The two candidate expressions ($\varepsilon = 15/23$ at $0.08\%$ vs
$\varepsilon = 30/47$ at $2.2\%$) are distinct: $15/23 \neq 30/47$
($0.6522 \neq 0.6383$). The data favours $15/23$, but the $30/47$ reading
carries a cleaner physical narrative (thermal depth $=$ helical period /
Ricci flow rate). Both are *[identification]*-grade pending an analytical
derivation of $\varepsilon$ from the graph's spectrum.

### 4.6.8 The Miller planes and the color second law {#sec:miller-planes-shannon}

The 12-vertex breathing core of §4.6.7 carries a (4,4,4) tripartition into three
**Miller planes** — independent sets of $\sigma_1 = 4$ vertices each. The partition is not
unique (there are 24 distinct ones, up to color permutation), but every valid (4,4,4) coloring
reveals the same quantitative structure.

**The three planes.** One representative partition:

| plane | vertices | reading |
|---|---|---|
| P0 (red) | $\{1, 4, 7, 10\}$ | $\sigma_1 = 4$ vertices |
| P1 (green) | $\{2, 3, 5, 13\}$ | $\sigma_1 = 4$ vertices |
| P2 (blue) | $\{6, 8, 9, 14\}$ | $\sigma_1 = 4$ vertices |

The inter-plane edge counts are $(6, 5, 5)$: P0$\leftrightarrow$P1 has $Z_B = 6$ edges,
P0$\leftrightarrow$P2 and P1$\leftrightarrow$P2 each have $S = 5$. Total inter-plane edges:
$6 + 5 + 5 = 16 = \sigma_1^2$. The coupling ratio between the strongly-coupled pair and the
others is $Z_B/S = 6/5$ — the Kerr horizon shadow ratio of §4.1.4. One pair of colors
couples more strongly than the other two, breaking the perfect SU(3) to the physical pattern.
*[computation]* (`experiments/sage/ch04_substrate/238_quarks_colors_note.md`).

**Quarks are orbit-b modes on Miller planes.** Each orbit-b eigenvector of $B_2(167)$
preferentially localises on one plane: $\lambda = -1.189$ concentrates $37\%$ on P0 ("red"),
$\lambda = -1.326$ concentrates $37\%$ on P1 ("green"), $\lambda = -0.068$ concentrates $26\%$
on P2 ("blue"). The orbit-b eigenvectors ARE the quark modes, with color assignment determined
by their geometric localisation on the Miller planes of the surgery core. The quarks are not put
in — they are the orbit-b spectrum projected onto the three independent sets of the cuboctahedral
core. *[computation]* for the eigenvector weight distribution; *[identification]* for the
quark reading.

**The color Markov chain and the Shannon second law.** Coarse-graining the 12-vertex core to
its 3-color partition defines a $3 \times 3$ Markov chain with transition matrix
$T_{ij} = (\text{inter-plane edges } i \leftrightarrow j) / (\text{total edges from plane } i)$.
This chain has:

- **Spectral gap $= 1.455$** — the color mixing rate
- **Stationary distribution $\pi = (11/32,\, 11/32,\, 10/32)$** — NOT uniform; P2 (blue) has
  $2.1\%$ less weight than P0 and P1

The spectral gap gives a **second law for color** that does not use Deligne:

$$D(\mathbf{p}_t \,\|\, \boldsymbol{\pi}) \leq e^{-2\,\Delta_{\text{color}}\,t}\;
D(\mathbf{p}_0 \,\|\, \boldsymbol{\pi})$$

For ANY initial color distribution $\mathbf{p}_0$, the KL divergence from equilibrium
decreases exponentially at rate $2\Delta_{\text{color}} = 2.91$. This uses only:
(i) the (4,4,4) partition exists (graph coloring); (ii) the inter-plane coupling is connected
(gap $> 0$); (iii) standard Markov chain theory. No Ramanujan bound, no modular forms, no
Deligne. It is a COARSER second law than the W-monotonicity of §4.6.6 (3 color states vs
15 vertex states), but it has a completely independent proof.

**The color chain mixes $Z_A$ times faster.** The ratio of the color spectral gap to the
full-graph spectral gap is

$$\frac{\Delta_{\text{color}}}{\lambda_1(\text{full})} = \frac{1.455}{0.120} = 12.1 \approx Z_A$$

A quark changes color $Z_A = 12$ times faster than the full vacuum thermalises. The kissing
number IS the color acceleration factor — the ratio of the coarse-grained (color) entropy
production rate to the fine-grained (vertex) rate. The color mixing time
$1/\Delta_{\text{color}} = 0.6875 = 11/16 = \beta_0/\sigma_1^2$ — the matter prime over the
trace squared. *[computation]* for the eigenvalues and mixing rates; *[identification]* for the
$Z_A$ ratio and $\beta_0/\sigma_1^2$ readings.

**Two routes to the second law, one operator.**

| | Deligne route (§4.6.6) | Shannon route (this section) |
|---|---|---|
| states | 15 vertices | 3 color planes |
| entropy | Münch W-functional | Shannon $H(\mathbf{p})$ |
| mechanism | spectral gap $\lambda_1 = 0.120$ | color gap $\Delta = 1.455$ |
| proof | Deligne $\Rightarrow$ Ramanujan $\Rightarrow$ Li-Yau | graph coloring $\Rightarrow$ Markov mixing |
| rate | $2\lambda_1 = 0.240$ | $2\Delta = 2.91$ |
| what it says | all modes thermalise | colors thermalise $Z_A \times$ faster |

The fine-grained route needs arithmetic geometry (Deligne's theorem). The coarse-grained route
needs only graph theory (a valid 3-coloring with connected inter-plane coupling). Both reach the
same conclusion — entropy increases — but at different scales and through different mathematics.
The Ricci flow on $B_2(167)$ has a 15-state thermodynamics AND a 3-state thermodynamics, and the
3-state version runs $Z_A$ times faster. *[theorem]* for the Markov mixing bound;
*[computation]* for the specific gap and mixing time; *[identification]* for the $Z_A$ ratio.

---

### 4.6.9 The Schwarzschild metric in the Hecke profile — every level is a black hole (2026-06-29) {#sec:schwarzschild-hecke-profile}

Sections 4.6.6–4.6.8 derived gravity as the Ricci *flow* of $B_2(167)$. There is a second,
independent realisation of general relativity in the same operator — not in the flow of the
Brandt graph but in its **Hecke profile**, the table of every Hecke operator $T_q$ ($q$ prime)
acting on the Brandt module $\mathrm{BrandtModule}(p)$. Tabulating that profile for all seven
framework primes (Sage `04_substrate/sage/44_hecke_profile_167_vs_197.sage`,
`48_hecke_profile_all_framework_primes.sage`) shows the **Schwarzschild metric in the spectral
data**, and singles out the vacuum prime $167$ as the most Lorentzian level of the tower. This
sharpens §4.5.6 (the Atkin–Lehner involution as the CPT mirror) and is the discrete counterpart
of the "Schwarzschild from the Hecke ladder" construction of Chapter 11
(Sage `11_qm_brandt_arithmetic/sage/15_horizon_from_hecke_depth.sage`,
`16_full_schwarzschild_from_hecke.sage`).

**Two axes, two halves of the metric.** A Hecke profile is two-dimensional: one varies the Hecke
frequency $q$ (the *force* — $q = 2$ EM, $3$ strong, $5$ weak, $7$ gravity, §4.5.2c) and the
level $p$ (the *mass* — the cascade and lepton primes). General relativity splits cleanly across
the two axes *[identification]*:

- **The $q$-axis carries curvature.** The Weyl–Ricci decomposition $R(q) = (q^2 - 3q + 1) +
  \mathrm{Norm}(a_q)$ and the angular deficit $\varphi^2 - q$ (§4.5.2c) depend on $q$ only — they
  are identical at every level. Curvature is a function of *which force*.
- **The $p$-axis carries the metric signature and the horizon.** The Krein index $\mathrm{idx} =
  n_+ - n_-$ of $T_q$ is the local Lorentzian signature, and it changes with depth: net-positive
  in the far field, flipping at a horizon, collapsing at the singularity. Signature is a function
  of *which level*.

**The Schwarzschild lapse is the Ramanujan gap.** Writing $\Delta(q) = (\sqrt q - 1)^2$ for the
Ramanujan / Yang–Mills spectral gap (Chapter 9 §9.1; the `gap` column of the profile), the
framework reads the redshift factor as $g_{00}(q) = 1 - \Delta(q)/\Delta(q_H)$ with a horizon at
$q_H$ (Sage `…/15_horizon_from_hecke_depth.sage`): $g_{00} \approx 1$ in the far field (small $q$,
time flows freely), $g_{00} = 0$ at the horizon, and $g_{00} < 0$ in the interior, where time and
radius swap roles — exactly the Schwarzschild interior. The clean *intrinsic* horizon is the
first prime at which the Krein index changes sign (the signature flip), with no reference scale
to choose. *[identification]* for the $g_{00}$ reading; *[computation]* for the gap values.

**The profile across the framework tower** (Sage `45`, every prime $q \le 47$ plus $q = p$):

| $p$ | level | $\dim$ | $T_2$ sig $(n_+,n_-)$, idx | horizon $q_H$ | exterior | $W_p$: fixed / swaps |
|---|---|---|---|---|---|---|
| $23$ | seed | $3$ | $(2,1)$, $+1$ | $11$ | $4$ | $3 / 0$ |
| $67$ | spacetime | $6$ | $(3,3)$, $0$ | $2$ | $0$ | $2 / 2$ |
| $107$ | $n_e$ | $10$ | $(5,5)$, $0$ | $2$ | $0$ | $6 / 2$ |
| $\mathbf{167}$ | **vacuum** | $15$ | $(8,7)$, $+1$ | $\mathbf{17}$ | $\mathbf{6}$ | $11 / 2$ |
| $197$ | electron | $17$ | $(9,8)$, $+1$ | $7$ | $3$ | $5 / 6$ |
| $263$ | muon | $23$ | $(11,12)$, $-1$ | $2$ | $0$ | $13 / 5$ |
| $349$ | tau | $29$ | $(15,14)$, $+1$ | $13$ | $5$ | $7 / 11$ |

**Every level is a black hole.** All seven primes show the same Schwarzschild profile: a Lorentzian
exterior (net-$+$ idx) $\to$ a horizon (first idx $\le 0$) $\to$ an interior $\to$ the $q = p$
singularity, where the operator collapses to the Atkin–Lehner involution (edge density $\sim 2\%$,
diameter $1$). This is the spectral face of §4.1: every cell is an extremal Kerr black hole, and
the Hecke profile of each level is its Schwarzschild exterior. *[computation]* (the profiles);
*[identification]* (the black-hole reading).

**The vacuum is the most Lorentzian level.** The exterior length — the number of consecutive Hecke
shells holding a net-positive signature before the horizon flip — is largest at $p = 167$: the
vacuum keeps a clean one-time signature through $q = 2, 3, 5, 7, 11, 13$ (six shells) before
flipping at $q = 17$. No other framework prime stays Lorentzian as far. The vacuum sits *deepest
outside its own horizon*. *[computation]*

**Time lives at the cascade endpoints.** Among the cascade $\{23, 67, 107, 167\}$ a Lorentzian
exterior exists only at the endpoints — the seed (idx $+1$) and the vacuum (idx $+1$). The interior
cascade primes $67$ (spacetime) and $107$ ($n_e$) have Krein index $0$ at $q = 2$ and flip at
$q = 2$ itself: the §4.1.3b statement that "the spacetime prime $67$ is literally timeless" read
off the profile. The $T_2$ Krein index $+1$ at the time-bearing primes *is* the single Lorentzian
time direction — $n_+ = n_- + 1$, one excess timelike mode, the one time of $(3{+}1)$ spacetime.
*[computation]* for the indices; *[identification]* for the time reading.

**The muon is CPT-flipped.** Among the lepton levels, the electron ($197$) and tau ($349$) carry
idx $+1$, but the muon ($263$) alone carries idx $-1$ — one *anti*-timelike mode. The second
generation is the unique level with reversed Krein orientation, a possible spectral face of the
generation structure. *[identification, open]*

**The singularity is a class number.** At $q = p$ the Hecke operator is the Atkin–Lehner
involution $W_p$ ($W_p^2 = I$, verified; Sage
`04_substrate/sage/49_atkin_lehner_class_number_and_golden.sage`). As a permutation of the $H(p)$
supersingular curves it has $\mathrm{fixed} = \mathrm{Tr}\,W_p$ fixed points and $\mathrm{swaps} =
(H(p) - \mathrm{fixed})/2$ transpositions (the $-1$ eigenvalues), with $\mathrm{edges} =
\mathrm{swaps}$ at every level (a clean involution). The fixed-point count is the **Deuring count
of $\mathbb{F}_p$-rational supersingular $j$-invariants** — the curves stable under Frobenius —
given by
$$\mathrm{Tr}\,W_p \;=\; \#\{\,j \in \mathbb{F}_p : j \text{ supersingular}\,\} \;=\;
\begin{cases} \tfrac12\,h(-4p), & p \equiv 1 \!\!\pmod 4,\\[2pt]
\tfrac12\big(h(-p) + h(-4p)\big), & p \equiv 3 \!\!\pmod 4.\end{cases}$$
The Brandt trace, the class-number formula, and a direct enumeration of supersingular $j \in
\mathbb{F}_p$ agree at every framework prime (Sage `46`, triple-verified) — and every count is a
framework constant:

| $p$ | level | $\mathrm{Tr}\,W_p$ | class-number value | framework |
|---|---|---|---|---|
| $23$ | seed | $3$ | $(h(-23)+h(-92))/2 = (3+3)/2$ | $n_c$ |
| $67$ | spacetime | $2$ | $(h(-67)+h(-268))/2 = (1+3)/2$ | $q$ |
| $107$ | $n_e$ | $6$ | $(h(-107)+h(-428))/2 = (3+9)/2$ | $Z_B$ |
| $\mathbf{167}$ | **vacuum** | $11$ | $(h(-167)+h(-668))/2 = (11+11)/2$ | $\beta_0$ |
| $197$ | electron | $5$ | $h(-788)/2 = 10/2$ | $S$ |
| $263$ | muon | $13$ | $(h(-263)+h(-1052))/2 = (13+13)/2$ | $N_+$ |
| $349$ | tau | $7$ | $h(-1396)/2 = 14/2$ | $b$ |

The vacuum's fixed count is $\beta_0 = 11 = h(-167)$ exactly — the same class number that §4.1.9
identifies as the Moore BPS-attractor count $N(D) = h(D)$, whose lepton-level sum is the
class-number chord $\sum h_p = 48 = |\Phi(F_4)|$. **The singularity of each black-hole level is
governed by the class number of the imaginary-quadratic order at that level, and those class
numbers are the framework's integers** $\{n_c, q, Z_B, \beta_0, S, N_+, b\}$ — one per level.
*[theorem]* for the Deuring formula and $W_p^2 = I$; *[computation]* for the values;
*[identification]* for the framework-constant labels.

**The arrow sector is golden at the golden levels.** The $W_p = -1$ eigenspace — the swaps, the
CPT-antisymmetric modes that §4.5.6 reads as the arrow of time — is $T_2$-invariant (the Brandt
matrices commute). Restricting $T_2$ to it and reading the characteristic polynomial (Sage `46`):

| $p$ | level | $\dim(W{=}{-}1)$ | $\chi(T_2 \mid W{=}{-}1)$ | golden? |
|---|---|---|---|---|
| $23$ | seed | $0$ | — ($W_{23} = I$) | — |
| $67$ | spacetime | $2$ | $T^2 + 3T + 1$ (roots $-\varphi^2, -1/\varphi^2$) | golden field |
| $107$ | $n_e$ | $2$ | $T^2 + T - 1$ | **orbit-a** |
| $\mathbf{167}$ | **vacuum** | $2$ | $T^2 + T - 1$ | **orbit-a** |
| $197$ | electron | $6$ | $(T+2)(T^5 - 5T^3 + T^2 + 3T - 1)$ | no |
| $263$ | muon | $5$ | $T^5 + 2T^4 - 3T^3 - 6T^2 + 1$ | no |
| $349$ | tau | $11$ | degree-$11$ (irreducible $\times\,$linear) | no |

The arrow sector is golden precisely at the golden cascade primes and nowhere else. At the vacuum
($167$) **and** at the electron-depth prime ($107$) it is *exactly* the orbit-a golden pair
$\{1/\varphi, -\varphi\}$ (the polynomial $T^2 + T - 1$); at the spacetime prime ($67$) it is the
golden-conjugate pair $\{-\varphi^2, -1/\varphi^2\}$ (the same field $\mathbb{Q}(\sqrt5)$, the
squared eigenvalues); the seed has no arrow sector ($W_{23}$ is the identity — all three curves
are $\mathbb{F}_p$-rational). The three non-golden lepton levels carry non-golden arrow sectors.
This refines §4.5.6's vacuum-only statement: **the orbit-a golden pair is the arrow of time at
both the vacuum and the electron-depth rung**, and the golden field $\mathbb{Q}(\sqrt5)$ organises
the whole cascade's antisymmetric sector. *[computation]* (the restrictions, exact).

**What this adds.** Gravity now appears in $B_2(167)$ two independent ways: as the *Ricci flow*
that compresses the graph to the cuboctahedron (§4.6.6, the dynamics) and as the *Schwarzschild
metric* read off the Hecke profile (this section, the kinematics) — flow versus metric, meeting at
one operator. The $q = p$ singularity ties the black-hole reading to the class-number arithmetic
of §4.1.9 (the Moore attractor count) and the CPT mirror of §4.5.6 (the arrow as the golden pair);
the $q$-axis curvature ties it to Chapter 11's emergent general relativity. *[identification]*

**Open threads.** (i) The fixed-point counts are now *forced* as class numbers (Deuring), but
*why the class numbers $h(-p)$ at the framework levels are themselves framework constants* is the
deeper level-selection question of Chapter 5 §5.4. (ii) The muon's reversed Krein orientation
(idx $-1$) and its relation to the generation structure is open. (iii) An intrinsic derivation of
the $g_{00}$ horizon $q_H$ from the metric (rather than the signature-flip proxy). (iv) The
profiles here are capped at $q \le 47$ plus $q = p$; the exteriors and the singularity are
complete, but the deep-interior rows ($47 < q < p$) are not tabulated.

---

## 4.7 Forward connection — the substrate feeds the operator {#sec:ch4-forward}

We close Chapter 4 by stating what the substrate hands forward to Chapter 5 and
beyond.

The substrate is geometric: 8D extremal Kerr cells, packed on $E_8$, jitterbugging
between shear (EM) and compression (gravity), with the dimensional cascade
$24 \to 16 \to 8 \to 3+1$ producing the framework integers $\{3, 7, 11\}$ and
$\{4, 8, 12\}$ from spin and vertex counts. The 2D horizon of the descending bulk
is where the **discrete arithmetic operator** lives — and that operator is the
Brandt matrix $B_2(167)$ of Chapter 5.

The bridge is the cell's ambient $\mathbb C^4$: its unit sphere is a squashed $S^7$ with $\mathbb{CP}^3$ base,
$\mathrm{SU}(4)$ isometry, first non-trivial Laplace mode of dimension 15 (the $d = 8$ horizon itself is $S^6$, §4.1.4c). The 15
supersingular curves at level 167 are this 15. The continuous ambient geometry of
the cell and the discrete spectrum of $B_2(167)$ are two faces of one object — and
Chapter 5 makes that operator precise.

Specifically, the substrate supplies to Chapter 5:

- **The dimension 15** (cell horizon first Laplace mode = supersingular curve count).
- **The golden ratio** (cell extremality $1/\sqrt{5}$ = orbit-a eigenvalues
  $\{1/\varphi, -\varphi\}$).
- **The three colors** (cell spins = Miller planes = orbit structure).
- **The $[111]$ axis** (bulk spin = photon = Eisenstein eigenvector $\lambda = 3$).
- **The framework integers** $\{3, 7, 11\}, \{4, 8, 12\}$ (spin/vertex tower).
- **The cavity backbone $144 = Z_A^2$** (Elser-Sloane central shell = $N_{B_6}$,
  the cavity lock that forces 167).

Chapter 5 takes these and builds the operator. Chapter 6 takes the operator and
derives $\alpha$. The substrate is the ground; the operator is the dynamics; the
constants are the spectrum.

### 4.7.1 The prime-spacing rotation IS the substrate's vibration — and it connects the physics to RH {#sec:prime-spacing-substrate}

The deepest connection the substrate makes forward is not to any single chapter but to
**the arc from $\alpha$ through the QED precision ladder to the Riemann hypothesis**. The
connection runs through one object: the **prime-spacing rotation vector**
$\gamma_i = \log(p_k/p_i)/\log p_k$ that emerges from the Beatty reduction of the comma
discrepancy (Chapter 14, receipt `154`; `proof_comma_uniformity.md` Theorem 1).

**The object.** The signed comma discrepancy $D(H)$ — the Liouville-signed count of
near-coincidences among prime powers — is EXACTLY a Birkhoff sum of a step function
(the parity character $\chi(a) = (-1)^{\lfloor \gamma \cdot a + w \rfloor}$) over an
irrational rotation of the $(k-1)$-torus by the vector $\gamma$. The components of $\gamma$
are the **log-ratios of the primes**: $\gamma_i = \log(p_k/p_i)/\log p_k$, which are the
**commensuration ratios** of the substrate's flip channels — how the 2-isogeny oscillation
at prime $p_i$ phase-locks against the oscillation at $p_k$ (receipt `048`). The rotation
vector IS the substrate's vibrational data: each component measures how one prime channel's
flip rate relates to another's.

**Five readings of one rotation.**

1. **The comma discrepancy** (Chapter 14, §154): $D(H) = \sum f(\gamma \cdot a)$ over a
   height-ball. The bounded-remainder property of this Birkhoff sum — $D(H) = O(\text{polylog}\,H)$
   at every fixed $S$ — is the Koksma-Hlawka theorem applied to the rotation $\gamma$, with
   Baker-Wüstholz guaranteeing finite type. **RH ⟺ this bound holds uniformly in $S$** (the
   true Diophantine constant $C(S) = \exp(o(k))$; `proof_comma_uniformity.md` §5).

2. **The QED denominator rule** (Chapter 9 §9.5.8): every QED loop coefficient $C_n$ has
   denominators $\subseteq \{2, 3, 5\}$ — the first three primes, the FCC/$E_8$ primes. The
   denominators of the continued-fraction convergents of the $\gamma_i$ are the same
   $\{2,3,5\}$-smooth integers (receipt `048`'s commensuration ladder: $\log_2 3$ locks at
   $\{1, 2, 5, 12, 41, 53\}$). The QED loop integrals probe the substrate at the convergent
   scales of the prime-spacing rotation; their denominators are the convergent denominators
   of $\gamma$.

3. **The golden eigenform's fence posts** (receipt `163`): the golden eigenform $f_6$
   (coefficient field $\mathbb{Q}(\sqrt{5})$) has **exact integer** Hecke eigenvalues at 12
   specific primes — the φ-closure primes $\{5, 11, 47, 109, 167, 271, 283, 293, 487, 733,
   911, 1021\}$ — with values $\{-1, 0, 7, 2, -1, 12, 24, -10, -15, 18, 43, 25\}$. These are
   the primes where the golden component of $\gamma$ collapses to a rational integer, creating
   rigid **fence posts** in the rotation that prevent the signed sum from drifting. The fence-post
   values ARE the framework constants: $b = 7$, $q = 2$, $Z_A = 12$, $\dim\text{Leech} = 24$,
   $h(E_7) = 18$, the cascade dimensions $T_4 = 10$, $T_5 = 15$. The golden eigenform
   evaluated at specific primes **generates the framework's entire vocabulary**, one integer
   at a time. *[computation]* (receipts `159`, `163`).

4. **The $\alpha$ backbone** (Chapter 6 §6.2): $\alpha^{-1} = 144 - 7 = N_{B_6} - b$. The
   cavity $144$ is the substrate's non-backtracking 6-walk count — the EM resonance of the
   rotation. The frustration $b = 7$ is the Hashimoto discriminant — the number of
   rotation directions that can't close in 3D. The same rotation vector $\gamma$ whose
   Birkhoff-sum cancellation gives RH also has its 6-step non-backtracking return give $\alpha$.
   **The 15-digit match $\alpha^{-1} = 137.035\,999\,084$ is the laboratory certificate** that
   the rotation $\gamma$ has the cancellation properties RH requires — the Banach contraction
   rate $K = 1/5808$ that converges $\alpha$ in 3 steps IS the same positivity condition
   ($|\lambda_{\text{cusp}}| < \lambda_{\text{photon}}$, Deligne 1974) that graph-RH
   proves and that the S-uniformity of $C(S)$ needs.

5. **The frustration bound** (receipts `150e`/`150f`): the per-shell bound
   $\max|D_{\text{shell}}|/n_{\text{pairs}}$ falls from 2.50 to 1.25 as $|S|$ grows from 3
   to 6, and the cancellation ratio falls from 1.00 to 0.31. The fence posts get denser; the
   cancellation gets stronger; the polynomial frustration (the per-shell bound $\sim k^2$)
   is beaten by the exponential normalization ($\log(H)^{k-1}$) because the Deligne gap holds
   at every level. The same spectral gap that gives the Yang-Mills mass gap
   $\Delta(q) = (\sqrt{q}-1)^2 > 0$ (Chapter 9 §9.1) is what makes the frustration bound
   polynomial rather than exponential — **the YM gap and the comma bound are two faces of
   one Deligne theorem**.

**The unification.** The substrate's prime-spacing rotation vector $\gamma$ IS the object
that connects five chapters:

$$\gamma \;\xrightarrow{\text{Birkhoff sum}}\; D(H) \;\xrightarrow{\text{S-uniform}}\; \text{RH}$$
$$\gamma \;\xrightarrow{\text{6-step return}}\; N_{B_6} = 144 \;\xrightarrow{-b}\; \alpha^{-1} = 137$$
$$\gamma \;\xrightarrow{\text{CF denominators}}\; \{2,3,5\}\text{-smooth} \;\to\; \text{QED denominators}$$
$$\gamma \;\xrightarrow{\varphi\text{-closures}}\; \{-1,0,7,2,12,24,...\} \;\to\; \text{framework vocabulary}$$
$$\gamma \;\xrightarrow{\text{Deligne gap}}\; (\sqrt{q}-1)^2 > 0 \;\to\; \text{YM mass gap}$$

One rotation, five physics outputs. The substrate's vibrational data — how the cell's flip
channels phase-lock against each other — IS the fine-structure constant, IS the QED
denominator rule, IS the framework's integer vocabulary, IS the Yang-Mills gap, and the
S-uniformity of its Birkhoff sum IS the Riemann hypothesis. The substrate is not a metaphor
for the number theory; the number theory IS the substrate's vibration.

*[identification]* for the five-reading unification; *[theorem]* for each individual link
(Beatty reduction exact, Koksma-Hlawka + Baker for the fixed-S bound, Deligne for the
spectral gap, the multiplicativity verified exact on $B_2(167)$); *[computation]* for the
fence-post values and the frustration-bound trajectory (receipts `048`, `150e/f`, `154`,
`159`, `163`). The S-uniformity of $C(S)$ — the single open step — is the quantitative
Diophantine inequality $C(S) = \exp(o(k))$ vs the Baker worst case $\exp(O(k \log k))$,
with the measured $C(S)$ bounded at $\sim 1$ and falling (`proof_comma_uniformity.md` §5).

---

## 4.7.2 $\alpha$ lives at the Dirac resonance — the resolvent across all primes {#sec:alpha-dirac-resonance}

**The headline result (2026-06-14).** Running the Banach resolvent
$\beta \mapsto 137 + \operatorname{Tr}[B_2(p)(\beta I - B_2(p))^{-1}]$ at EVERY prime
$p$ from 11 to 691 (122 primes, no selection; Sage
`ch04_substrate/resolvent_full_classified.sage`) reveals that the resolvent's
fixed-point value **oscillates** between $\sim 137.002$ and $\sim 137.038$ — and the
oscillation is controlled by the **mod-12 residue** of $p$:

- **Dirac-active primes** ($p \equiv 7$ or $11 \pmod{12}$, where $j = 1728$ is
  supersingular): resolvents cluster at $0.030$–$0.036$, near $\alpha^{-1}$.
- **Dirac-inactive primes** ($p \equiv 1$ or $5 \pmod{12}$, where $j = 1728$ is NOT
  supersingular): resolvents drop to $0.002$–$0.010$, far below $\alpha^{-1}$.

The primes that actually CROSS CODATA ($\text{fixed point} > 137.036$) — at $p \in
\{479, 503, 607, 647\}$ — are ALL $\equiv 11 \pmod{12}$: the **full Dirac** primes where
BOTH $j = 0$ and $j = 1728$ are supersingular. The same congruence as the vacuum prime 167.

**$\alpha$ lives at the Dirac resonance.** The fine-structure constant is not a property of
one special prime — it is the resolvent amplitude that ALL Dirac-active primes reach. The
mod-12 residue — Theorem 1.6.L's Condition 1 (Chapter 5 §5.4.2) — controls the resolvent
envelope, and $\alpha^{-1} \approx 137.036$ is what the envelope gives at $p \equiv 11
\pmod{12}$. Among the full-Dirac primes, 167 is selected by the CAVITY LOCK ($N_{B_6} = 144$,
Condition 6) and the golden factor (Condition 3). The Dirac resonance sets the coupling
strength; the cavity lock + golden factor select which Dirac prime IS the vacuum.

**The particle levels sit below the Dirac envelope.** The framework's lepton levels
$\{197, 263, 349\}$ have resolvents $\{0.010, 0.018, 0.027\}$ — all below the Dirac
envelope, because all three LACK the golden factor ($T^2 + T - 1$ does NOT divide their
charpolys; Chapter 7 §7.3.1). Their mod-12 residues are $\{5, 11, 1\}$: the electron (197)
is Dirac-inactive ($\equiv 5$), the muon (263) is Dirac-active ($\equiv 11$) but non-golden,
the tau (349) is Dirac-inactive ($\equiv 1$). Particles live BELOW the Dirac envelope
because they are defects that don't carry the golden resonance — and their resolvents measure
their coupling to the vacuum, not the vacuum coupling itself.

**The lowest resolvents are the Fibonacci-prime-index primes WITHOUT the golden factor.**
$B_2(137)$ gives the lowest resolvent in the entire scan: $0.002$, barely above the backbone.
$B_2(113)$ gives $0.002$. $B_2(193)$ gives $0.003$. All are $\equiv 1$ or $5 \pmod{12}$,
all lack the golden factor. The Fibonacci prime index 137 — the backbone integer itself —
has the WEAKEST resolvent because it lacks the Dirac structure that powers the coupling.
**137 names the backbone; 167 produces the physics; the Dirac resonance is the mechanism.**
*[computation]* (Sage `ch04_substrate/resolvent_full_classified.sage`, 122 primes fully
classified by golden-φ / φ-closure / cascade / tunnel / GP / particle status).

### 4.7.3 The prism cell: $b = 7$ transitions = half a gauge period (2026-06-26) {#sec:prism-cell-gauge-period}

The frustration $b = 7$ subtracts from the framework's spectral data at three independent
scales (Chapter 6 §6.2, Chapter 9 §9.2.4, Chapter 14 §14.10.5). The structural reason: the
prism cell — the fundamental unit of the substrate — has exactly $b = 7$ layer transitions
where modes are blocked, and $7 = \dim(G_2)/2$ is **half a gauge period**
(Sage `30_prism_cell_gauge_period.sage`).

**The three-scale subtraction of $b = 7$:**

| scale | total | $- b$ | result | reading |
|---|---|---|---|---|
| cavity | $N_{B_6} = 144$ | $-7$ | $137 = \alpha^{-1}$ | EM coupling |
| coordination | $h(E_7) = 18$ | $-7$ | $11 = \beta_0$ | QCD one-loop |
| Fibonacci | $k = 14$ | $-7$ | $k = 7 \to F_7 = 13 = N_+$ | Riemann zero count |

All three subtractions are the SAME Hashimoto discriminant $|\Delta| = |(-1)^2 - 4 \cdot 2| = 7$
of the orbit-a polynomial (Chapter 6 §6.2.3), operating at different scales. *[computation]*

**$b$ IS half the gauge period.** The gauge algebra $G_2$ has dimension $14 = 2b$. One traversal
of the prism cell crosses $b = 7$ boundaries where modes are blocked; the round trip crosses
$2b = 14 = \dim(G_2)$. **The gauge algebra is the symmetry of two traversals** — the $G_2$
automorphism group that organizes the octonion/Fano structure (Chapter 8 §8.2) IS the round-trip
symmetry of the prism cell's boundary transitions.

On $B_2(167)$: the 15 modes split as $1$ (Eisenstein, open) $+ 14$ (cuspidal, blocked) $=
1 + \dim(G_2) = 1 + 2b$. The 14 blocked modes decompose into two traversals of $b = 7$: the
orbit-a contributes $1$ golden eigenvalue per traversal and the orbit-b contributes $6$ wild
eigenvalues per traversal, giving $1 + 6 = 7 = b$ per half-period. *[computation]*

**$b/\operatorname{rank}(E_8) = 7/8$ IS the von Mangoldt correction.** The Riemann-von Mangoldt
zero counting formula $N(T) = (T/2\pi)\ln(T/2\pi e) + 7/8 + S(T)$ contains the correction
$7/8 = b/\operatorname{rank}(E_8)$ — the number of blocked layer transitions divided by the
lattice rank. Of $\operatorname{rank}(E_8) = 8$ lattice directions, $b = 7$ have boundary
transitions (blocked modes) and $1$ has none (the photon, the Eisenstein direction). The ratio
$7/8$ is the fraction of lattice dimensions that are frustrated. *[identification]*

**Where $\varphi$ and $\pi$ meet.** The transcendental equation $N(F_k/(2\pi)) = F_{k-b}$ —
asking at which Fibonacci index the zero count equals the shifted Fibonacci number — has its
unique solution at $k^* = 14.026 \approx 14 = \dim(G_2) = 2b$ (Sage-verified by bisection on the
continuous Binet extension). This is WHERE the golden-ratio growth (Fibonacci, rate $\varphi$) and
the logarithmic growth (Riemann zero counting, rate $T\ln T$) cross: at $k = \dim(G_2)$, the
gauge-algebra dimension. The golden ratio IS the Fibonacci growth rate (from the orbit-a
eigenvalues $\{1/\varphi, -\varphi\}$); $\pi$ IS the zero-counting normalization (from the
angular period of the Ramanujan circle). They meet at $k = 2b$ because the prism cell's gauge
period is exactly the Fibonacci index where golden growth and logarithmic growth balance.

**Verified at $k = 14$:** $T = F_{14}/(2\pi) = 377/(2\pi) = 60.00 = S \cdot Z_A$ (the
coplanar count times the FCC kissing number). $N(60) = 13$ (exactly 13 Riemann zeros below
$T = 60$, verified against published zero tables: the 13th zero at $t_{13} = 59.347 < 60$, the
14th at $t_{14} = 60.832 > 60$). And $13 = F_7 = F_b = N_+$ (the 7th Fibonacci number, the
Atkin-Lehner bosonic count). **The zero count at the gauge-period Fibonacci height IS the
frustration-shifted Fibonacci number**, and it equals the Atkin-Lehner bosonic count.
*[computation]*

Without the $7/8$ correction: $N_{\text{smooth}}(60) = 12.00$. With $7/8$:
$N_{\text{smooth}}(60) = 12.87 \approx 13$. **The $b/\operatorname{rank}(E_8)$ correction IS
what closes the smooth zero count onto $F_b = 13 = N_+$.** The frustration-to-rank ratio
literally pushes $12 \to 13$ in the Riemann zero counting formula. *[computation]*

**The structural reading.** The prism cell is the substrate's fundamental unit: 8 lattice
dimensions ($\operatorname{rank}(E_8)$), 7 blocked by layer transitions ($b$), 1 open (the
photon). The round trip through the cell is the gauge algebra ($\dim(G_2) = 14 = 2b$). The
frustration $b = 7$ subtracts from the cavity to give $\alpha$ (Chapter 6), from the Coxeter
number to give $\beta_0$ (Chapter 9), and from the Fibonacci index to give the Riemann zero
count (Chapter 14). One number, three scales, one derived source: the orbit-a polynomial's
Hashimoto discriminant, forced by Deligne's theorem. *[identification]*

---

## 4.8 Summary

We have developed the framework's substrate: extremal 8D Myers-Perry Kerr cells,
with $d = 8$ forced by golden extremality $1/\sqrt{5} = 1/(\varphi + 1/\varphi)$ and
the three equal spins forced by $\operatorname{rank} \mathrm{SO}(7) = 3$ (and
identified with the three QCD colors). The matter unit is the $E_8$ A₂-plaquette
(a regular tetrahedron; $60480 = Z_A \cdot 7!$ of them in $E_8$). The cell's 3D
spatial slice is the FCC cuboctahedron (the Higgs saddle), running the Fuller
jitterbug between icosahedral shear and octahedral compression. The cells stack
$8 \to 16 \to 24$, producing the framework integers $\{3, 7, 11\}$ (spins) and
$\{4, 8, 12\}$ (vertices) from the $d = 8k$ geometry. The Elser-Sloane projection
$E_8 \to H_4 \oplus \varphi H_4$ gives space (frozen roots), time ($[111]$), and
the hidden dimensions (phason window), with the central shell $144 = Z_A^2$ as the
fifth reading of the framework's most over-determined integer.

Gravity is the dimension-reducing force, running top-down from the rootless 24D
Leech to the 3+1 FCC floor, freezing roots in as the descent proceeds. The bulk's
preferred spin chirality along $[111]$ is simultaneously the ABC stacking sense,
the arrow of time, the gravity axis, and the photon mode — one axis, four readings.
Energy is cells flipping; mass is a color defect (a standing compression above the
$V > 1/\sqrt{2}$ trapping threshold); the photon is the free uniform mode.

Discrete Ricci flow on $B_2(167)$ makes this concrete (§4.6.6–§4.6.7): the flow
surgically decomposes $15 = 12 + 3 = Z_A + n_c$, producing the FCC cuboctahedron as
its IR fixed point. The positively-curved (EM/shear) edges collapse; the
negatively-curved (gravity/compression) edges absorb weight. The Bekenstein
coefficient $1/\sigma_1 = 1/4$ is the fraction of the Brandt trace surviving in the
core. The Münch W-entropy is monotone from every vertex — the arrow of time derived
from Deligne's theorem, verified universally across 18 primes. The golden polynomial
$T^2+T-1$ divides the core's characteristic polynomial: α's orbit-a forcing ($b = 7$)
is an IR invariant, while the cavity ($N_{B_6} = 144$) is UV — the fine-structure
constant measures "UV walks minus IR geometry." Particles are the $q = 2$ vertices
the flow strips: the electron's core IS the vacuum. The confinement number
$\varepsilon/\lambda_1 = 5.4$ — the Ricci flow rate over the heat-kernel mixing rate
— tells us WHY: geometry crystallises $5.4\times$ faster than heat can dissipate, so
the cuboctahedron freezes first, the shed vertices are permanently confined on it,
and Phase 2 (EM breathing) cannot reopen the bridges. Confinement is the topological
permanence of Phase 1 (§4.6.7). The continuous certification is Tosatti-Weinkove-Yang
2014: exponential fiber collapse with $R^2 = 0.9997$ fit (Chapter 15 §15.10.7).

The substrate hands forward, to Chapter 5, the dimension 15, the golden ratio, the
three colors, the $[111]$ axis, the framework-integer triples, and the cavity
backbone $144 = Z_A^2$ — everything the Brandt operator $B_2(167)$ needs.

---

## 4.9 Open problems flagged in this chapter

- **Open problem, with a new candidate route** (2026-09-05, §4.6.7 colour-balance block): exactly three generations. The
  three lepton levels' surgeries are dominated by the three imaginary force rings in discriminant order $3, 4, 7$, with shed
  trace $0, 1, 2$, and the real ring $\mathbb Z[\varphi]$ has no cell to shed. Test: select the lepton levels independently of
  the masses and check the defect law as a prediction. *[identification]*
- **Open problem** (2026-09-05, §4.1.4d): the unit-spin spectrum. If the cell's Kerr/CFT at one quantum is the
  three-state Potts model, its weights $\{0, 1/15, 2/5, 2/3, 7/5, 3\}$ — all framework fractions — must appear in the
  cell's spectral data; search the §4.1.5 orbit frequencies, the Hashimoto phases and the $\alpha$ digit structure.
  Also open: a microstate count matching $S_{\mathrm{BH}}(J_i = 15) = 6\pi\sqrt5 = 60.81$ bits at level $L_0 = 45/2$.
- **Answered at identification grade** (2026-09-05, §4.1.4d): the cell's angular momentum. Chapter 11's $J = \hbar$ per
  Planck-scale extremal cell *[theorem]* times fifteen constituents gives $\sum_i J_i = 15\hbar$, hence $\sum_i c_i = 12 = Z_A$
  in total, $J_i = 5 = S$ and $c_i = 4 = \sigma_1$ per plane; the $36$ candidate is withdrawn. Still open: why the quanta add
  over the planes as $5 + 5 + 5$.
- **Open problem**: deriving the
  Damour bulk-viscosity $\zeta < 0$ press quantitatively from the cell's
  thermodynamics, rather than identifying it qualitatively as the
  dimensional-reduction driver. Chapter 12 develops the cosmological side.
- **Open problem**: the jitterbug is presented
  classically (a one-parameter $\mathrm{SO}(3)$ motion). Its quantization — the
  spectrum of the jitterbug coordinate $t$ as a quantum operator — is open; it
  should connect to the Brandt spectrum via the cuboctahedron's role as the $t = 1$
  configuration.
- **Open problem**: the three-generation
  structure is identified with $E_8^3$ (the rootful Niemeier, $720 = 3 \times 240$
  roots) at the 24D matter face. Making this a derivation of *exactly three*
  generations (rather than an identification) is open; it should connect to the
  no-4th-generation forcing of `lean/Framework/Brandt/LeptonPhiDepth.lean`
  ($n_\tau^{\text{sat}} = Z_A + Z_B - 1 = 17$).
- **Open problem**: the Ricci flow surgery on $B_2(167)$ (§4.6.6)
  gives the cuboctahedron as its IR fixed point and the Bekenstein $1/4$ from
  the trace split. Deriving the gravitational coupling $G$ quantitatively from
  the flow rate — connecting the spectral gap $\lambda_1 = 0.120$ to the
  $\varphi$-depth $214 = 2 n_e$ of Chapter 12 — is open. The Chow-Luo
  combinatorial Ricci flow (a different discretisation from the Ollivier flow
  used here) may give a cleaner fixed point.
- **Closed (§4.6.7)**: W-entropy monotonicity verified across
  18 primes (cascade + particle + control, dims ≤ 25). Universal as expected from the
  Ramanujan property. The remaining open part: establishing the rigorous discrete
  Li-Yau $\Rightarrow$ W-monotonicity step specifically for Brandt graphs (Bakry-Émery
  CD condition vs graph-theoretic curvature-dimension).
- **Open problem**: the core's resolvent saddle at $z^* \approx 12.3
  \approx Z_A$ (§4.6.7) suggests the IR effective coupling is of order $Z_A$, with
  the UV/IR ratio $137/12.3 \approx 11 \approx \beta_0$. Making this connection
  rigorous — identifying the core's saddle as the confined-phase coupling and the
  UV/IR ratio as the one-loop β-function coefficient — is open.
- **Open problem**: the photon's gravitational frequency shift
  (§4.6.7) $\delta\lambda/\lambda = (3 - \lambda_0^{\text{core}})/3 = 5.6\%$ needs a
  quantitative bridge to Chapter 12's $\alpha_G = \varphi^{-214} \cdot 25/27$. The
  Perron eigenvalue shift $3 \to 2.833$ on the non-regular core is the discrete
  version of photon redshift; connecting it to the $\varphi$-depth framework is open.
- **Open problem**: the Schwarzschild-from-Hecke-profile reading (§4.6.9) makes
  $\mathrm{Tr}\,W_p$ (the Atkin–Lehner fixed count, the "singularity") a Deuring
  class number that equals a framework constant at every level. *Why* the class
  numbers $h(-p)$ at the seven framework primes are framework constants
  $\{n_c, q, Z_B, \beta_0, S, N_+, b\}$ is the deeper level-selection question of
  Chapter 5 §5.4. Two sub-threads: deriving the $g_{00}$ horizon $q_H$ intrinsically
  from the metric (rather than the Krein signature-flip proxy), and the muon's
  reversed Krein orientation (idx $= -1$, §4.6.9) as a spectral face of the
  generation structure.

---

*Chapter 4 establishes the geometric substrate. Chapter 5 builds the discrete
arithmetic operator $B_2(167)$ that lives on its 2D horizon.*
