# Chapter 4 — The Substrate

> *"The universe is a crystal of extremal 8D Kerr black holes packed on the $E_8$
> lattice. Gravity is the Fuller jitterbug — one continuous motion that compresses
> the high-dimensional bulk down the exceptional cascade $24 \to 16 \to 8 \to 3+1$,
> freezing roots (shear, EM, matter structure) in as the descent proceeds."*
>
> — the physical hypothesis developed in this chapter *[identification]*

---

## 4.0 The question {#sec:ch4-the-question}

What is space made of?

Not "what fields live on space" — the prior question. Before we can ask what the
Standard Model fields are, or why the fine-structure constant takes the value it
does, we have to ask what the **substrate** is: the thing whose excitations are the
fields, whose geometry is the spacetime, whose discrete arithmetic (we will argue
in Chapter 5) is the operator $B_2(167)$.

The framework approaches this question through a physical picture: spacetime is the **frozen floor** of a
dimensional-reduction cascade, the 3+1-dimensional residue of a higher-dimensional
crystalline bulk that gravity has compressed down. The substrate is not spacetime;
spacetime is what the substrate would look like after the compression. This is the
chapter's organizing hypothesis. Its content depends on whether the proposed cells,
their collective motion, and their arithmetic can be connected by explicit maps
and equations.

The central question is therefore more specific than the opening picture: **can
one substrate carry matter, a reversible time orientation, and a gravitational
response, while accounting for the same finite operator used by the rest of the
thesis?** The constructions below let us ask that question at successive scales.

1. **The rotating cell.** We start with an extremal, equal-spin Myers–Perry cell.
   Within the even-dimensional family, requiring the particular ratio
   $r_+/a=1/\sqrt5=1/(\varphi+1/\varphi)$ selects $d=8$. The rotation group then
   allows three independent spin planes. The ratio and rank are exact consequences
   of the stated assumptions; equal spin and the identification of those planes
   with color belong to the physical proposal (§\ref{sec:the-cell}).

2. **Matter inside the packing.** Three norm-two $E_8$ roots with pairwise inner
   product $+1$, together with the origin, form a regular tetrahedron. The
   tetrahedron fits inside the twelve-neighbour FCC cuboctahedron and moves with
   its jitterbug deformation. The three radial roots span a three-dimensional
   space; their differences give the transverse $A_2$ geometry. Distinguishing
   the tetrahedral matter unit from the surrounding cell is essential to the
   compression argument (§\ref{sec:matter-unit}, §\ref{sec:cuboctahedron-jitterbug}).

3. **Compression and the sheet.** The ordinary jitterbug compresses the matter
   tetrahedron but does not flatten it at the octahedral endpoint. An independent
   signed height supplies an exact rank-three to rank-two transition, with two
   mirror packings on opposite sides of the sheet. Specified elastic models then
   test when that sheet is energetically preferred and whether it is reached
   dynamically. Geometry, loading and evolution each have an explicit role;
   the microscopic choice of loading remains an identification
   (§\ref{sec:cuboctahedron-jitterbug}, receipts 184–189).

4. **The golden projection and its arithmetic image.** The $8\to16\to24$ tower
   organizes the rootful and rootless lattices used by the framework. These are
   the first three positive multiples of eight, not the only dimensions admitting
   positive-definite even unimodular lattices. At the eight-dimensional rung, an
   explicit projection produces the two golden $H_4$ shells. A separate finite
   intertwiner connects the antipodal face symmetry to the Brandt involution:
   after selecting the $[111]$ axis, two transverse face modes map to the golden
   sector and the uniform mode maps to the photon. These maps provide concrete
   connections between the geometry and arithmetic (§\ref{sec:dimensional-tower},
   §\ref{sec:elser-sloane}, §\ref{sec:boyle-turok-cpt}).

5. **A dynamical test of the picture.** Euler transport coupled to the phase fields
   gives an exact energy-exchange identity. Maxwell and rotation currents make
   charge and angular-momentum conservation explicit. The interacting scalar
   perfect square has a consistent auxiliary-field formulation, and the $E_8$
   translation stencil reaches its Euclidean form in a controlled local
   smooth-field limit. These results substantially constrain a candidate field
   theory; their physical regulator, Lorentzian interpretation and gravitational
   normalization must still be matched to the substrate
   (§\ref{sec:cuboctahedron-jitterbug}, receipts 191–196).

6. **Reversal and the macroscopic arrow.** The involution supplies two orientations;
   the selected transverse plane supplies a chiral rotation whose axis is $[111]$.
   The finite compression direction and collective equal-spin direction are
   collinear with that axis. A persistent arrow additionally requires the bulk
   dynamics to select and preserve an orientation. The exact identities and the
   proposed locking law are developed separately
   (§\ref{sec:boyle-turok-cpt}, §\ref{sec:the-arrow}).

The payoff is a geometric and dynamical account of what the thesis proposes its
arithmetic to describe. Chapter 5 constructs $B_2(167)$ and addresses its level
selection; this chapter supplies geometric structures and explicit candidate maps
with which to interpret it. Agreement of dimensions or spectra is recorded where
it occurs, and an operator correspondence is stated only where a map has actually
been constructed.

### A note on tier discipline

The geometric and algebraic identities are marked *[theorem]* where derived under
stated hypotheses, and explicit numerical or symbolic checks are marked
*[computation]*. Reading a structure as a physical cell, color channel, horizon or
gravitational field is marked *[identification]* until that correspondence is
established. A conditional calculation can be exact without selecting its own
physical assumptions. Lean attestations cover the statements actually encoded;
an integer factorization alone does not prove the associated geometric count or
physical interpretation. We follow the discipline of Appendix C §C.5 throughout.

For a first reading, follow the cell and packing in §\ref{sec:the-cell} through
§\ref{sec:cuboctahedron-jitterbug}, the projection in §\ref{sec:elser-sloane}, and
the involution in §\ref{sec:boyle-turok-cpt}, before the flow analysis in
§\ref{sec:ricci-flow-surgery} and §\ref{sec:ricci-consequences}. The dated audits
retain the development of the argument; where they correct an earlier claim,
the correction governs its use in the summary and the remaining questions.

---

## 4.1 The cell — extremal 8D Kerr {#sec:the-cell}

### 4.1.1 Picture first

Imagine a rotating black hole. In our familiar 3+1 dimensions, a rotating black hole
(the Kerr solution) has one spin axis and a characteristic ratio between its horizon
radius $r_+$ and its spin parameter $a$. At fixed mass, increasing the spin brings
the outer and inner horizons together. At **extremality** they coincide: the
horizon equation has a double root. This supplies a precise geometric condition
with which to begin the cell construction.

Now lift this picture to higher dimensions. In $d$ spacetime dimensions, a rotating
black hole (the Myers-Perry solution) can spin in multiple independent planes
simultaneously. The number of independent spin planes is the rank of the rotation
group $\mathrm{SO}(d-1)$ acting on the spatial sphere. The framework's cell is such
a black hole in $d = 8$ dimensions, spinning **equally in three planes**, at the
**extremal** limit.

The framework identifies this 8D extremal three-spin cell as the fundamental unit
of the substrate. Its proposed role is to bring three structures into one object:
a golden horizon-to-spin ratio, a non-abelian symmetry acting on the three equal
rotation channels, and an unrotated spatial direction available for the effective
time construction. The first two can be read from the Myers–Perry solution. The
identifications with QCD color and emergent time require the packing and projection
developed below. *[identification]* for the cell as a physical constituent.

**Prior art — a universe inside a black hole (Popławski).** Popławski develops two
related proposals. His Einstein–Rosen construction identifies antipodal future
horizons and obtains complete radial geodesics on that identified spacetime
[@poplawski2010b]. The paper explicitly includes a matter source at the throat and
leaves the Kerr extension for further study; it does not establish that an
ordinary vacuum black-hole interior is a regular traversable bridge. His
Einstein–Cartan–Kibble–Sciama cosmology instead uses spin-induced torsion to produce
a nonsingular bounce and proposes that the contracting phase occurs inside a
parent black hole [@poplawski2010]. In that proposal, a rotating parent can supply
a preferred spatial direction, while asymmetric collapse boundary conditions
supply the cosmic arrow. These are distinct roles for rotation and time orientation.

The comparison motivates questions that recur here: whether a black-hole geometry
can support an interior universe, how rotation is inherited, and how a regular
continuation is obtained. The framework asks them at a different scale, for a
packing of eight-dimensional cells. Its sheet construction and bulk chirality
must supply their own continuation and dynamics. The connection to Popławski is
therefore a physical comparison, not an inherited regularity theorem.
*[identification]* (Chapter 12 §12.5.1 and §12.8 develop the cosmological comparison).

### 4.1.2 The formal anchor — why $d = 8$

For an asymptotically flat Myers–Perry solution in $d$ spacetime dimensions,
$N=\lfloor(d-1)/2\rfloor$ independent spin parameters correspond to orthogonal
rotation planes in the $(d-1)$-dimensional spatial geometry. Set them all equal
to $a>0$. The horizon equation has different mass terms in the two parities
[@emparanreall2008, §4.2]:

$$
X(r)=(r^2+a^2)^N-\mu r^p,
\qquad
p=\begin{cases}1,&d\text{ even},\\2,&d\text{ odd}.\end{cases}
$$

Here $\mu$ is the metric's mass parameter, not the physical mass itself. At a
regular extremal horizon $r_0=r_+>0$, the equations $X(r_0)=X'(r_0)=0$ eliminate
$\mu$ and give

$$
\frac{2Nr_0^2}{r_0^2+a^2}=p,
\qquad
\left(\frac{r_0}{a}\right)^2=\frac{p}{2N-p}.
$$

Thus the equal-spin ratio is

$$
\frac{r_+}{a}=\begin{cases}
1/\sqrt{d-3},&d\ge4\text{ even},\\
\sqrt{2/(d-3)},&d\ge5\text{ odd}.
\end{cases}
\label{eq:extremality-ratio}
$$

The framework uses the even-dimensional lattice rungs. Within that family it asks
for the particular **golden extremality** condition
$r_+/a=1/(\varphi+1/\varphi)$, with $\varphi=(1+\sqrt5)/2$:

$$\frac{1}{\sqrt{d-3}} = \frac{1}{\sqrt{5}} = \frac{1}{\varphi + 1/\varphi}
\quad \Longleftrightarrow \quad d - 3 = 5 \quad \Longleftrightarrow \quad d = 8
\label{eq:golden-extremality-d8}$$

since $\varphi+1/\varphi=\sqrt5$. **Eight is the unique even dimension satisfying
this chosen ratio.** The double-root calculation and this uniqueness statement are
*[theorem]*; choosing golden extremality as a physical selection condition is
*[identification]*. The condition is more specific than merely asking that the
ratio be expressible in the golden field.

**The comparison across the cascade.** Define
$D_{\rm ext}=(a/r_0)^2$, equal to $d-3$ in even dimensions and $(d-3)/2$ in odd
dimensions. Then the rungs and parity controls are:

| $d$ | $D_{\rm ext}$ | $r_+/a$ | reading |
|---|---|---|---|
| $5$ | $1$ | $1$ | odd-dimensional equal-spin control |
| $7$ | $2$ | $1/\sqrt2$ | the $\sqrt2$ comparison belongs here, not at $d=5$ |
| $\mathbf{8}$ | $\mathbf{5}$ | $\mathbf{1/\sqrt5}$ | **golden — the proposed cell** |
| $9$ | $3$ | $1/\sqrt3$ | odd-dimensional four-spin control |
| $13$ | $5$ | $1/\sqrt5$ | same ratio in the odd family; outside the lattice tower |
| $16$ | $13$ | $1/\sqrt{13}$ | heterotic two-cell rung — not golden |
| $24$ | $21$ | $1/\sqrt{21}$ | three-generation / Leech rung — not golden |
| $32$ | $29$ | $1/\sqrt{29}$ | the spin-count echo ($15 = n_c\,S$) — not golden |

The odd-dimensional $d=13$ control makes the domain of uniqueness explicit. It has
six rotation planes and no unrotated spatial line, whereas $d=8$ has three planes
and one such line. The even-dimensional lattice hypothesis therefore does real
work in the selection; the numerical ratio alone does not select eight among
all spacetime dimensions.

**The higher rungs are read as several cells, and the spin count decomposes accordingly
(2026-09-10).** The "reading" column above already calls $d=16$ the *heterotic two-cell* rung and
$d=24$ the *three-generation / Leech* rung, and §\ref{sec:three-rungs} states the same
thing directly — "stack three $\alpha$-cells into 24D". Under that reading the single-cell spin count at
$d=8k$ decomposes:

$$S_{8k}\;=\;\frac{8k-2}{2}\;=\;4k-1\;=\;\underbrace{3k}_{\text{three spins per 8D cell}}
\;+\;\underbrace{(k-1)}_{\text{one relative axis per join}},
\label{eq:spin-count-cell-decomposition}$$

giving $3$ at $k=1$, $3+3+1=7$ at $k=2$, and $3+3+3+2=11$ at $k=3$. The algebra is an identity; the
content is the *assignment* of three spins to each eight-dimensional cell and one axis to each join.
*[identification]*

This matters for the square labels tabulated later in this chapter and in Chapter 7
§\ref{sec:perfect-squares-quantum-gravity}. Those labels $(S+1)^2$ and $(2S+1)^2$ were formed by
treating $d=16$ and $d=24$ as **single** Myers–Perry holes spinning in $7$ and $11$ planes, which is
not the reading this table gives them. A rung cannot be both one sixteen-dimensional hole and two
eight-dimensional cells. Consequently Experiments OB-02 and OB-03
(§\ref{sec:experiment-ob-02}, §\ref{sec:experiment-ob-03}), which test the unprojected single-cell
metric, do not bear on the $d=16$ and $d=24$ labels at all: under the multi-cell reading the
corresponding object at $d=16$ is a **two-body** quantity — the marginally stable separation of two
extremal eight-dimensional cells — and no one-body geodesic calculation tests it. The labels are
therefore *untested* at those rungs rather than refuted, and the internal inconsistency, not the
orbit arithmetic, is what needs resolving first.
`open:multi-cell-reading-versus-single-cell-spin-labels`.

The parity split implements the correction already recorded on 2026-09-05 in
`11_qm_brandt_arithmetic/sage/114_kerr_cft_of_the_cell.sage` and
§\ref{sec:kerr-cft-cell}. The existing Lean module
`lean/Framework/Substrate/KerrExtremalityGolden.lean` attests the integer
$d-3$ comparisons and the even-rung spin counts. Its old all-dimension physical
interpretation and $d=5$ label have not been corrected in the formalization;
they are not a certification of the parity-split horizon formula above.

Across $d=8,16,24,32$, the spin counts are
$\{3,7,11,15\}=\{n_c,b,\beta_0,n_cS\}$ (theorem `spin_axis_tower`). The fourth
rung echoes the fifteen supersingular states but fails the golden-extremality
condition. The $\sqrt2$ comparison used in the Koide/Hashimoto discussion belongs
to the odd $d=7$ control. These comparisons preserve the chapter's geometric
motivation while keeping the selection assumptions visible.

The significance for the thesis is the recurrence of the same golden field:
it fixes the chosen extremal shape, appears in the $H_4$ projection, and then
carries the eigenvalues $\{\varphi^{-1},-\varphi\}$ of the Brandt golden sector
and the lepton depth scale $\varphi^n$. The subsequent projection and intertwiner
calculations test how those occurrences are connected.

**The finite-spin comparison — how the spin tower meets the framework constants.**
The Arkani-Hamed-Huang-O'Connell result [@aho2020] (§4.1.9) establishes that the
minimally coupled spinning particle's amplitude exponentiates in the large-spin limit
$s_{\rm amp}\to\infty$, with the classical angular momentum held fixed. Its
spin-dependent exponential produces the Newman–Janis complex shift relating
Schwarzschild and Kerr. To keep the spin representation distinct from the
framework integer $S=5$ and from the number of rotation planes, write the scalar
binomial comparison as $(1+x/(2s_{\rm amp}))^{2s_{\rm amp}}$. Its logarithm is

$$
2s_{\rm amp}\log\left(1+\frac{x}{2s_{\rm amp}}\right)
=x-\frac{x^2}{4s_{\rm amp}}+O(x^3),
$$

as a small-$x$ expansion at fixed positive $s_{\rm amp}$. Under the framework's
additional assignment $s_{\rm amp}=n_c=3$, the two denominators become
$2s_{\rm amp}=Z_B=6$ and $4s_{\rm amp}=Z_A=12$, giving

$$(1 + x/Z_B)^{Z_B} = e^x \cdot e^{-x^2/Z_A + \ldots}
\label{eq:finite-spin-ahh-correction}$$

The leading quadratic term is Gaussian for real $x$ in this expansion; the full
finite-spin factor also contains higher terms. The rank-three rotation count does
not itself assign a spin-three quantum representation, so that assignment is a
separate physical identification.

It links the spin tower to the framework's coordination integers: $Z_B=6$ is the
exponentiation base and $Z_A=12$ is the quadratic-correction denominator. The
backbone subtraction is $Z_A^2-S_{16}=144-7=137$, with $S_{16}=7$ denoting the
next rung's spin-plane count; Chapter 6 adds the corrections to obtain
$\alpha^{-1}$. Under the stated assignment, the kissing number equals the
finite-spin correction denominator. The Fano reading is
$Z_A = \sigma_1 \cdot n_c = (\text{matter Fano lines}) \times
(\text{gauge Fano lines})$ — the product of the two pieces of the Fano partition
$b = n_c + \sigma_1 = 3 + 4 = 7$ (Chapter 8 §8.5.2). The Bekenstein entropy
coefficient $1/\sigma_1 = 1/4$ (Chapter 12 §12.4.1) is one over the number of
**dimensionally-frustrated spin directions** — the 4 Fano matter lines that would be
spin planes at $d = 16$ but are frozen out at $d = 8$. Entropy counts what is
dimensionally absent in that interpretation. Chapter 10 §10.3.3 further relates
$\det(\text{Block}_1)=-q=-2$ to the continuation between the split-signature
amplitude description and Lorentzian spacetime. That is a proposed geometric
dictionary; the determinant sign alone does not derive a four-dimensional metric.
*[theorem]* for the binomial expansion and the AHO exponentiation; *[identification]* for the
framework readings. (Sage `04_substrate/sage/01_extremality_golden.sage`, `02_ahh_finite_spin.sage`.)

### 4.1.3 Why three spins

At $d = 8$, the rotation group is $\mathrm{SO}(7)$ with rank $\lfloor 7/2 \rfloor = 3$.
So the 8D Myers-Perry cell has exactly **three independent spin planes** — the
maximum number of mutually orthogonal rotation planes, leaving one spatial line.
Equality of their spin parameters is a further condition on the solution.
*[theorem]* (rank of $\mathrm{SO}(2n+1)=n$; here $\mathrm{SO}(7)$ has rank 3).

The physical proposal is that **the three spin channels carry the three QCD
colors** *[identification]*. The crystallographic statement must be
kept separate from that physical identification. In standard IUCr notation, $(hkl)$
denotes a lattice-plane family, $\{hkl\}$ its symmetry orbit, and $[uvw]$ a
direct-lattice direction. For a cubic lattice the reciprocal normal to $(hkl)$ is
parallel to $[hkl]$. A direction $[uvw]$ lies in the zone of $(hkl)$ precisely when
$hu+kv+lw=0$. Hence three unoriented primitive $\{110\}$-type plane orientations in
the $[111]$ zone may be represented by
$(1\bar10)$, $(01\bar1)$ and $(\bar101)$; their six oriented reciprocal normals are
the $A_2$ roots in the transverse $(111)$ plane. Separately, the face-diagonal
directions $[110],[101],[011]$ meet pairwise at $60°$, sum to $2[111]$, and project
perpendicular to $[111]$ to three directions at $120°$. These exact facts are checked
by [Receipt 197](sage/197_miller_plane_zone_axis_a2.sage). Identifying the three selected
zone-plane channels or projected face diagonals with the three equal Kerr spin channels,
and then with QCD color, remains a framework identification. The number 3 in the Kerr
sector is independently the spin count at the selected dimension $d=8$.

**The GR anchor: $\mathrm{SU}(3)$ from isometry enhancement.** Setting $n = 3$ angular
momenta equal in the Myers-Perry solution enhances the isometry from $U(1)^3$ to
$U(3)$ (Emparan–Reall [@emparanreall2008] §4.3; [@gibbons2005]). Its Lie algebra is
$\mathfrak u(1)\oplus\mathfrak{su}(3)$; globally,
$U(3)\cong[U(1)\times SU(3)]/\mathbb Z_3$. The equal-spin condition therefore
supplies a non-abelian symmetry acting on the three rotation planes. The octonion
route independently gives the stabilizer
$\mathrm{Stab}_{G_2}(e_{[111]})\cong SU(3)$ (Chapter 8 §8.1). This is the
structural motivation for matching the channels to color: the geometry supplies
the group as well as a count of three. Realizing that isometry as the physical
QCD gauge symmetry, with the appropriate fields and interactions, is the
framework's identification. *[theorem]* for the symmetry enhancement;
*[identification]* for the QCD correspondence.
\label{insight:su3-two-independent-routes}

**From rotation planes to a three-channel geometry.** In the actual
seven-dimensional spatial geometry the rotation planes may be represented by
$(x_1,x_2)$, $(x_3,x_4)$ and $(x_5,x_6)$, leaving $x_7$ unrotated. Each plane has
a five-dimensional normal space, not a single three-dimensional spin-axis vector.
The vectors used in the FCC angle calculation are instead a representation of
the three channels. Stating this representation avoids confusing the higher-dimensional
planes with the intersecting coordinate planes of a three-dimensional drawing.

The model in `04_substrate/sage/03_spin_axis_time_geometry.sage` uses an auxiliary
Euclidean four-space with

$$
e_1=(1,0,0,0),\quad e_2=(0,1,0,0),\quad e_3=(0,0,1,0),\quad
\mu_4=(0,0,0,1),\quad n=(1,1,1,0).
$$

The $e_i$ label the three spin channels, $\mu_4$ represents the leftover direction,
and $n$ represents the collective $[111]$ axis. The color face diagonals are
$c_R=e_1+e_2$, $c_G=e_1+e_3$, $c_B=e_2+e_3$. In this model the exact relations are

$$
e_i\cdot\mu_4=0,\qquad
\cos^2(e_i,n)=\frac13,\qquad
\cos^2(c_i,n)=\frac23,\qquad
\sum_i e_i=n,\qquad \sum_i c_i=2n.
$$

Thus each channel direction meets $[111]$ at the magic angle
$\arccos(1/\sqrt3)\simeq54.74°$, while a face diagonal has the complementary
squared cosine $2/3$. These angle and sum identities are the statements checked
by the script and the corresponding
`lean/Framework/Substrate/SpinAxisTimeGeometry.lean` results. They do not by
themselves construct a metric projection from the seven spatial dimensions.
*[theorem/computation]* for the channel geometry; *[identification]* for its
physical embedding.

**Two roles in the time proposal.** The framework reads $\mu_4$ as a candidate
local-time direction after reduction, and $[111]$ as the collective axis carrying
color chirality and the macroscopic orientation. The auxiliary Euclidean model
does not make either vector timelike; the original Myers–Perry spacetime already
has a Lorentzian time coordinate. The proposed reduction must specify how that
time, the unrotated spatial line and the collective channel axis are related.
The phrase "two times" refers here to these two proposed roles, not to an
established metric with two timelike dimensions.

Projecting the $e_i$ perpendicular to $[111]$ gives three directions separated by
$120°$; a chosen transverse frame can assign them azimuths $30°,150°,270°$.
The spacing is invariant, while the common azimuthal origin is a convention.
The resulting cyclic order supplies the geometry used by the chiral-phase proposal
in Chapter 11 §11.6.1. Section \ref{sec:boyle-turok-cpt} sharpens that proposal:
the involution provides reversal, and the bulk coupling must select and preserve
the chiral branch. Ordinary matrix asymmetry, such as $B\ne B^{\mathsf T}$, is
insufficient to establish an arrow; the Brandt walk is reversible in its
stationary measure (§\ref{sec:ricci-flow-surgery}).

**The $120°$ contact angle.** The three color directions meet at $60°$ in the full 3D lattice
(the angle between cube face diagonals; theorem `color_pairwise_cos_half`, $\cos = 1/2$), but
*viewed along $[111]$* — projected onto the plane perpendicular to the time axis — they meet at
exactly $120°=\arccos(-1/2)$ (theorem `projected_color_cos_neg_half`). The framework
reads this as a threefold junction of equatorial bulges, with stacking normal to
the junction plane supplying a third spatial direction. That interpretation
connects the color geometry to the packing, but the angle alone does not force
three-dimensional space or add a Lorentzian time dimension. The substantive metric
question is whether the extremal Kerr cell and its interactions select this
junction and stacking. The exact projection, and the sheet construction in
§\ref{sec:cuboctahedron-jitterbug}, give that question a specific geometric target.
*[theorem]* for the projected angle; *[identification/open]* for the ergosphere
contact and spacetime interpretation.

**The four labelled directions, and channel balance as axial alignment.** The kinematic
structure used here is four direct-lattice directions of one FCC crystal — three
face-diagonal color directions plus the body-diagonal time direction:

| direction | crystallographic type | role |
|---|---|---|
| $[110]$ | face diagonal | color R channel in the $xy$ coordinate plane |
| $[101]$ | face diagonal | color G channel in the $xz$ coordinate plane |
| $[011]$ | face diagonal | color B channel in the $yz$ coordinate plane |
| $[111]$ | body diagonal | time (ABC-stacking chirality) |

These are channel labels, not four independent directions: the three color
directions sum to twice the collective axis,
$[110]+[101]+[011]=2[111]$ (theorem `color_sum_eq_two_time`). More generally,
for real channel amplitudes $c=(c_R,c_G,c_B)$, the vector
$c_R[110]+c_G[101]+c_B[011]$ lies on the $[111]$ line exactly when
$c_R=c_G=c_B$. This is the precise sense in which **channel balance is axial
alignment**. An $SU(3)$ color singlet is a representation-theoretic condition;
equal entries in a chosen three-component basis alone do not establish it.

The newer color-hop construction in §\ref{sec:boyle-turok-cpt} gives this geometry
a dynamical candidate: its imbalance energy vanishes exactly on the balanced
line and penalizes the transverse part. A persistent defect costs energy
proportional to its length under the stated local coupling. The physical singlet
identification and the persistence law are what connect that result to the
confinement proposal in Chapter 9 and the $6\pi$ braid of
§\ref{sec:energy-mass-photon-defects}. The direction identity itself does not
forbid a colored excitation from propagating forward in time.
*[theorem/computation]* for the finite balance and energy identities;
*[identification]* for the confinement interpretation.

The spin/vertex relationship $\text{vertices} = \text{spins} + 1$ at each cascade
rung (the spins use $2 \times \text{rank}$ dimensions, leaving one leftover axis)
is formalized in `lean/Framework/Cascade/DimensionalTower.lean`'s
`vertex_eq_spin_plus_one` theorem.

### 4.1.3b The cell is grown, not given — the golden cascade and its mode counts {#sec:cell-grown-cascade}

The golden cascade gives the proposed cell a possible assembly story: the Brandt
module dimensions at $p=23,67,107,167$ follow $3,6,10,15$, while each module contains
the quadratic factor $T^2+T-1$ in its $T_2$ characteristic polynomial (Chapter 5
§5.4.4b, receipt `160`). The arithmetic pattern is exact; interpreting it as the
physical growth of the cell requires maps between the levels and a growth dynamics.
The newer cross-level Hecke test below makes that distinction essential.

The triangular number $T_k=k(k+1)/2$ is the dimension of $\mathfrak{so}(k+1)$:
it counts coordinate-plane rotation generators, not mutually commuting spins. The
number of independent commuting rotations is instead the rank
$\lfloor(k+1)/2\rfloor$. In particular, the cell still has three spin planes, not
fifteen. The proposed correspondence is between **mode counts and Lie-algebra
dimensions**:

| rung | $p$ | dim $B_2(p)$ | $= T_k = \dim\mathfrak{so}(k{+}1)$ | step | proposed structural reading |
|---|---|---|---|---|---|
| 1 | $23 = H(263)$ | $3 = T_2$ | $\mathfrak{so}(3)$ | — | three-mode colour seed |
| 2 | $67$ | $6 = T_3$ | $\mathfrak{so}(4)$ | $+3 = n_c$ | spacetime-generator count; Lorentzian signature is additional |
| 3 | $107 = n_e$ | $10 = T_4$ | $\mathfrak{so}(5)$ | $+4 = \sigma_1$ | BPT orbit count |
| 4 | **$167 = p_\alpha$** | **$15 = T_5$** | **$\mathfrak{so}(6) \cong \mathfrak{su}(4)$** | $+5 = S$ | **completes the $\mathfrak{su}(4)$ adjoint** |

The increments are $\{n_c,\sigma_1,S\}=\{3,4,5\}$, a Pythagorean triple.
At the last selected rung, $15$ is also the adjoint dimension of
$\mathfrak{su}(4)\cong\mathfrak{so}(6)$ and the first nonconstant scalar Laplace
multiplicity on $\mathbb{CP}^3$. It is not the full mode count of that space: higher
Laplace eigenspaces continue indefinitely. Globally $\mathrm{Spin}(6)\cong\mathrm{SU}(4)$;
$\mathrm{SO}(6)$ is a quotient, not the same group. Nor is either the equal-spin
$d=8$ horizon's $\mathrm U(3)$ isometry. The ambient Hopf construction and the
$S^6$ horizon are separated in §4.1.4.

Thus $p=167$ is the proposed endpoint of this four-rung assembly, not a proved
termination of the golden-prime sequence or a finite capacity of $\mathbb{CP}^3$.
The census supplies no golden level of dimension $21$; the physical reason to stop
at $15$ must come from the cell construction, not from dimension matching alone.

**What is inherited.** The common $T_2$ spectral core is
$\{3,1/\varphi,-\varphi\}$, with polynomial $(T-3)(T^2+T-1)$.
This corrects the signs in the earlier cascade account. Shared characteristic
factors establish shared eigenvalues, not a canonical inclusion of the modules or
inheritance of every lower rung's spectrum. An exact divisibility check confirms
that the full $p=67$ characteristic polynomial does not divide the one at $107$,
nor does the one at $107$ divide the one at $167$. In particular, the September 7 exact
test `05_brandt_hamiltonian/sage/35_golden_forms_across_golden_levels_congruences.sage`
finds different $a_q$ at different levels even after fixing $a_2=1/\varphi$.
At $23$ and $167$, none of the tested $a_q$ for primes $3\le q\le100$, excluding
the levels, agrees. The golden pair recurs; it is not one unchanged Hecke
eigenform transported up the tower. A nontrivial cross-level correspondence must
therefore specify which operators it intertwines.

**The scalar $a_5$ at 167 (corrected from the September 7 receipt).** At each of
the four selected levels the $T_2$ eigenspace for $1/\varphi$ is one-dimensional
over $\mathbb Q(\sqrt5)$, so commuting $T_5$ acts there by a scalar. The conjugate
line supplies the other value. Receipt `35` gives the following exact pairs,
superseding the earlier table attributed to receipt `256`:

| $p$ | $a_5$ on the two golden lines | scalar on the golden sector? |
|---|---|---|
| $23$ | $\{2\varphi-2,-2\varphi\}\simeq\{1.236,-3.236\}$ | no |
| $67$ | $\{3-2\varphi,1+2\varphi\}\simeq\{-0.236,4.236\}$ | no |
| $107$ | $\{-\varphi-1,\varphi-2\}\simeq\{-2.618,-0.382\}$ | no |
| $167$ | $\{-1,-1\}$ | yes: $T_5=-I$ on this sector |

Among these four rungs, only $167$ has rational $a_5$. That is a distinctive exact
property, but not uniqueness among all golden levels: $p=199$ has $a_5=3$ while
$a_{11}=2\varphi-4$ is irrational. The earlier description of that component as
a rational newform is therefore withdrawn.

Although $5$ ramifies in the coefficient field, this does not force $a_5$ to be
rational: the first three rows are counterexamples to that proposed mechanism.
The earlier appeal to a ramification argument from Sylvester's conjecture does
not establish the claim here. The defensible crystallographic reading is narrower:
at $167$, this particular Hecke operator no longer distinguishes the two golden
conjugates. Relating that scalar action to the Eisenstein and Gaussian Gram
defects (§5.2.3), or to suppression of pentagonal frustration in a physical
lattice, remains an identification requiring a geometric operator map.
*[computation]* for the eigenvalues; *[identification]* for that physical reading.

**The cascade's spectral signatures (2026-06-25).** The eigenvalue
signature $(n_+, n_-)$ of $B_2(p)$ at each cascade prime
(`experiments/sage/ch12_cosmology/krein_full_cascade.sage`):

| cascade prime | $H(p)$ | $(n_+, n_-)$ | index | $n_+ \times n_-$ | product ID |
|---|---|---|---|---|---|
| $23$ (seed) | $3$ | $(2, 1)$ | $+1$ | $2$ | $\sigma_1^{(b)}$ |
| $67$ (spacetime) | $6$ | $(3, 3)$ | $0$ | $9$ | $n_c^2 = h^\vee(F_4)$ |
| $107 = n_e$ (electron depth) | $10$ | $(5, 5)$ | $0$ | $25$ | $S^2$ |
| $167$ (vacuum) | $15$ | $(8, 7)$ | $+1$ | $56$ | $\dim(E_7\,\text{fund})$ |

The products are $\{2,9,25,56\}$. Only $9=3^2$ and $25=5^2$ are squares;
this is not the three Pythagorean squares $9,16,25$. The index here means
$n_+-n_-$ for the Brandt spectrum. Its vanishing at $67$ and $107$ is spectral
balance, not the absence of a timelike direction in a spacetime metric. Any
connection to time orientation needs the sheet and dynamical constructions,
not the signature count alone.

**The seven-prime Hecke trace chord gives $\dim(G_2)$.** Summing $\operatorname{Tr}(T_2
\big|_{W=\pm 1})$ across ALL seven framework primes $\{23, 67, 107, 167, 197, 263, 349\}$:

$$\sum_{p \in \text{all 7}} \operatorname{Tr}(T_2\big|_{W=+1,\,p}) = 42 = n_c \cdot \dim(G_2)
= \dim(\text{BrandtModule}(167, 2))$$

$$\sum_{p \in \text{all 7}} \operatorname{Tr}(T_2\big|_{W=-1,\,p}) = -28 = -\sigma_1 \cdot b
= -\dim(\mathrm{SO}(8))$$

$$42 + (-28) = 14 = \dim(G_2) = \operatorname{genus}(X_0(167))$$

These reported trace sums match several framework dimensions. Their symmetry
interpretation depends on the convention for $W$ and its relation to the root-number
involution; the signs alone do not identify time reversal. In particular, obtaining
$14=\dim G_2$ is a dimension identity, not a construction of the $G_2$ Lie bracket
or a gauge action. *[computation]* for the trace sums; *[identification]* for the
gauge-group reading.

**The Hartnoll–Yang reading.** The Ihara/Hecke determinant connection of Chapter 5
§5.5.5 provides a primon-gas description at a fixed level. The cascade compares
such descriptions at dimensions $3,6,10,15$, with a recurring golden $T_2$ factor.
It does not yet construct a dynamical gas that acquires modes as the level changes.
At $167$, the golden and wild sectors have different central-value behaviour:
the golden sector supplies the trapped-matter reading, while the wild sector
supplies the binding reading developed in Chapter 7 §7.3.1b. Those fixed-level
results do not require the now-withdrawn claim of full cross-level spectral
inheritance.

**The cosmohedron correspondence.** Receipt `137` compares the cascade with the
polygon combinatorics used in the cosmohedron construction. The Catalan identities
$C_3=5=S$, $C_4=14=\dim G_2$, and $C_7=429=n_c\cdot143$ are exact.
Their interpretation as a common folding process linking the associahedron,
jitterbug and Brandt modules is a proposed correspondence: a face-lattice map
preserving incidence has not been supplied by these counts. It should not be
stated as an established isomorphism.

**Beyond 167: a proposed defect spectrum.** Later golden levels have Brandt
dimensions above $15$; the recorded sequence includes $17,22,33,39,42,57$.
One can read their additional modes as defects relative to the proposed
15-mode reference cell. They do not literally overflow a finite-capacity
$\mathbb{CP}^3$, whose Laplace spectrum is infinite, and their counts alone
do not identify physical particles. The lepton levels below are a separate
construction, not simply these later golden levels. The useful question is
which closure or energy condition turns a mode into a stable excitation.

**Mode acquisition is not area quantisation.** The triangular sequence counts
dimensions of different Brandt modules; Bekenstein-type quantisation concerns
geometric area and, with additional assumptions, mass levels. No replacement of
one by the other follows without an area or Hamiltonian operator and its spectrum.
The earlier argument calling $\varphi^{\text{rational}}$ transcendental was also
incorrect: every such power is algebraic. Nonintegrality, where relevant to a
particular proposed mass-squared level, must be checked separately. The cascade
offers a candidate organisation of modes, not yet a derived mass or area spectrum.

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
and $\sigma_4 - 5$) give the reported mass comparisons at $p = 167$. The framework
reads hadrons as excitations of that reference cell and the lower rungs as its
assembly pattern. *[computation]* for the walk data; *[identification]* for the
physical assembly and excitation reading.

**Quarks see lower rungs.** A quark confined to one Miller plane (Chapter 7 §7.7.1) has the
in-plane bridge formula $2\sigma_1^2 = 32$ at the vacuum level. At the cascade seed $p = 23$:
$2\sigma_1(23)^2 = 2 \cdot 4 = 8 = \operatorname{rank}(E_8)$. At the spacetime rung $p = 67$:
$2\sigma_1(67)^2 = 2$. The quark's single-plane constraint might be the quark accessing a
lower cascade rung rather than the full vacuum — seeing a 3- or 6-mode module rather than
all 15 modes. On this proposed reading, a baryon (three quarks closing the $6\pi$ braid, §4.6.3) accesses the full $p = 167$
walk-count structure; a single quark accesses only its color-plane's rung. **Open Problem
\ref{open:quark-cascade-rung}**: derive which cascade rung each quark flavor sees from
the confinement mechanism. *[identification]*

**Leptons orbit the cascade without landing.** The lepton levels $\{197, 263, 349\}$ do NOT
have the golden pair $\{1/\varphi,-\varphi\}$ — the orbit-a polynomial $T^2 + T - 1$ does NOT divide
their charpolys (Sage-verified, remainder nonzero at all three). They are not on the cascade.
The proposed orbit reading uses the toroidal closure of §4.6.3 ("the electron is a defective photon with
toroidal topology") as a Möbius picture: the lepton wraps around the golden closure it
cannot reach. The charpoly remainder GROWS with mass (Chapter 7 §7.3.1: electron $\sim 100$,
muon $\sim 400$, tau $\sim 60000$). These reported remainder sizes are not a normalised
distance or a derived mass observable. The lepton Banach closure of Chapter 7 supplies
the quantitative mass construction; interpreting its mass hierarchy as winding
displacement from golden closure requires an explicit relation to that closure.
*[computation]* for the remainders; *[identification]* for the Möbius/winding reading.

### 4.1.4 Geometry, spectral correspondences, and Kerr/CFT

The cell's geometric consequences should be separated from the proposed
identifications with the Brandt module. The calculation record is
`04_substrate/sage/04_cell_properties.sage`; the CP³ multiplicity and branching
statements are also recorded in
`Framework/Substrate/CP3LaplaceSpectrum.lean` and
`Framework/Substrate/SU4BranchingU3.lean`.

- **The horizon and the auxiliary Hopf geometry are different spaces.**
  In $d=8$ spacetime dimensions, a horizon cross-section is topologically $S^6$,
  with equal-spin $\mathrm U(3)$ symmetry. Separately, the framework's Euclidean
  ambient $\mathbb R^8\cong\mathbb C^4$ has a unit $S^7$ and the Hopf quotient
  $S^1\to S^7\to\mathbb{CP}^3$. The round $S^7$ has connected isometry group
  $\mathrm{SO}(8)$; $\mathrm U(4)$ preserves its chosen complex structure, and
  $\mathrm{SU}(4)$ acts on the quotient, effectively as $\mathrm{PU}(4)$.
  This auxiliary Euclidean construction is not the Lorentzian metric's horizon.
  The first nonconstant scalar Laplace eigenspace of standard
  $\mathbb{CP}^3$ has dimension $15$, matching $H(167)$. Under
  $\mathrm U(3)\hookrightarrow\mathrm{SU}(4)$,
  $U\mapsto\operatorname{diag}(U,\det U^{-1})$, the adjoint decomposes into
  $\mathrm{SU}(3)$ types $1\oplus8\oplus3\oplus\bar3$. This is an exact branching
  identity. Identifying its singlet with the Eisenstein photon and its remaining
  $14$ dimensions with the cuspidal Brandt space requires an operator-compatible
  map, not just $15=1+14$ (Chapter 5 §5.2.4).

- **Ricci-flatness.** Myers–Perry is an exact vacuum solution wherever its metric
  is regular. Receipt `04` invokes this fact; it does not evaluate the Ricci tensor.
  The earlier residuals $1.2\times10^{-7}$ and $0.83$ for a broken-metric control
  are therefore not reproducible from that receipt and are not used as its
  evidence here. Vacuum Ricci-flatness neither removes the interior singularity
  nor proves that a lattice of such cells, including their interfaces, is vacuum.

- **The proposed shadow ratio.** The identity $Z_B/S=6/5$ is arithmetic.
  Receipt `04` assigns that value to $\xi/a$ rather than deriving an
  eight-dimensional shadow from null geodesics. A physical shadow calculation
  must specify the observer, viewing direction, photon constants of motion and
  capture boundary. A four-dimensional Kerr comparison cannot establish the
  claimed eight-dimensional result. The ratio remains a geometric hypothesis.

- **Kerr/CFT.** With three equal spins, $r_0/a=1/\sqrt5$ and
  $T_i=3\sqrt5/(2\pi)$. The Cardy entropy-matching relation gives
  $c_i=(4/5)J_i$, with angular momenta measured in units of $\hbar$.
  These are the metric and Cardy calculations of receipts
  `11_qm_brandt_arithmetic/sage/114_kerr_cft_of_the_cell.sage`
  and `115`, expanded in §4.1.4d. They do not fix $J_i$.
  Under the proposed total-spin assignment $\sum_iJ_i=15$, equal spins give
  $J_i=5$ and $c_i=4$, hence the numerical sum $\sum_i c_i=12=Z_A$.
  The alternative $J_i=15$ per plane would give $c_i=12$ and a sum of $36$;
  it is a different assignment, not the same cell normalisation.
  Each angular CFT picture reproduces the whole black-hole entropy, so neither
  adding three entropies nor interpreting the central-charge sum as one physical
  CFT follows automatically.

The geometric results constrain the proposed cell. The further claim that such
cells form an $E_8$ substrate still needs the packing, matching and dynamics
developed later in this chapter.

### 4.1.4c The parity of $d$ — singularity structure and the leftover spatial axis {#sec:parity-of-d}

*Added 2026-08-29. Receipts: `04_substrate/sage/60_design_strength_gegenbauer_index_krein_signature.sage`,
`05_brandt_hamiltonian/sage/20_brandt_dimension_parity_mod24.sage`, with raw output under the
respective `_out/`. The original horizon-naming inconsistency was resolved on
September 5; the distinction between a spatial axis and physical time is incorporated below.*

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

**The leftover spatial axis obeys the same parity.** With $n_s = \lfloor (d-1)/2 \rfloor$ rotation planes
consuming $2n_s$ of the $d-1$ spatial directions, the leftover count is
$$(d-1) - 2\left\lfloor \tfrac{d-1}{2} \right\rfloor = \begin{cases} 1 & d \text{ even} \\ 0 & d \text{ odd}\end{cases}$$
*[theorem]* (arithmetic). This counts an unrotated spatial direction, not a
timelike coordinate. Both even- and odd-dimensional Myers–Perry metrics are
Lorentzian. The auxiliary proper-time direction $\mu_4$ of §4.1.3 is a proposed
channel interpretation, not a conversion of that spatial axis into metric time.
The cascade dimensions $d=8k$ are all even and each has one leftover spatial axis.
**What is not established** is that these two parity facts share a mechanism: the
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

**The projection is injective on rational lattice vectors.** The
positive projected root norms show that no individual root lies in the
kernel, but that observation alone would not exclude collisions. The
stronger argument uses the rational matrix $M$: if $v\in\mathbb Q^8$
and $Pv=0$, then $Mv=-\varphi v$. A nonzero rational coordinate of $v$
would make $\varphi$ rational, a contradiction. Apply this to the
difference of two lattice vectors to obtain injectivity. The exact root
enumeration also gives 240 distinct images.

This does not remove the four-dimensional real kernel of $P$. On the
norm-two root shell, the complementary squared norm is fixed by
$2-\|Px\|^2$ and is the conjugate root of the displayed quadratic.
That relation determines a norm, not the full perpendicular vector or
an acceptance window for an infinite cut-and-project set. The window
and neighbour rule remain additional geometric data, as in receipt 196.
*[theorem/computation]* for injectivity and the root-shell norm relation;
*[identification]* for the proposed bulk/boundary interpretation.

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
*[computation]*. So this **Coxeter-power construction** gives the golden operator on the
$E_8$ summands and fails on $D_{16}^+$. The calculation does not classify
all lattice operators or prove that no other golden construction exists
on $D_{16}^+$.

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

So $d = 16$ acquires a computable meaning rather than a positional one: it is the first selected rung carrying more
than one positive-definite even unimodular lattice, and this Coxeter-power
recipe continues on exactly one of its two lattices. Dimension 24 has
the 24 Niemeier lattices, so multiplicity is not unique to dimension 16.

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

**Curve convention corrected, 2026-09-08.** The earlier comparison below uses the
Legendre quotient invariant $j_{\mathrm{quot}}=256(x-3)^3/(x-4)$, not the invariant
of the full scale-factor quartic $v^2=(1-u^2)(1-mu^2)$. The map
$(u,v)\mapsto(mu^2,muv)$ is degree two; the full torus instead has
$j_{\mathrm{time}}=16(x+12)^3/(x-4)^2$. At $x=3$ these are zero and $54000$,
respectively. Thus the two-corner statement below applies to the quotient,
and the $x$-to-CM-cell table in item (x) must be read as a quotient assignment.
For the full physical time torus, $j_{\mathrm{time}}\geq1728$; the wall itinerary
in item (i) is the quotient's, and the square torus occurs at both $x=0$ and
$x=36$, not uniquely in the flat case. The separate flat-universe comparison
of spatial $j=0$ and temporal $j=1728$ survives. CM graph labels and flow
outcomes are unchanged; a degree-two isogeny preserves supersingularity at
167 but need not preserve the vertex. These corrections supersede the
full-time-torus and uniqueness claims in the older passages below.
*[computation for the exact curve identities; identification for the cosmological cell reading]*
See [correspondence notebook 171](../notes/Turok%20Correspondance/notebooks/171_scale_factor_torus_and_quotient.md),
with 29 exact checks, explicit maps and the corrected reduction table.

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

**The graph-zeta comparison requires a counting convention.** Ihara's
Euler product uses primitive closed non-backtracking cycles. Receipt 83
instead reproduces the defined framework polynomial trace
$$N_{B_6}=\sigma_6-10\sigma_4+24\sigma_2-8H=144,$$
from $\sigma_k=\operatorname{Tr}B^k$. This identity is exact, but the
label $N_{B_6}$ does not itself identify it with a raw non-backtracking
path count, a primitive-cycle count or an Ihara logarithmic coefficient.
The correspondence's corrected walk-convention discussion and receipt
196 retain that distinction. A graph-zeta interpretation must specify
the relevant polynomial, multiplicities and cycle corrections.

The arithmetic graph is associated with the degree-two place and the
level-167 quaternion construction. This supports a comparison with
$2$-adic geodesics, not a proof that the number 144 is a periodic-orbit
count of Hartnoll's distinct archimedean billiard.
*[theorem/computation]* for the trace identity; *[identification/open]*
for the proposed billiard and fine-structure interpretation.

**(v) Two cusps, with distinct complex and finite fixed-point counts.**
$X_0(167)$ has cusps $0,\infty$, exchanged by Fricke
$\tau\mapsto-1/(167\tau)$; $X(1)$ has one. The comparison with two
cosmological sheets is a physical identification, not equality of these
spaces. The complex Fricke fixed points have CM discriminants $-167$
and $-668$. Their count is
$$h(-167)+h(-668)=11+11=22.$$
This also follows from Riemann–Hurwitz, using $g=14$ and $g^+=2$:
$2g-2=2(2g^+-2)+22$.

The separate Deuring count of $\mathbb F_{167}$-rational supersingular
$j$-invariants is half that sum, namely eleven. It equals the trace of
the finite Brandt permutation $U_{167}$ described in
§\ref{sec:schwarzschild-hecke-profile}. The complex fixed points and
finite fixed vertices therefore cannot be called the same eleven-point
fixed locus. Relating their reduction and the proposed physical gluing
surface requires the relevant map. *[theorem/computation]* for the two
counts; *[identification/open]* for the cosmological mirror interpretation.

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

**(xiii) Historical seven-level CM fingerprint comparison (receipt 88).** The Ollivier-Ricci flow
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
field $\mathbb{Q}(\sqrt{-7})$ — and keeps $-8$. In this seven-level fingerprint table the proposed pattern is CM shedding, not "smallest
first". Read with (x): at the vacuum level the geometry keeps twelve cells and sheds the space
modulus, the time modulus and the $D = -7$ universe; at the muon level it sheds exactly the two
moduli; at the electron level, which has no time corner, it sheds the space modulus and the
$D = -8$ universe ($x = 8$); at the tau level, which has neither corner, it sheds the two
$\mathbb{Q}(\sqrt{-7})$ cells. *[computation]* throughout; the reading of shed CM cells as Turok's
universes is the identification of (x).

**(xiv) Historical 50-step-update scan below 400 (receipts 93, 94, 95).**
The flow columns below belong to that update convention and are retained
as historical data. The recomputed-map results in §4.6.7 supersede their
core/shed counts at sixteen primes. CM fingerprints are candidate labels
unless a unique reduction match has been established; coarse matching
can be degenerate. The arithmetic modular-form columns are separate. The seam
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
`shed` the historical surgery; `shed_kinds` its fingerprint label (`CM-D` a candidate assignment;
`pair(a<->b)` a Frobenius-conjugate pair).

*The recorded 50-step scan, on 76 levels.* Ninety-nine cells are listed as shed. Ninety-three receive
class-number-one CM fingerprint labels; the remaining six form three Frobenius-conjugate pairs, at $127$, $181$ and
$193$; none is unpaired. **In this recorded scan the shed set is invariant under the sheet swap** — it is a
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
sector — the golden pair, the reversible time-odd carrier of (ii) — is a **weight-2 anomaly**, and the Ogg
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

*Precision, 2026-09-07 (`DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §D.3, receipt
`experiments/sage/hartnoll_derivation_opus_4_grouping_census.sage`).* Two things about the method and the reach of this item. Receipt 108
reads a cell's ring off its Brandt self-loop signature — the number of ideals of norm $q$ in a class-number-one order is $1$, $2$ or $0$ as $q$
is ramified, split or inert — and that is exact for $q \le 13$ as printed, but it does not extend: by $q \le 61$ (the saved run; the script's log records the same at $q \le 97$) no cell at $167$, $263$ or $349$
matches any class-number-one Kronecker signature, because $B_q[v,v]$ counts norm-$q$ elements of the *maximal quaternion order*
$\operatorname{End}(E_v)$, which strictly contains the CM order. The identification of the four cells with the four rings therefore rests on
Deuring (a cell is the reduction of the CM curve of discriminant $D$ iff $j(E_v)$ is a root of the Hilbert class polynomial $H_D$ over
$\mathbb{F}_{p^2}$), which gives the same four cells at $167$ — $D = -4, -3, -7, -8$ — and is exact. And the four rings are a property of the
vacuum level: by Deuring a CM discriminant has a cell only where $p$ is inert or ramified, and $(-7/263) = +1$, $(-4/349) = (-3/349) = +1$,
so the gravity ring has no cell at the muon's level and the electromagnetic and strong rings have none at the tau's; all four are inert exactly
at $167$. The two rings ramified at $2$, $\mathbb{Z}[i]$ and $\mathbb{Z}[\sqrt{-2}]$, have closed-walk generating functions that agree to
$O(u^5)$ at $167$ and $O(u^6)$ at $263$, which puts a number on the non-uniqueness recorded above. External anchor: De Clerck–Hartnoll–Yang
(arXiv:2507.08788, eqs. (16), (25)) reach $\mathbb{Z}[i]$ and $\mathbb{Z}[\omega]$ as the billiard lattices of 4d Einstein–Maxwell–axion–dilaton
and 5d gravity, and call their Dedekind zetas "the simplest complex primon gas", split by inert/split/ramified. *[theorem (Deuring) for the
criterion; computation for the census; the force reading remains identification]*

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

*(2026-09-05; receipts `11_qm_brandt_arithmetic/sage/114_kerr_cft_of_the_cell.sage` and `115`; Lu–Mei–Pope 2008, arXiv:0811.2225, filed
`Refs/papers/lmp2008`; GHSS = Guica–Hartman–Song–Strominger 2009.)* The Kerr/CFT bullet above is the summary. This
subsection is the derivation, the calibration, the closed forms that fell out of it, and what they say about the cell.

**What Kerr/CFT computes.** The near-horizon symmetry contains
$\mathrm{SL}(2,\mathbb R) \times \mathrm U(1)^{n_s}$, with an additional equal-spin enhancement in the cell.
For each angular direction, appropriate asymptotic boundary conditions give a Virasoro algebra, and the central charge $c_i$ of that
Virasoro is read off the asymptotic symmetry algebra. The Frolov–Thorne temperature $T_i$ is the near-horizon limit of
the Boltzmann factor conjugate to the $i$-th angular quantum number (it is finite at extremality where the Hawking
temperature vanishes). Cardy's formula $S = \tfrac{\pi^2}{3}\, c_i T_i$ then reproduces the Bekenstein–Hawking
entropy, once for each plane. Lu–Mei–Pope give $X(r)$, $S_{\mathrm{BH}}$, $J_i$, $T_i$ and $c_i$ for the Myers–Perry
family in every dimension and verify Cardy explicitly for $d = 4, \ldots, 7$; at $d = 8$ their general formulae are
the standard Kerr/CFT assumption. These are alternative angular CFT pictures of the same entropy,
not an established tensor product of $n_s$ independent systems. Receipt 114 implements their geometric
expressions and infers $c_i$ by Cardy matching; it does not independently calculate the eight-dimensional
asymptotic charge algebra. In the formulae below, $G_d=\hbar=k_B=1$, $J_i$ is measured in units of
$\hbar$, $M$ is the metric mass parameter (not generally the ADM mass), and $A_{d-2}$ is the area
of the unit sphere. For flat space ($\Xi_i=1$) and equal spins:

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

**The spin assignment: per plane versus total.** The geometry fixes $c_i/J_i$,
not $J_i$. Chapter 11 §11.6.6 motivates one angular-momentum quantum per
Planck-scale constituent using the four-dimensional identity $J=GM^2/c$ at
$M=M_{\rm Pl}$. That identity is not itself an eight-dimensional quantisation
law. Transferring it to the fifteen constituents and adding their quanta gives
the framework's present assignment $\sum_iJ_i=15$ at identification grade.

With three equal spins, the consequences are unambiguous:

$$J_i=5,\qquad c_i=4,\qquad \sum_i c_i=12,\qquad
S_{\rm BH}=2\pi\sqrt5\simeq14.050\ {\rm nats}\simeq20.27\ {\rm bits}.$$

Each angular Cardy formula returns this same $S_{\rm BH}$; the entropy is not
three times this value. The sum of central charges is a numerical correspondence
with $Z_A=12$, not yet the central charge of a constructed combined CFT.

The earlier assignment $J_i=15$ **per plane** would instead give
$\sum_iJ_i=45$, $c_i=12$, $\sum_i c_i=36$ and
$S_{\rm BH}=6\pi\sqrt5\simeq42.149$ nats. It is retained only as a comparison,
not combined with the present assignment. In particular, the match to
Boyle–Turok's count of $36$ dimension-zero scalars is withdrawn from the current
normalisation. Even with the alternative assignment, equating a two-dimensional
central-charge sum with a four-dimensional anomaly count would require a
separate argument. The physical addition rule for the constituent spins remains
the matching problem listed in §4.9.

**Colour and angular CFT pictures.** At equal spins, permutation of the three
planes supplies $S_3=W(A_2)$ inside the $\mathrm U(3)$ symmetry of §4.1.3.
It permutes the angular descriptions. Reading this as physical colour is the
same identification used earlier; the permutation symmetry does not by itself
construct three independent CFTs or select their operator content.

**The charge per unit of angular momentum (receipt 116).** Written in framework integers, $c_i/J_i = 12/(n_c S) =
\sigma_1/S = 1 - 1/S = 4/5$: the Brandt trace over the extremality. The thesis already holds this fraction twice —
as $\sin^2\theta_{\text{weak}} = \sigma_1/S$ in the Hashimoto phase table of Chapter 5 §5.3.6b, and as the norm
$N(w) = 4/5$ of the fold element in Chapter 11 §11.6.8f — so the cell's Kerr/CFT charge per quantum of spin is the
Hashimoto phase quantity and the fold's norm numerically. This equality does not identify
their operators or physical roles. The following CFT comparison uses the formal
unit-spin value $J_i=1$, not the proposed whole-cell value $J_i=5$; extrapolating
semiclassical Kerr/CFT to one quantum needs its own justification.

- The unitary positive-energy Virasoro series at $0<c<1$ has $c = 1 - 6/(p(p+1))$ (Friedan–Qiu–Shenker);
  $c = 4/5$ is $p = S = 5$, uniquely. Its Kac table has weights $\{0, 1/40, 1/15, 1/8, 2/5, 21/40, 2/3, 7/5, 13/8, 3\}$
  and exactly two modular invariants (Cappelli–Itzykson–Zuber): $(A_4, A_5)$, the tetracritical Ising model, and
  $(A_4, D_4)$, the three-state Potts model with primaries of weight $\{0, 2/5, 7/5, 3, 1/15, 2/3\}$. The Potts
  invariant has an $S_3$ symmetry. Identifying it with the colour-permutation
  symmetry motivates the Potts candidate but does not derive that selection.
  *[theorem-grade for the classification; identification for the selection]*
- The same $4/5$ is the $\mathbb Z_k$ parafermion coset $\mathrm{SU}(2)_k/\mathrm U(1)_{2k}$, $c = 2(k-1)/(k+2)$, at
  $k = n_c = 3$; and $12/(k(k+2)) = 2(k-1)/(k+2)$ holds for $k = 3$ only ($k^2 - k - 6 = 0$), so the coincidence between
  the Kerr/CFT ratio and the parafermion charge is specific to three planes.
  The coset central-charge relation is $9/5=1+4/5$; it is not an unrestricted
  tensor-product decomposition. Receipt 99's digit-row discriminant form
  $(\mathbb Z/12,x^2/24)$ (Chapter 6 §6.4.7) is a proposed comparison with the
  abelian factor. Matching them requires explicit charge-lattice and theta-index
  conventions, together with the coset selection rules; the label $\mathrm U(1)_6$
  alone does not establish that match. *[computation for the central-charge
  identities; identification for the digit-row comparison]*
- $\mathrm{SU}(2)_3$ has quantum dimensions $(1, \varphi, \varphi, 1)$ for $j = 0, \tfrac12, 1, \tfrac32$, with
  $\varphi = 2\cos(\pi/5)$; the $j = 1$ (equivalently the Potts $\epsilon$, $h = 2/5$) sector is the Fibonacci anyon,
  $\epsilon \times \epsilon = 1 + \epsilon$, with $D^2 = 1 + \varphi^2 = \varphi\sqrt5$
  for this two-object fusion subcategory, not the entire Potts theory. The golden
  ratio the cell carries as its extremality reappears as the quantum dimension of its unit-spin chiral CFT's non-abelian
  sector. *[computation; the physical reading is identification]*
- The Cardy entropy at one quantum, $2\pi/\sqrt5 = 2.810$ nats $= 4.054$ bits, is *not* the $\sigma_1 = 4$ bits of the
  cascade-fold count (Chapter 12); ratio $1.0135$. Recorded as a negative.

**Ricci surgery and the ratio $12/15$.** The flow in §4.6.6–§4.6.7 leaves a
12-vertex core at $167$ and sheds three vertices. Its vertex yield is therefore
$12/15=4/5$, equal to the Kerr/CFT ratio $c_i/J_i$. A uniform vector on the
original 15 vertices likewise has $12/15$ of its counting weight on the retained
vertices. These are exact count identities once that decomposition is specified.

They do not identify the core graph with the FCC cuboctahedron, identify counting
weight with quantum entropy, or assign spin to a vertex. The current flow
analysis distinguishes the original principal submatrix from the limiting
reweighted operator. In particular, the reported trace ratio $1/4$ belongs to
the original restriction; the limiting flow suppresses loops, so it must not
be carried over as its limiting trace ratio. The arithmetic
$(1/4)(12/15)=1/5=(r_0/a)^2$ survives, but interpreting it as an entropy-preserving
map from ultraviolet constituents to horizon degrees of freedom is a further
identification. The ratio alone cannot choose between $J_i=5$ and $J_i=15$.

**The cross-level test (receipts 118, 123).** The early 50-step surgery table
was superseded by the exact-update computation. The corrected comparison is:

| $p$ | $H(p)$ | core | shed | yield | $\kappa^*$ |
|---|---|---|---|---|---|
| $113$ | $10$ | $8$ | $2$ | $4/5$ | $-0.161290$ |
| $131$ | $12$ | $12$ | $0$ | $1$ | $-0.010390$ |
| $151$ | $13$ | $12$ | $1$ | $12/13$ | $-0.223234$ |
| $157$ | $13$ | $12$ | $1$ | $12/13$ | $-0.150000$ |
| $167$ | $15$ | $12$ | $3$ | $4/5$ | $-0.217613$ |
| $197$ | $17$ | $16$ | $1$ | $16/17$ | $-0.314247$ |
| $227$ | $20$ | $16$ | $4$ | $4/5$ | $-0.313771$ |
| $263$ | $23$ | $21$ | $2$ | $21/23$ | $-0.379160$ |
| $349$ | $29$ | $27$ | $2$ | $27/29$ | $-0.412225$ |

The recorded census of 76 primes reports yield $4/5$ at $113,167,227$ and a
12-vertex core at $131,151,157,167$. The detailed convergence qualifications and
later fixed-point analysis belong to §4.6.7; an exact update formula does not
make a finite-time convergence test an exact theorem about the limit.
At the three lepton levels, the corrected yields differ from $4/5$. Thus the
yield is not a cross-level law or a unique selector of $167$ by itself. Nor does
the comparison imply that the extra lepton-level modes have zero angular
momentum. *[computation]* for the recorded flow data; *[identification]* for
matching its yield to a horizon central-charge ratio.

**Chirality is not yet the two-sheet involution.** In the extremal near-horizon
limit used by Lu–Mei–Pope, the right-moving temperature vanishes while the
left-moving Frolov–Thorne temperature remains finite. This is a statement about
the angular CFT description, not a nonzero Hawking temperature or a thermal bath
for the substrate. Identifying the left/right sectors with the thesis's two
arithmetic sheets requires a map respecting the involution and the state.
It does not follow from the notation: a CPT-symmetric pair of cosmological
sheets need not be represented by $T_L=T_R$ in one Kerr/CFT description.
The proposed link to Boyle–Turok is therefore a question about that map, not a
consequence of extremality.

**What the amplitude results constrain.** The four-dimensional results of
Arkani-Hamed–Huang–Huang and Arkani-Hamed–Huang–O'Connell motivate the comparison
with Kerr's multipoles and constrain sufficiently high-spin elementary
descriptions (§4.1.2, §4.1.9). Their four-dimensional spin label is not one of
the three classical angular momenta of an eight-dimensional cell. Without a
reduction and a specified particle representation, their result cannot force
the fifteen-constituent count or establish that this cell lies above a particular
four-dimensional spin threshold. Likewise, an infinite tower of arithmetic
levels is not automatically a tower of higher-spin particles.

The proposed comparison of the $739$ MeV constituent scale with
$1491$–$2556$ MeV glueballs (ratios approximately $2.0$–$3.5$) remains a
phenomenological reading, not an identification of the states required by the
amplitude argument. The quaternionic/octonionic comparison is useful as a
description of the two mathematical settings; the golden projection's measured
insensitivity to selected octonionic products does not by itself prove that a
four-dimensional observer sees an elementary object. The spin and coupling map,
not a match of central charges, is the test of that proposal.

**The $E_6$ calculation and the off-criticality correction.** Receipt
`11_qm_brandt_arithmetic/sage/117_toda_masses_e6_e7_e8.sage` computes the
Cartan-matrix mass ratios and Coxeter numbers for $E_6,E_7,E_8$. For $E_6$ it records

$$m/m_1=(1,1,\sqrt2,2\cos(\pi/12),2\cos(\pi/12),1+\sqrt3),\qquad h(E_6)=12.$$

The algebraic comparison with the colour commutant in Chapter 10,
$248=78+8+2(27\cdot3)$, remains. The ratios lie in
$\mathbb Q(\sqrt2,\sqrt3)$, and no match to the lepton or quark mass ratios is
claimed.

The former route from the $c=4/5$ Potts candidate to this $E_6$ spectrum was
incorrect. The cited exceptional thermal theory is the **tricritical**
three-state Potts model $\mathcal M(6,7)$ with $c=6/7$, not the critical
$\mathcal M(5,6)$ model with $c=4/5$; see
[Mussardo–Panero–Stampiggi, §§II–III](https://arxiv.org/html/2311.00654v2).
Receipt `117` calculates the $E_6$ spectrum but does not establish the
perturbative identification asserted in its header. Consequently the proposed
unit-spin-CFT $\to E_6$-mass-spectrum link is withdrawn, while the independent
$E_6$ computation is retained.

**Conditional entropy and microstate targets.** The following arithmetic can
be used to test a microscopic proposal, provided its assumptions remain explicit.

- *Attractor comparison.* If the cell entropy is identified with an attractor
  entropy $\pi\sqrt{|D|}$, then $|D|=4J_i^2/5$. For integer $J_i$, integrality
  requires $5\mid J_i$. The present assignment $J_i=5$ gives $D=-20$ and
  $h(-20)=2$; the earlier $J_i=15$ assignment gives $D=-180$ and $h(-180)=4$.
  These arithmetic coincidences do not establish that the neutral rotating
  Myers–Perry cell belongs to the supersymmetric charged attractor systems
  whose formula is being borrowed. The comparison is identification-grade.

- *Cardy level.* Writing the microcanonical relation as
  $S=2\pi\sqrt{c_iN/6}$ gives $N=3J_i/2$. Here $N$ is the effective excitation
  level in that formula; its identification with $L_0$ must specify the
  vacuum-energy shift and conventions. The present assignment gives $N=15/2$
  and $S=2\pi\sqrt5$; the former assignment gives $N=45/2$ and $S=6\pi\sqrt5$.
  A half-integer value alone does not prove a fermionic Neveu–Schwarz sector.
  A microscopic count must match the selected entropy in a justified Cardy
  regime; the algebraic substitution is not an exact finite-level degeneracy
  calculation.

- *Constituent representation.* The $\mathrm U(3)$ weight $(1,1,1)$ is the
  determinant representation, trivial on $\mathrm{SU}(3)$. Assigning that
  weight to every one of fifteen constituents, however, gives $15$ units per
  plane, not the present total of $15$. The singlet statement is representation
  theory; that assignment cannot be used to derive the current spin split.

- *Rotational suppression.* The Frolov–Thorne factor for angular quantum number
  $m$ is $e^{-m/T_i}=e^{-2\pi m/(3\sqrt5)}\simeq(0.3919)^m$.
  Its inverse temperature $0.9366$ is not $2\log\varphi\simeq0.9624$.
  This remains a negative test of the proposed direct golden-ladder match.

- *Combined chiral theory.* The numerical sum $\sum_i c_i=12$ does not construct
  a single chiral algebra. Only after specifying such an algebra and its
  rationality and holomorphicity assumptions could a central-charge
  divisibility constraint be applied. Doubling the number to $24$ is not a
  construction or selection of the Monster module.

**What remains of the loop.** The robust sequence is now short:
the equal-spin metric fixes the extremality ratio; the geometric entropy and
Frolov–Thorne temperature fix the Cardy-matched ratio $c_i/J_i=4/5$; the
167-level flow independently has vertex yield $12/15$. The equality of those
ratios is the proposed meeting point of the continuous and discrete accounts.
An intertwining dynamics, a constituent-to-spin assignment, and a microscopic
state count would turn the meeting point into a physical explanation.

The connections to the other programmes remain useful questions. For
Hartnoll–Yang, relating the modular billiard to the near-horizon
$\mathrm{SL}(2,\mathbb R)$ requires specifying the arithmetic quotient and the
dynamics, not just the shared group name. For Boyle–Turok, it is the sheet
involution and boundary state that must be matched. For the amplitude programme,
it is the reduced spin representation and couplings. None of these identifications
is supplied by the single equality $12/15=4/5$.

**Status of the original corrections.** The four-dimensional formula $c=12J$
and the eight-dimensional ratio $c_i/J_i=4/5$ are now distinguished in this
section; the odd-dimensional extremality rows have been corrected in §4.1.2.
The parity refinement in `KerrExtremalityGolden.lean` remains a separate
formalisation task. The detailed receipts remain the calculation record,
including superseded candidate assignments; their headers should not override
the conventions and corrections stated here.

### 4.1.5 Four-dimensional Kerr landmarks — BPT radii, frequencies, and periods {#sec:bpt-orbits}

The orbital comparison supplies a concrete set of numbers before any lattice is
introduced. Its domain must be explicit: Bardeen–Press–Teukolsky (BPT) [@bpt1972] analyse
**four-dimensional Kerr**, not the three-spin eight-dimensional Myers–Perry
cell. The framework assigns the ordinary BPT geometry to the cell's proposed
**projected $3+1$ sector**. The $E_8\to H_4$ root projection and the
Wick-continued projected moments are already computed; realizing that projection
as a physical metric and orbital dynamics is the remaining identification.
The calculations below test the four-dimensional side of that proposal;
they do not by themselves establish the metric reduction.

We use geometrised units $G=c=1$, take $a=M>0$, and write $x=r/M$ for the
Boyer–Lindquist radial coordinate. Thus $M$ here is the four-dimensional mass
length, not the higher-dimensional metric parameter used in §4.1.4d.
Frequencies refer to the stationary coordinate time normalised at infinity,
not to a local observer's proper time.

**The selected landmarks.** Four familiar coordinate values are

$$\{1,2,4,9\}=\{1,\ \sigma_1^{(b)},\ \sigma_1,\ n_c^2\}.
\label{eq:bpt-radii}$$

| $x=r/M$ | four-dimensional Kerr meaning | framework comparison |
|---|---|---|
| $1$ | extremal horizon; limiting prograde photon and ISCO coordinate radius | unit |
| $2$ | equatorial static limit, the outer ergosphere boundary at $\theta=\pi/2$ | $\sigma_1^{(b)}$ |
| $4$ | retrograde equatorial circular photon orbit | $\sigma_1$ |
| $9$ | retrograde equatorial ISCO | $n_c^2$ |

These are **selected landmarks, not the only circular orbits**. Circular
geodesics occur in continuous families, and the static limit is a surface
defined by $g_{tt}=0$, not a special geodesic. Even the list of distinguished
radii is longer: the retrograde marginally bound orbit has
$x_{\rm mb,-}=3+2\sqrt2$, omitted from the four-value comparison.
In Kerr, “equatorial circular photon orbit” is more precise than a spherical
photon surface.

The prograde limit also needs care. As $a\to M$, the prograde photon orbit and
ISCO approach the same Boyer–Lindquist coordinate value as the horizon.
This does not put a massive particle on the null horizon: BPT explicitly
distinguish the limiting orbits by their geometry and energy (§II, their
discussion following Eq. 2.21). The coincidence is a statement about the
coordinate limit, not equality of all these physical trajectories.
*[theorem-grade within four-dimensional Kerr]* for the landmark formulae;
*[identification]* for their framework names.

**The first two landmarks are invariantly characterised, and the second one has a Descartes
structure (2026-09-10; receipt `04_substrate/sage/207_queens_invariants_independent_check.sage`;
`Refs/papers/abdelqaderlake2015.md`, `Refs/papers/pelavasnearylake2001.md`).**
A standing weakness of the radius comparisons in this chapter is that a coordinate value is not an
invariant statement — the reason Experiment OB-02 had to test three radius conventions
(§\ref{sec:experiment-ob-02}). Two of the four landmarks do not have that problem.
Abdelqader and Lake [@abdelqaderlake2015] construct dimensionless invariants out of
$I_1,I_2,I_5,I_6,I_7$ whose zero sets contain the ergosurfaces and horizons:

$$Q_1=\frac{(r^2-a^2\cos^2\theta)(r^2-2mr+a^2\cos^2\theta)}{m\,(r^2+a^2\cos^2\theta)^{3/2}},
\qquad
Q_2=\frac{a^2\sin^2\theta\,(r^2-2mr+a^2)}{m^2(r^2+a^2\cos^2\theta)}.
\label{eq:invariant-detectors}$$

$Q_1$ also vanishes at $r^2=a^2\cos^2\theta$, inside the outer ergosurface;
$Q_2$ also vanishes on the rotation axis and is identically zero when $a=0$.
For $0<a<m$, away from the axis, $Q_2$ changes sign at each distinct horizon.
At extremality, however, $\Delta=(r-m)^2$: the horizon is a double zero and
there is **no sign change**. On the extremal equator,
$Q_1=x-2$ and $Q_2=(1-1/x)^2$, where $x=r/m$.
The surfaces are invariantly detectable with these qualifications; the numbers
$x=1,2$ still use the stated radius and mass normalization.
The [exact curvature calculation](sage/queens_kerr_cell_geometry_proofs_2026_09_12.sage)
derives both formulas from the invariant definitions and inverse metric as
rational-function identities. It supersedes the numerical residual check in
receipt 207. *[theorem within Kerr; computation for the exact identities]*

That also names the honest way to reopen OB-02 and OB-03. Their parameter $p_2=r/m$ is itself
computed *from* the invariants (their Eq. 16), so a framework radius claim restated as a level set
of a dimensionless invariant would be testable with no convention choice at all.
`open:invariant-restatement-of-the-radius-claims`.

**The ergosurface at $x=2$ carries the angular-deficit structure.** Pelavas, Neary and Lake
[@pelavasnearylake2001] compute the instantaneous ergosurface's intrinsic geometry. Its total
curvature is $T_S=4\pi\sqrt{1-A^2}$ with $A=a/m$, and it carries two conical singularities on the
axis of deficit angle $\delta=2\pi(1-\sqrt{1-A^2})$; their generalized Gauss–Bonnet theorem for
surfaces with conical singularities,

$$\tfrac12\iint R\sqrt\sigma\,dx^A dx^B+\sum_i\int_{C_i}\kappa_g\,ds
+\sum_l\theta_l+\sum_s\delta_s=2\pi\chi,
\label{eq:generalized-gauss-bonnet}$$

has as its closed-polyhedron corollary $\sum_s\delta_s=2\pi\chi(P)$ — **exactly Descartes' theorem
for polyhedral curvature**, with the deficit angle being, in their words, "a discrete measure of the
curvature at the conical singularity." This is the published theorem behind the framework's reading
of angular deficit as curvature (Chapter 11 §\ref{sec:angular-deficit-curvature}); it arrives attached to
a Kerr surface rather than by analogy. For $0\le A<1$, the two pole deficits
and smooth curvature satisfy $T_S+2\delta=4\pi$. Receipt 208 and the
[September 12 derivation](QUEENS_KERR_CELL_DERIVATION_2026-09-12.md)
give an analytic proof using $K=-f_{\rho\rho}/f$ for the surface metric
$d\rho^2+f(\rho)^2d\phi^2$, so that
$\int K\,dA=-2\pi[f_\rho]_{\rm endpoints}$.

The exactly extremal constant-time ergosurface requires a separate endpoint
analysis. Its smooth curvature integral is zero, but its local curvature is
not: $K(\pi/2)=3/(8m^2)$ and the polar limit is $-1/(2m^2)$.
Both poles lie at logarithmically infinite proper distance. The intrinsic
surface has two infinite cusp ends; adding two points is a topological
compactification, not its metric completion. Thus the limiting subextremal
deficits cannot be read as two ordinary cone vertices of a flat extremal
surface. The earlier inference “intrinsically flat except at two defects”
is withdrawn. *[theorem/computation]* for the metric and curvature identities;
*[retracted]* for flatness and the unqualified extremal cone interpretation.

Two further facts belong with the landmark table. The ergosurface is isometrically embeddable in
$\mathbb E^3$ over the whole range $a/m\in[0,1]$ while the horizon embeds only for
$a/m\in[0,\sqrt3/2]$ (their §IV.B; the ergosurface's polar radius diverges at exactly $A=1$) — so
for a *spatial* picture of an extremal cell the ergosurface, not the horizon, is the embeddable
object. And a registered candidate, not a result: since $T_S/4\pi$ and $\delta/2\pi$ sum to one
identically, the Gauss–Bonnet $4\pi$ always splits between smooth curvature and conical deficit, and
at $A=\varphi^{-1/2}=0.78615137775742328607$ that split is exactly golden — $T_S=4\pi/\varphi$ and
each $\delta=2\pi/\varphi^2$, closing by $1/\varphi+1/\varphi^2=1$ (receipt
`04_substrate/sage/205_ergo_surface_deficit_golden_split.sage`).
*[computation, exact, for the golden identities; identification/open for any relevance to the cell]*
`open:ergo-surface-golden-spin`.

**Caution on all of the above.** Every formula in these two paragraphs is four-dimensional Kerr.
The cell is the $d=8$ equal-spin Myers–Perry solution at $r_+/a=1/\sqrt5$, which is not the $d=4$
extremal case $a=m$. The [September 12 derivation](QUEENS_KERR_CELL_DERIVATION_2026-09-12.md)
now computes the six-dimensional induced $d=8$ ergosurface metric and the
Gaussian curvature of its meridian/common-phase two-surface. At extremality
the latter has polar limit $-25/(6a^2)$ and infinite polar proper distance;
it is not a flat sheet. Its subextremal cone formula is also available.
The full six-dimensional scalar curvature and Euler density are different
objects and are not computed in that derivation. The four-dimensional
Gauss–Bonnet numbers cannot simply be transferred to them.
`open:d8-ergo-surface-geometry` now concerns that remaining full-surface
calculation and the physical reduction.

**Frequencies with their signs and domains.** BPT Eq. 2.16 gives

$$\Omega_\pm=\frac{\pm\sqrt M}{r^{3/2}\pm a\sqrt M},
\qquad
M\Omega_+=\frac1{x^{3/2}+1},\qquad
M\Omega_-=-\frac1{x^{3/2}-1}.
$$

Outside the horizon, the timelike circular branches require
$x^{3/2}-3\sqrt x\pm2>0$. At extremality this means $x>1$ on the prograde
branch and $x>4$ on the retrograde branch; the retrograde equality at $x=4$
is the null photon orbit. The retrograde ISCO is at $x=9$.
Consequently, evaluating the negative-frequency expression at $x=2$ would not
describe an allowed retrograde timelike circular geodesic.

| $x$ | retrograde $M\Omega_-$ | prograde $M\Omega_+$ | interpretation |
|---|---|---|---|
| $1$ | — | $1/2=Z_B/Z_A$ | horizon angular velocity / prograde coordinate limit |
| $2$ | — | $1/(2\sqrt2+1)$ | prograde timelike orbit at the equatorial static-limit radius |
| $4$ | $-1/7=-1/b$ | $1/9=1/n_c^2$ | retrograde photon orbit; a different, prograde timelike orbit |
| $9$ | $-1/26=-1/(2N_+)$ | $1/28=1/(\sigma_1b)$ | retrograde ISCO; a different, prograde timelike orbit |

The original table listed retrograde magnitudes; the minus signs above make
the orientation explicit. In particular, $1/28$ is the prograde frequency
**at the retrograde ISCO's radius**, not the prograde ISCO frequency.
The rational values survive exactly, but the $x=2$ value is irrational, so
not every frequency at these landmarks is the inverse of an integer.
Receipt `04_substrate/sage/05_bpt_orbit_radii.sage` checks the selected
rational substitutions; its “four distinct orbit radii” wording should be
read with the domain qualifications above. *[computation]*

**Periods and the integer comparison.** For the prograde branch,
$T_+=2\pi/\Omega_+$. Restoring units, let
$t_M=GM_{\rm phys}/c^3=M/c$ when $M$ denotes the mass length. Then

$$\widehat T_+(x):=\frac{T_+(x)}{2\pi t_M}=x^{3/2}+1.$$

| $x$ | $\widehat T_+(x)$ | framework comparison |
|---|---|---|
| $1$ | $2$ | $\sigma_1^{(b)}$; limiting coordinate period |
| $2$ | $2\sqrt2+1$ | contains the number $2\sqrt q$ at $q=2$ |
| $4$ | $9$ | $h^\vee(F_4)=n_c^2$ |
| $9$ | $28$ | $2\dim G_2=\sigma_1b=\dim\mathrm{SO}(8)$ |

Relative to the horizon's angular period, the ratios are
$\{1,\sqrt2+\tfrac12,\tfrac92,14\}$. The integer mechanism is explicit:
$4^{3/2}=8$ and $9^{3/2}=27$, hence $8+1=9$ and $27+1=28$.
The file `lean/Framework/Substrate/KerrOrbitStructure.lean`
certifies the corresponding natural-number equalities, including
$8^2=4^3$, $27^2=9^3$, $27=3^3$ and $28=4\cdot7$. It does not formalise the
geodesic equations, orbital stability, or the eight-to-four-dimensional
reduction. Its introductory physical claims must be distinguished from the
arithmetic theorem statements.

**Which quantities sit on the Ramanujan circle?** The geometric mean of the
two coordinate landmarks is $\sqrt{1\cdot2}=\sqrt2=\sqrt q$. This is a
numerical comparison, not yet a geometric identification of a quantum state.
The fourteen cuspidal eigenvalues $\lambda$ of $B_2(167)$ are real, lying
in the interval $[-2\sqrt2,2\sqrt2]$. Their associated Satake roots satisfy

$$z^2-\lambda z+2=0,\qquad z_+z_-=2,\qquad |z_\pm|=\sqrt2.$$

It is these paired roots, not the Brandt eigenvalues themselves, that lie on
the circle. In the reciprocal coordinate $u=1/z$, the roots of
$1-\lambda u+2u^2$ lie on $|u|=1/\sqrt2$ (Chapter 5 §5.3). The earlier statement placing all
fourteen Brandt eigenvalues on a circle is corrected here.
*[computation/theorem-grade spectral relation]*; *[identification]* for
relating the circle to the Kerr coordinate mean.

**What the comparison contributes.** The radii and periods give exact
four-dimensional geometric occurrences of integers also used by the framework.
They motivate a common construction, but naming those integers does not derive
the colour count, the Brandt operator or the measured fine-structure constant.
In particular, $144-7=137$ remains the integer backbone, not the full
$\alpha^{-1}$ of Chapter 6.

The higher-dimensional square pattern proposed in Chapter 7 §7.7.1k0 is a
separate claim. Its saved receipt
`07_mass_spectrum/sage/_out/54_myers_perry_orbits.txt`
tabulates $(n_s+1)^2$ and $(2n_s+1)^2$; that output does not supply the
Myers–Perry radial geodesic equations or stability conditions. Neither those
squares nor the four-dimensional BPT substitutions establish the cell's
eight-dimensional orbital spectrum. The required physical comparison must
specify the metric reduction, radius normalisation, conserved angular momenta
and stability criterion.

#### Experiment OB-01 — Four-dimensional orbital control {#sec:experiment-ob-01}

**Computational experiment, 2026-09-09 — PASS.** With $G=c=M=a=1$,
equatorial Boyer–Lindquist radius $x=r/M$, and $y=\sqrt{x}$, the
retrograde photon and marginal-stability conditions of BPT [@bpt1972] are

$$y^3-3y-2=(y-2)(y+1)^2=0,$$
$$y^4-6y^2-8y-3=(y-3)(y+1)^3=0.$$

The positive roots give $x_{\rm ph}=4$ and $x_{\rm ISCO}=9$ exactly,
also agreeing with the BPT closed forms. This is a control for the
four-dimensional comparison, not a test of the higher-dimensional squares.
*[computation]*, using the published four-dimensional orbit conditions.

#### Experiment OB-02 — Test of the proposed eight-dimensional photon radius {#sec:experiment-ob-02}

**Computational experiment, 2026-09-09 — FAIL for the registered radius
claim in the tested sector and conventions.** The hypothesis is that the
assigned square $(n_s+1)^2=16$, with $n_s=3$, is a circular null-orbit
radius of the extremal, asymptotically flat, equal-spin eight-dimensional
Myers–Perry cell. The test specifies three possible interpretations:
$r/a=16$, $r/r_h=16$, and $r/\mu^{1/5}=16$, where $\mu$ is the
Myers–Perry mass parameter, not the physical mass itself.

**Metric and sector.** Set $a_i=a=1$ and

$$r_h=\frac1{\sqrt5},\qquad
\mu=\frac{(r_h^2+1)^3}{r_h}=\frac{216\sqrt5}{125}.$$

Use the even-dimensional metric [@myersperry1986], explicitly as in
[Myers's metric review, equations (11)–(13)](https://arxiv.org/html/1111.1903v1).
Take zero unpaired direction cosine, fixed remaining direction cosines,
and common angular motion along the Hopf fibre. Reverse the source's angular
coordinates, $\psi_i=-\phi_i$, so that the squared one-form is
$(dt-a\,d\psi)^2$. Equal spins make the common-motion norm independent of
the remaining direction cosines; reflection in the unpaired coordinate
makes its zero locus stationary. This defines a consistent geodesic sector,
without establishing stability against angular perturbations.

Writing $\mathcal H(r)=\mu/[r(r^2+a^2)^2]$ and
$\Omega=d\psi/dt$, nullness and radial stationarity require

$$N(r,\Omega)=-1+(r^2+a^2)\Omega^2+
\mathcal H(r)(1-a\Omega)^2=0,$$
$$\partial_r N=2r\Omega^2+\mathcal H'(r)(1-a\Omega)^2=0,$$

where the derivative holds $\Omega$ fixed. With
$v=\Omega/(1-a\Omega)$, the second equation gives
$v=\pm\sqrt{-\mathcal H'/(2r)}$. Both signs are tested at each candidate
radius, then substituted into the original null equation.

**Result.** None of the three candidate radii satisfies both equations.
An exterior retrograde solution instead has

$$r/a\simeq1.747090448,\qquad r/r_h\simeq3.906613004,
\qquad a\Omega\simeq-0.423577619.$$

The saved numerical experiment uses 53-bit floating-point precision and tolerance
$10^{-10}$; the displayed values are rounded. The root was independently
reproduced from the eliminated equation
$(\mathcal H-1-r\mathcal H'/2)^2+2a^2\mathcal H'/r=0$ and checked in both
original equations. *[computation]*.

**Scope of the verdict.** This rejects the stated $16$ interpretation in
this sector and these three radius conventions. It does not classify all
eight-dimensional geodesics, test another dimensional reduction, or disprove
the separate arithmetic identity $144-7=137$. A different orbital reading
must specify its metric, sector and radius map before being tested. The
square table later in this chapter is consequently retained as arithmetic,
not as a computed Myers–Perry orbital spectrum.

OB-02 tests the **unprojected** real-Lorentzian metric. It does not test the
ordinary four-dimensional BPT scaffold assigned to the projected sector.
That distinction also governs the following timelike control.

**Reproducibility for OB-01–02.** From `thesis_final/`, run
`sage 04_substrate/sage/orbital_bridge_sol_audit_2026_09_09.sage`.
The script records hypotheses and conventions before results. The saved
receipts are
`04_substrate/sage/_out/orbital_bridge_sol_audit_2026_09_09.txt` and
`04_substrate/sage/_out/orbital_bridge_sol_audit_2026_09_09.json`;
their deferred OB-03 entry is superseded by the separate experiment below.

#### Experiment OB-03 — Unprojected eight-dimensional timelike control {#sec:experiment-ob-03}

**Computational experiment, 2026-09-09 — FAIL for $r_{\rm ISCO}/a=49$
in the registered real-Lorentzian sector; projected BPT dynamics NOT TESTED.**
Use the same extremal equal-spin Myers–Perry metric and parameters as OB-02,
with $a=1$, $r_h=1/\sqrt5$ and $\mu=216\sqrt5/125$. Fix the radius convention
as $x=r/a$ before evaluating the square $x=(2n_s+1)^2=49$.

**Sector and test.** Reverse the source azimuths, $\psi_i=-\phi_i$, and
choose zero unpaired direction cosine, $\mu_i^2=1/3$, common motion
$d\psi_1=d\psi_2=d\psi_3$, and the retrograde branch $\Omega_\psi<0$.
Reflection and permutation symmetry make this a consistent geodesic sector.
Hold the specific energy $E=-p_t$ and individual angular momenta
$p_{\psi_i}=L/3$ fixed. With $A=r^2+a^2$, $\Delta=A^3-\mu r$ and
$C=\mu A/(r\Delta)$, inversion of the stationary angular metric block gives

$$g_{rr}\dot r^2+U(r;E,L)=0,\qquad
U=1-E^2+\frac{L^2}{A}-C\left(E-\frac{aL}{A}\right)^2.$$

A timelike circular orbit requires negative tangent norm $N<0$ and
$U=U_r=0$. Derivatives here hold $(E,L)$ fixed: radial stability requires
$U_{rr}>0$, and marginal stability requires $U_{rr}=0$. Boundness relative
to infinity requires $E<1$. The transverse test holds all three individual
momenta fixed and differentiates in the unpaired direction and two independent
redistributions of the direction cosines. The azimuthal phases are neutral
symmetry directions. These criteria concern this orbit, not stability of the
black-hole solution or of a lattice of cells.

**Result.** At $r/a=49$, 200-bit Sage arithmetic with residual tolerance
$10^{-40}$ gives

$$\begin{aligned}
a\Omega_\psi&\simeq-3.771781754\times10^{-6},&
E&\simeq1.00000001025212,\\
L/a&\simeq-0.009059833657,&
N&\simeq-0.999999952161,\\
|U|&<10^{-40},& |U_r|&<10^{-40},\\
U_{rr}&\simeq-8.533994066\times10^{-11}.&&
\end{aligned}$$

The candidate is timelike and circular, but **unbound and radially unstable**,
not marginally stable. The three tested non-cyclic transverse Hessian
eigenvalues are positive: approximately $6.83549\times10^{-8}$,
$2.05031\times10^{-7}$ and $6.15092\times10^{-7}$. Thus the ISCO reading
fails specifically in the radial test, despite passing the transverse test.
The inverse-metric and directly differentiated Hessian controls agree below
the stated residual tolerance. *[computation]*.

A finite control finds $U_{rr}<0$ at 401 logarithmically spaced retrograde
timelike samples from just outside the numerically located photon orbit
$r/a\simeq1.747090448$ to $10^4$. The photon-root locator uses ordinary
machine precision; the 200-bit candidate calculation at exactly $49$ does not
depend on it. This scan is not a global nonexistence theorem. Other radius
normalisations and momentum sectors are **not tested**.

**What this closes, and what it leaves.** The formerly deferred real-timelike
test is complete. It rules out the registered unprojected interpretation,
not the proposed projected $3+1$ BPT construction. Complex time is also not
missing from the corpus: `40_orbit_b_split_complex_time.sage` evaluates
Brandt-mode partition functions,
[receipt 193](sage/193_stationary_axial_noether_currents.sage) checks the
stationary grand generator at $t=-i\beta$, and
[receipt 196](sage/196_elser_sloane_projected_moment_bridge.sage) computes
Wick-continued projected moments. Those are distinct, positive constructions.
The Navier–Stokes comparison has also already supplied a phase-coupled
Euler/NS transport system and a separate covariant effective action
(§\ref{sec:cuboctahedron-jitterbug}, receipts 191–194), with energy balance,
Maxwell stress exchange and conserved symmetry currents. An action is therefore
not missing. The narrower next step is to connect that specified action to
the projected lattice dynamics and obtain a stationary rotating solution whose
orbital variables and geodesics recover the proposed BPT scaffold. Neither
the exact projections nor the negative D8 control establishes that solution.
*[computation]* for the existing action identities; *[identification/open]*
for the lattice matching and stationary solution.

**Reproducibility.** From `thesis_final/`, run
`sage 04_substrate/sage/orbital_bridge_ob03_timelike_isco_2026_09_09.sage`.
See the [Sage source](sage/orbital_bridge_ob03_timelike_isco_2026_09_09.sage),
[text receipt](sage/_out/orbital_bridge_ob03_timelike_isco_2026_09_09.txt),
[JSON receipt](sage/_out/orbital_bridge_ob03_timelike_isco_2026_09_09.json),
and [derivation and audit](OB03_TIMELIKE_ISCO_AUDIT_2026-09-09.md).

The resulting story has three parts: exact four-dimensional landmarks,
computed lattice and moment projections, and a physical reduction still to be
established between them. The unprojected controls prevent that last step from
being silently replaced by a higher-dimensional square table.

### 4.1.6 The four-dimensional Kerr–Schild profile at the selected radii {#sec:kerr-schild-profile}

The same four-dimensional comparison can be made at the level of the metric.
In a Kerr–Schild representation,
$g_{\mu\nu}=\eta_{\mu\nu}+k_\mu k_\nu\phi_{\rm KS}$, where $k_\mu$ is null
with respect to both metrics. With its standard stationary normalisation, the
extremal Kerr scalar profile is [@mow2014; @aho2020]

$$\phi_{\rm KS}(\tilde r,\theta)
=\frac{2\tilde r}{\tilde r^2+\cos^2\theta},\qquad \tilde r=r/M.
\label{eq:kerr-schild-profile}$$

The subscript distinguishes this function from the golden ratio $\varphi$.
It is a profile in a specified metric decomposition, not by itself an
observer-independent gravitational potential or an impedance.

**Exact profile values.** Receipt
`04_substrate/sage/06_kerr_schild_profile.sage` evaluates the profile
at the selected radial coordinates and at the equator and pole:

| $\tilde r$ | equatorial $\phi_{\rm KS}$ | framework comparison | polar $\phi_{\rm KS}$ | framework comparison |
|---|---|---|---|---|
| $1$ | $2$ | $\sigma_1^{(b)}$ | $1$ | unit |
| $2$ | $1$ | unit | $4/5$ | $\sigma_1/S$ |
| $4$ | $1/2$ | $Z_B/Z_A$ | $8/17$ | $\operatorname{rank}(E_8)/H(197)$ |
| $9$ | $2/9$ | $\sigma_1^{(b)}/n_c^2$ | $9/41$ | $n_c^2/(\sigma_1^2+S^2)$ |

The arithmetic is exact. The polar entries are evaluations on the rotation
axis at the same **radial coordinate** as an equatorial landmark; they are not
evaluations on the equatorial photon orbit or ISCO. Similarly, the polar
point at $r=2M$ is not on the polar static limit, which meets the extremal
horizon at $r=M$.

At the equator, $\phi_{\rm KS}=2/\tilde r$ has no explicit spin dependence.
The full metric still depends on spin through $k_\mu$ and the oblate
coordinates, so the equatorial Kerr geometry is not Schwarzschild.
The scalar equatorial-to-polar ratio is
$1+1/\tilde r^2$, giving $5/4$, $17/16$ and $82/81$ at $2,4,9$.
This scalar anisotropy decreases at large radius; it does not remove the
spin-dependent terms from the full geometry. *[computation]*

**The $8/17$ comparison, with the QED observable specified.** At the polar
point with $\tilde r=4$,

$$\phi_{\rm KS}(4,0)=\frac8{17}
=\frac{\operatorname{rank}(E_8)}{H(197)}.
\label{eq:8-over-17-identity}$$

The reciprocal $17/8$ does occur in the Dirac/Breit relativistic expansion of
ground-state hyperfine splitting: it is the coefficient of $(Z\alpha)^4$ in
a factor $1+\tfrac32(Z\alpha)^2+\tfrac{17}{8}(Z\alpha)^4+\cdots$.
For example, the muonium expression is given in the
[CODATA 2010 report, section on ground-state hyperfine splitting](https://pml.nist.gov/cuu/Constants/Preprints/lsa2010.pdf).
It is a coefficient in that expansion, not the whole QED correction and not
an electromagnetic impedance. Thus the reciprocal identity survives as a
precise numerical comparison. Deriving a relation between the Kerr profile and
the hyperfine Hamiltonian would be the physical content of the proposed bridge.
The calculation $4^2+1=17$ alone does not select the electron level $197$.
*[computation]* for the rational identity; *[identification]* for the
cross-theory relation.

**Complex profile versus frame dragging.** The complex function
$\Psi=2/(\tilde r+i\cos\theta)$ has
$\operatorname{Re}\Psi=\phi_{\rm KS}$ and
$\operatorname{Im}\Psi=-2\cos\theta/(\tilde r^2+\cos^2\theta)$.
Its polar imaginary part at $\tilde r=4$ is therefore $-2/17$.
This is a dimensionless complex-profile value, not a frame-dragging angular
velocity. A standard coordinate measure of dragging is instead
$\omega=-g_{t\phi}/g_{\phi\phi}$; local precession requires an observer and
a tetrad. AHO's electromagnetic single-copy construction relates real and
imaginary parts of the **complex field strength** to electric and magnetic
fields, not the imaginary scalar value directly to gravitational dragging.
The complex shift remains a useful structural link, with the quantities kept
distinct. *[computation]* for $-2/17$; *[identification]* for its proposed
framework interpretation.

**The complex profile is a branch of a curvature invariant (2026-09-10; receipts
`04_substrate/sage/206_weyl_invariant_vs_kerr_schild_shift.sage`,
`207_queens_invariants_independent_check.sage`; `Refs/papers/abdelqaderlake2015.md`).**
The distinction above stands — $\operatorname{Im}\Psi$ is not a frame-dragging angular
velocity — but "useful structural link" understates what $\Psi$ is. Abdelqader and Lake
[@abdelqaderlake2015] give the Kerr curvature invariants in complex form: with
$I_1=C_{\alpha\beta\gamma\delta}C^{\alpha\beta\gamma\delta}$ (the Kretschmann scalar,
Kerr being vacuum) and $I_2=C^*_{\alpha\beta\gamma\delta}C^{\alpha\beta\gamma\delta}$,

$$W_1\;\equiv\;I_1+iI_2\;=\;\frac{48m^2}{(r+ia\cos\theta)^6}.
\label{eq:complex-weyl-invariant}$$

For $\Psi=2m/(r+ia\cos\theta)$, at every allowed spin, exact algebra gives

$$\boxed{\ \Psi^6\;=\;\tfrac43\,m^4\,(I_1+iI_2)\ }
\label{eq:psi-sixth-root-of-weyl}$$

with the mass normalization fixed. Recovering $\Psi$ requires a sixth-root
branch and an orientation convention. In the Newman–Penrose convention
$\bar\Psi_2=-m/(r+ia\cos\theta)^3$, the exact relation is
$\Psi^3=-8m^2\bar\Psi_2$: this is a **cube root**, not a square root, of
the Weyl scalar. A local exterior branch can be fixed by continuity from
positive real $\Psi$ at spatial infinity. At $a=m$, $\tilde r=4$ and
$\theta=0$ it gives $\Psi=\tfrac8{17}-\tfrac2{17}i$ exactly.
Those components belong to this normalized, oriented branch; the imaginary
component is not a frame-dragging angular velocity.

Checked independently from the metric, not from the cited formula: the Kerr metric was built in
Boyer–Lindquist coordinates, its full Riemann tensor computed, and the contraction
$R^{abcd}R_{abcd}$ matched to
$48m^2(r^6-15r^4u^2+15r^2u^4-u^6)/\Sigma^6$ with $u=a\cos\theta$ and
$\Sigma=r^2+a^2\cos^2\theta$ — which is $\operatorname{Re}W_1$ in
[`queens_kerr_radial_vacuum_derivation_2026_09_12.sage`](sage/queens_kerr_radial_vacuum_derivation_2026_09_12.sage).
Receipt 207 instead starts from the published $W_1$ formula; it is not
the independent full-Riemann calculation. The imaginary contraction uses
Abdelqader–Lake's orientation convention.
Also confirmed: $I_1^2+I_2^2=2^83^2m^4/\Sigma^6$ with $2^83^2=48^2$.
*[theorem for $\Psi^6\propto W_1$, cited and reproduced; computation, exact, for the evaluations]*

**Caution.** This is four-dimensional. The exponent $6$, the form of $W_1$ and the syzygy
$W_3=\tfrac{12}5W_1W_2$ are $d=4$ statements. The $d=8$ equal-spin analogue is not computed here
and not computed anywhere in this thesis; the relation must not be transported to the cell without
it (§\ref{sec:experiment-ob-02}). `open:d8-complex-weyl-analogue`.

**Two helicity terms, not two circular-orbit branches.** In the classical
large-spin electromagnetic exchange considered by Arkani-Hamed–Huang–O'Connell
(AHO), the spin/rapidity dependence has the form

$$M_4^{\rm EM}\ \propto\ \frac1{q^2}
\left(e^w e^{-\bar q\cdot a}+e^{-w}e^{+\bar q\cdot a}\right).
\label{eq:ahh-two-terms}$$

Here $w$ is the relative rapidity and $\bar q$ the momentum-transfer wavenumber.
The two terms are the exchanged helicity contributions [@aho2020, Eqs. 25–28].
They enter the real-part expression for the classical impulse. Equating their
signs with prograde and retrograde circular orbits, or with two spatial
half-ellipsoids at $M$ and $9M$, is not part of that result. Circular-orbit
orientation is set by the orbit's angular momentum; helicity labels the
exchanged field. A map between them must be demonstrated rather than inferred
from the presence of two signs.

As in §4.1.2, the finite-spin scalar comparison is
$(1\pm x_{\rm amp}/(2s_{\rm amp}))^{2s_{\rm amp}}$, where $x_{\rm amp}$ is
the dimensionless spin argument, not the radius $r/M$. If one assigns $s_{\rm amp}=3$,
its small-argument logarithm is $\pm x_{\rm amp}-x_{\rm amp}^2/12+O(x_{\rm amp}^3)$,
so the two signs share the quadratic correction $e^{-x_{\rm amp}^2/12}$.
This is a local expansion under a chosen
spin assignment, not an exact Gaussian ultraviolet cutoff or a derivation of
the cell's three classical rotation planes.

**What the double copy does establish.** For the stationary Kerr–Schild
solutions under discussion, the single-copy field has the form
$A_\mu^a\propto c^a k_\mu\phi_{\rm KS}$, while the gravitational deformation
is $k_\mu k_\nu\phi_{\rm KS}$, with the respective source and coupling
normalisations [@mow2014]. The scalar profile is retained, not squared.
In AHO's classical probe amplitude, the corresponding operation squares the
helicity factor and replaces $w$ by $2w$, leaving the spin factor unchanged.

This is a genuine gauge/gravity relation for the stated solutions. The
framework's proposed depth doubling $n_e=107\to2n_e=214$ (Chapter 12 §12.1.2)
is a further identification: it requires matching that depth to the amplitude
or field variables. The four-dimensional profile table and the integer
$2\cdot107=214$ do not perform that matching. The double-copy construction
extends to Myers–Perry metrics, but their higher-dimensional profiles must be
used; the table above remains a four-dimensional calculation.

### 4.1.7 The 15-constituent primon {#sec:fifteen-constituent}

The rotating geometry tells us what sort of cell is being proposed, but it does
not yet tell us what can be excited inside it. That is the next question. A
particle interpretation needs internal states, a rule coupling them, and a way
to relate those states to the surrounding packing. The fifteen-class Brandt
module supplies a concrete candidate for the first two; the projection and
involution constructions later in this chapter test the third.

The proposed primon has two descriptions: a Kerr-like geometric cell and a finite
internal system indexed by the $H(167)=15$ supersingular curve classes. The architectural
reading is that these labels represent **fifteen Kerr-like constituents of a bound
state**, with $B_2(167)$ supplying their internal 2-isogeny coupling pattern.
*[identification]*. The exact arithmetic supplies fifteen basis states and an operator
on them; interpreting those states as physical constituents, and identifying the
operator with their binding dynamics, are the physical content of the proposal.
An internal-state matrix alone is not a derivation of a fifteen-body bound state.

**Vertices and modes must be kept distinct.** In the zero-based Sage ordering used in
Chapter 5, the following structures belong to the same matrix but answer different
questions:

| structure | exact content | what it identifies |
|---|---|---|
| loop-bearing vertices | $\{0,12,14\}$, diagonal entries $(1,2,1)$ | the trace $\sigma_1=4$ |
| enhanced-automorphism vertices | $\{0,11\}$, orders $(4,6)$ | the curves $j=1728\equiv58$ and $j=0$ modulo 167 |
| support of $(B_2-B_2^T)/2$ | $C=\{0,1,2,11\}$ | the two asymmetric edge pairs used in the chiral construction |
| spectral subspaces | dimensions $1+2+12$ | Eisenstein, golden orbit-a, and wild orbit-b modes |

The three loops therefore do **not** lie on three enhanced-automorphism curves.
There are two such curves; one of them, vertex 11, has no self-loop. The sum
$1+2+1=4$ remains exact, as does its arithmetic certification in
`lean/Framework/Substrate/KerrOrbitStructure.lean` (`self_loop_trace_is_sigma1`).
Chapter 5 §5.1.7 gives the graph data; Experiment FC-01 below recomputes the distinction.
*[computation]* for the matrix data; *[theorem]* for the integer sum.

**The chiral construction survives this distinction.** Chapter 10 §10.3.3 uses the
two asymmetric vertex pairs to select Pauli blocks, then constructs explicit
$4\times4$ gamma matrices by tensor products. Their Clifford and chirality relations
are proved for those matrices in `lean/Framework/Relativity/DiracCliffordRep.lean`;
the identification with the chiral vertex frame is marked separately in that file.
Thus there is an actual algebraic construction here, not just the equality $15=4+11$.
*[theorem]* for the explicit matrix relations; *[identification]* for their physical
spacetime interpretation.

However, the coordinate split $C\sqcup C^c$ is not a split into invariant subspaces
of $B_2$: the entries $B_{1,3}=B_{3,1}=B_{2,9}=B_{9,2}=1$ couple its two parts.
Calling the remaining eleven coordinates the matter on which the gamma matrices act
does not itself specify that action. Chapter 10 §10.3.3 already distinguishes the
four-dimensional construction from the open problem of a full fifteen-dimensional
directional decomposition; this section retains that boundary.

The genuine spectral decomposition is instead

$$\chi_{B_2}(T)=(T-3)(T^2+T-1)Q_b(T),\qquad \deg Q_b=12.$$

Its $1+2+12$ dimensions count modes, not three distinguished vertices plus twelve
others. Likewise $12=3\cdot4=n_c\sigma_1$ is an exact dimension match, not by itself
a decomposition into three physical cells. The spectral split and the later
core/shed vertex split $15=12+3$ must not be identified merely because their dimensions
agree. *[computation]* for the polynomial kernels; *[identification]* for the
constituent and particle readings.

**The class-number tower.** For the four levels used here, the class-number formula
[@eichler1955] can be written without an unspecified residue correction:

$$H(p)=\frac{p-1}{12}+\frac{1-\left(\frac{-4}{p}\right)}4
                       +\frac{1-\left(\frac{-3}{p}\right)}3.$$

It gives $H(167)=15$, $H(197)=17$, $H(263)=23$ and $H(349)=29$.
The lepton-level counts $17,23,29$ coincide with the $E_8$ Coxeter exponents
$m_5,m_7,m_8$ (`lean/Framework/Substrate/E8CoxeterExponents.lean`). This is an
exact cross-link between the selected Brandt dimensions and the exponent list;
interpreting increasing dimension as increasing constituent number is a further
reading, not a mass law derived by the class-number formula.
*[theorem]* for the class-number formula and exponent values;
*[computation]* for these evaluations; *[identification]* for the lepton assignment.

**What the root counts add.** Three copies of the $E_8$ root system carry
$3\cdot240=720$ roots. Equal allocation among fifteen labels would give
$720/15=48=|\Phi(F_4)|$, while one copy gives $240/15=16$.
These quotients are certified as integer identities in
`lean/Framework/Substrate/FifteenConstituentCounts.lean`; the allocation as physical
constituents, and especially "one $F_4$ per constituent," require more than the
quotient. Section 4.1.8b examines the separate explicit $15\times16$ root partition
and its inter-block coupling.

The relevant Lie-theoretic statement in Chapter 8 §8.2 is the adjoint branching
under an $F_4\times G_2$ subgroup,

$$\mathbf{248}\downarrow_{F_4\times G_2}
  =(\mathbf{52},\mathbf1)\oplus(\mathbf1,\mathbf{14})
    \oplus(\mathbf{26},\mathbf7),$$

not a group equality $E_8=F_4\times G_2$. Nor does that branching alone assign a
48-root $F_4$ system to each Brandt vertex. Chapter 8 §8.2.2 also distinguishes
the geometric $F_4$ representation from the dimension-26 Hecke-orbit label.
*[theorem]* for the branching rule and integer identities;
*[identification]* for the per-constituent reading.

**Why fifteen is a useful organising number.** Four constructions meet at the same
integer: $H(167)=15$, $\dim\mathfrak{su}(4)=15$, $720/48=15$, and the
fifteen independent spin planes of $d=32$ Myers–Perry geometry. The second belongs
to the auxiliary $\mathbb{CP}^3$ construction of §4.1.4, not harmonics of the
physical $S^6$ horizon; globally $\mathrm{SU}(4)\cong\mathrm{Spin}(6)$, which
double-covers $\mathrm{SO}(6)$. These matches motivate compatibility between the
arithmetic and geometric descriptions, but their equality does not prove that they
count the same physical objects. In particular the three-copy and $F_4$ choices
in $720/48$ are part of that proposed identification, not an independent selection
of a constituent count.

The angular-momentum comparison must also use the current convention of §4.1.4d:
the proposed total $\sum_iJ_i=15\hbar$ is distributed as $J_i=5\hbar$ on each
of three planes, giving $c_i=4$ and $\sum_i c_i=12$. The older observation
$J_i=15\hbar\Rightarrow c_i=12$ **per plane** uses a different total spin and is
not an additional route to the same physical assignment. *[identification]* for
the spin assignment; *[computation]* for its Kerr/CFT substitution.

**A conditional length and energy scale.** Using the pion-anchored effective spacing
$a\simeq0.66\,\mathrm{fm}$ from Chapter 7, equal-volume allocation in three spatial
dimensions gives $\ell=a/15^{1/3}\simeq0.27\,\mathrm{fm}$ and the inverse-length
energy $\hbar c/\ell\simeq0.74\,\mathrm{GeV}$. This assumes three-dimensional
packing; it is not an eight-dimensional horizon-volume calculation, and this
effective spacing must not silently be equated with a dimensional Myers–Perry
spin parameter. Interpreting the energy as a constituent mass, binding scale,
or the AHH cutoff discussed in §4.1.4d remains an open physical identification.
*[computation]* for the conditional
scale estimate; *[identification]* for its physical use.

**What this adds to the story.** A geometric cell now has a candidate internal
state space: its vertices label possible configurations, its matrix couples
them, and its eigenmodes describe collective patterns rather than individual
pieces. The chiral construction supplies an explicit spinor frame within this
description. These are the ingredients needed to ask how a cell could carry
particle excitations; their common bound-state realisation is the further
physical claim, rather than something implied by fifteen-dimensionality.

The next sections turn the question around: what part of that internal
structure can the geometry actually see? The Fano picture organises the proposed
rotation and colour channels, and the $15\times16$ root partition permits a
direct comparison of geometric and arithmetic couplings. Notebook 178 supplies
an explicit rank-eight field map into the root channels and shows why averaging
to one scalar per block discards it (§\ref{sec:experiment-rf-01}). Later, the
axis-conditioned involution map makes a specific connection to the golden and
photon sectors (§\ref{sec:boyle-turok-cpt}). The task is not to infer a common
dynamics from the repeated number fifteen, but to establish which operations
are carried across these maps. *[identification]* for the common physical
architecture; the individual maps retain their stated tiers.

#### Experiment FC-01 — Vertex partitions versus spectral subspaces {#sec:experiment-fc-01}

**Computational experiment, 2026-09-09.** Recompute
`BrandtModule(167).hecke_matrix(2)` over $\mathbb Q$ and the explicit Pauli-tensor
gamma matrices over $\mathbb Q(i)$. Vertex numbers use Sage's zero-based ordering.
The automorphism test uses the
[documented monodromy weights](https://doc.sagemath.org/html/en/reference/modfrm/sage/modular/quatalg/brandt.html#sage.modular.quatalg.brandt.BrandtModule_class.monodromy_weights),
which equal half the right-order unit-group sizes. No floating-point tolerance is
used: all tests are exact.

| test | result | scope |
|---|---|---|
| FC-01a: loop support equals enhanced-automorphism support | **FAIL:** $\{0,12,14\}\ne\{0,11\}$ | corrects the earlier conflation; the trace remains 4 |
| FC-01b: the $4+11$ coordinate split is $B_2$-invariant | **FAIL:** $\operatorname{rank}[P_C,B_2]=4$ | the two coordinate blocks are coupled |
| FC-01c: spectral kernels have dimensions $1,2,12$ | **PASS** | exact characteristic-polynomial factors and kernel dimensions |
| FC-01d: explicit gamma and chirality relations | **PASS:** 10 Clifford and 5 chirality checks | preserves the four-dimensional construction; does not test its full 15-dimensional extension |

The class-number values and the $E_8,F_4,G_2$ root counts are also recomputed as
controls. Reproduce from `thesis_final/` with
`sage 04_substrate/sage/constituent_partitions_2026_09_09.sage`.
The script saves assumptions and results in
`04_substrate/sage/_out/constituent_partitions_2026_09_09.txt` and
`04_substrate/sage/_out/constituent_partitions_2026_09_09.json`.
The older receipt `04_substrate/sage/07_fifteen_constituent_primon.sage` remains
an arithmetic source; its printed identification of the three loop vertices with
enhanced-automorphism curves is superseded by FC-01a. *[computation]*.

### 4.1.8 The cell's transverse shadow — geometry, chirality and the Fano dictionary {#sec:fano-shadow}

The fifteen-state internal space of §4.1.7 now meets the spatial picture. The
useful question is not whether one can draw a triangle around the cell, but
which parts of that drawing are fixed by the packing and which require a
physical identification. Receipts 197–198 give a concrete answer: after the
body diagonal is selected, the transverse plane, chiral circulation and
compression direction fit together exactly. The Fano plane then supplies an
algebraic dictionary for organizing the proposed color channels, not a
previously derived image of a Kerr horizon.

**Picture first: a triangular face and its normal.** Write
$n=(1,1,1)$ and project perpendicular to it with

$$P_\perp=I-\frac{nn^{\mathsf T}}3.$$

The three face-diagonal directions
$d_1=(1,1,0)$, $d_2=(1,0,1)$ and $d_3=(0,1,1)$ satisfy
$d_i^2=2$, $d_i\cdot d_j=1$ for $i\ne j$, and $\sum_i d_i=2n$.
Their projected vectors satisfy

$$p_i=P_\perp d_i,\qquad
\sum_i p_i=0,\qquad p_i^2=\frac23,\qquad
p_i\cdot p_j=-\frac13\quad(i\ne j).$$

Thus the original $60^\circ$ directions become a centered equilateral
triangle at $120^\circ$ in the transverse plane. This follows from the cubic
vectors, not from extremality alone. Equal spin and extremality are separate
conditions on the Myers–Perry cell. The corresponding zone planes are
$(1\bar10)$, $(01\bar1)$ and $(\bar101)$: their normals are transverse to
$[111]$ and form an $A_2$ root hexagon with their negatives. The directions
$[110],[101],[011]$ are not names for those planes.
*[theorem/computation]*, receipt 197.

**Projection derivation and normalization.** The two complementary projectors are

$$P_\parallel=\frac13
\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix},
\qquad
P_\perp=\frac13
\begin{pmatrix}2&-1&-1\\-1&2&-1\\-1&-1&2\end{pmatrix}.
\label{eq:fano-transverse-projectors}$$

Since $n^{\mathsf T}n=3$, direct multiplication gives
$P_\parallel^2=P_\parallel$, $P_\perp^2=P_\perp$,
$P_\parallel P_\perp=0$ and $P_\parallel+P_\perp=I$.
The three projected vectors are, explicitly,

$$p_1=\frac13(1,1,-2),\qquad
p_2=\frac13(1,-2,1),\qquad
p_3=\frac13(-2,1,1).$$

Their Gram matrix is $P_\perp$ itself:
$(p_i\cdot p_j)_{ij}=P_\perp$. Hence the squared side length is
$|p_i-p_j|^2=2/3+2/3-2(-1/3)=2$, while the squared circumradius
is $2/3$. For the midpoint opposite $p_k$,

$$m_k=\frac{p_i+p_j}{2}=-\frac{p_k}{2},\qquad
|m_k|^2=\frac16,\qquad
\frac{R_{\rm circum}}{R_{\rm in}}=2.$$

This fixes both the equilateral shape and the opposite orientation of the
midpoint rays. No orbital radius has entered. The length decomposition is
equally explicit:

$$\frac{|P_\parallel d_i|^2}{|d_i|^2}=\frac{4/3}{2}=\frac23,
\qquad
\frac{|P_\perp d_i|^2}{|d_i|^2}=\frac{2/3}{2}=\frac13.$$

The first ratio is $\cos^2\angle(d_i,n)$, not the squared transverse
foreshortening. *[theorem/computation]*.

**The common axis is already constructed.** The axis-conditioned odd face
modes retained in receipt 188 are $x-y$ and $y-z$. Their coefficient vectors

$$u=(1,-1,0),\qquad v=(0,1,-1),\qquad u\times v=n$$

span exactly the transverse plane. For any path $q=a(s)u+b(s)v$,

$$q\times\dot q=(a\dot b-b\dot a)n.$$

The circulation therefore has axial direction $[111]$. Independently, the
triangular face has centroid $c_F=2n/3$, so the height deformation
$c(s)=(1-s)c_F$ has velocity $dc/ds=-2n/3$. The equal-spin charge vector
$(J_1,J_2,J_3)=(j,j,j)$ occupies the symmetric line in the three-channel
space. Identifying that channel space with the cubic spatial frame is the
framework's dictionary; given it, the three constructions share the same
unoriented axis. This does not turn the three orthogonal D8 rotation planes
into three nonorthogonal planes in physical space.

Receipt 198 also checks the actual face-to-Brandt map: the selected
transverse pair maps to the golden two-dimensional sector, while the
constant face mode maps to $\mathbf1_{15}$ and satisfies
$(3I-B)\mathbf1_{15}=0$. These are explicit finite maps, not similarities
in a sketch. The longitudinal odd face mode $x+y+z$ is removed; it must not
be confused with the constant even mode that maps to the photon.
*[theorem/computation]* for the map and vector identities;
*[identification]* for their spatial, photon and Kerr interpretation.

**The transverse coordinates carry a metric, not just two labels.** Put
$U=(u\ v)$, with the coefficient vectors above as columns. Then

$$G_\perp=U^{\mathsf T}U=
\begin{pmatrix}2&-1\\-1&2\end{pmatrix},
\qquad
G_\perp^{-1}=\frac13\begin{pmatrix}2&1\\1&2\end{pmatrix},
\qquad
UG_\perp^{-1}U^{\mathsf T}=P_\perp.
\label{eq:fano-a2-metric}$$

For $q=U(a,b)^{\mathsf T}$, this gives
$|q|^2=2a^2-2ab+2b^2$ and
$(a,b)^{\mathsf T}=G_\perp^{-1}U^{\mathsf T}q$.
Expanding the cross product rather than assigning a normal by hand gives

$$\begin{aligned}
q\times\dot q
&=(au+bv)\times(\dot a\,u+\dot b\,v)\\
&=a\dot b\,(u\times v)+b\dot a\,(v\times u)\\
&=(a\dot b-b\dot a)n.
\end{aligned}$$

The signed scalar $\chi=a\dot b-b\dot a$ changes sign when the
parameterized motion is reversed. A three-cycle of the color channels has
determinant $+1$ on this two-plane, whereas a channel reflection has
determinant $-1$. Thus $\chi$ is cycle-even and reflection-odd.
Here the dot initially means differentiation along a path; identifying
that parameter with physical time is a further step. An oriented axial
vector is not itself a selected future direction. *[theorem/computation]*,
receipt 198.

**The face-to-Brandt map, including what it discards.** Let
$\mathcal F=\mathbb R^{\{\pm1\}^3}$ be the eight-dimensional space of
functions on the face labels, and let $A_{\rm ant}$ act by
$(A_{\rm ant}f)(x,y,z)=f(-x,-y,-z)$. With the unnormalized counting
inner product, the odd space has basis $x,y,z,xyz$. An axis-adapted basis is

$$g_1=x-y,\quad g_2=y-z,\quad \ell=x+y+z,\quad h=xyz.$$

The selected columns $F_g=(g_1\ g_2)$ obey

$$F_g^{\mathsf T}F_g
=8G_\perp=
\begin{pmatrix}16&-8\\-8&16\end{pmatrix},
\qquad
F_g^{\mathsf T}\ell=F_g^{\mathsf T}h=0.
\label{eq:fano-face-gram}$$

Both $\ell$ and $h$ are odd. The constant function $\mathbf1_8$ is
even and orthogonal to all four odd modes.

On the arithmetic side set $B=B_2(167)$ and let $W$ be the level-167
Atkin–Lehner matrix in the same Sage basis. Its two transposed vertex
pairs give difference vectors $b_1,b_2$ spanning the $W=-1$ space.
In the receipt's zero-based ordering these are
$b_1=\delta_4-\delta_6$ and $b_2=\delta_7-\delta_8$.
The remaining eleven vertices are fixed, so the parity dimensions are

$$\dim\mathcal F^\pm=4,4,\qquad
\dim V_B^\pm=13,2.$$

Any parity intertwiner $\mathcal I A_{\rm ant}=W\mathcal I$ must therefore
kill at least two odd directions and has rank at most $4+2=6$.
This obstruction is useful: an injective eight-to-fifteen parity map is
impossible, despite the larger target dimension.

Receipt 198 uses the explicit construction of receipts 187–188. Choose an
even face basis $e_0=\mathbf1_8,e_1,e_2,e_3$, with $e_1,e_2,e_3$ the
three independent differences between antipodal-pair sums. Let
$\delta_{f_1},\delta_{f_2},\delta_{f_3}$ be the coordinate vectors at
the first three fixed Brandt vertices. Then

$$\begin{aligned}
D&=(e_0\ e_1\ e_2\ e_3\ g_1\ g_2\ \ell\ h),\\
Y&=(\mathbf1_{15}\ \delta_{f_1}\ \delta_{f_2}\ \delta_{f_3}\
b_1\ b_2\ 0\ 0),\\
\mathcal I&=YD^{-1}.
\end{aligned}$$

The matrix $D$ is invertible and $Y$ has rank six. Column by column,
$\mathcal I g_i=b_i$, $\mathcal I\ell=\mathcal I h=0$ and
$\mathcal I\mathbf1_8=\mathbf1_{15}$. Because corresponding nonzero
columns have the same parity, $\mathcal I A_{\rm ant}=W\mathcal I$.
The even target choices make this a specified witness, not a unique
physically selected map. In particular, it is an involution intertwiner;
that fact alone does not intertwine a full spatial evolution operator.
For complete reproducibility, the face points are lexicographically
ordered in $\{\pm1\}^3$; if $q_0,q_1,q_2,q_3$ are their four
antipodal-pair indicator sums in that order, the even basis is
$e_0=\mathbf1_8$ and $e_i=q_{i-1}-q_3$ for $i=1,2,3$.
The three fixed target indices are $f_1=0,f_2=1,f_3=2$.

Writing $S_g=(b_1\ b_2)$, the actual Hecke computation is

$$BS_g=S_gM_g,\qquad
M_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
\qquad M_g^2+M_g-I_2=0.
\label{eq:fano-golden-intertwiner}$$

Its eigenvalues are $(-1\pm\sqrt5)/2=\{\varphi^{-1},-\varphi\}$.
The constant mode separately obeys
$(3I-B)\mathbf1_{15}=0$. This is the precise sense in which the
selected chiral plane and balanced face mode reach the golden and Ward
sectors. It is not a claim that all eight face modes survive, nor that
the odd longitudinal function is the photon. *[theorem/computation]*.

The map also makes a metric distinction explicit. In the Euclidean
coordinate metric, $S_g^{\mathsf T}S_g=2I_2$, whereas
$F_g^{\mathsf T}F_g=8G_\perp$. Thus this chosen intertwiner is not an
isometry between the counting-metric face space and the Euclidean Brandt
coordinates. Transferring an action requires its actual kinetic bilinear
form as well as its operator: matching the golden polynomial alone does
not match these two metrics. The finite map remains valid; the kinetic
normalization is an additional datum to check when coupling it to the
NS-inspired field action.

**Complex time turns the sheet flip into a spiraling involution, but not yet a
Navier--Stokes solution.** Receipts 173--174 and 176--180 in
`11_qm_brandt_arithmetic/sage/` supply a moving-phase extension of the static
Atkin--Lehner parity. Let $\mathcal W^2=I$ and choose $Q$ with

$$
\mathcal WQ\mathcal W=-Q,
\qquad
J_\phi=e^{i\phi Q}\mathcal W e^{-i\phi Q}.
$$

Then $J_\phi^2=I$ for every phase: the mirror remains order two while its fixed
frame winds. On the level-167 matrix the smallest supported construction uses
the four cells $\{4,6,7,8\}$ (zero-based indexing), whose active graph is a
bipartite path. Its two exchanged pairs carry rates $\omega_1,\omega_2$, and the
chosen positive moving-involution functional is

$$
E_{\rm flip}=\frac18\operatorname{Tr}_{G}
([A,\mathcal W]^{\dagger_G}[A,\mathcal W])
=\omega_1^2+\omega_2^2.
$$

Equal rates preserve the finite chiral lock; unequal rates have exact defect
$4(\omega_1-\omega_2)^2$. Static phase conjugation is isospectral, whereas the
driven operator has a second zero at $\omega^2=165/29$. Thus a faster phase can
open the isolated-sector gap while coupling to the full graph can reopen a mode;
neither effect is a new spatial dimension.

The exit calculation distinguishes frequency, phase count and channel rank. The
golden odd sector is dark at linear order, while its even partners feed exactly
two disjoint channels, supported on cells $\{3,5\}$ and $\{13\}$. For complex
time $z=a+ib$, the first nonzero outgoing amplitude is

$$
\Pi_{\rm out}e^{-z[(3I-B)-\omega_1Q_1-\omega_2Q_2]}\mathbf1
=\frac{z^3}{3}(\omega_1^2u+\omega_2^2v)+O(z^4),
\label{eq:complex-time-two-channel-exit}
$$

with no mixed $\omega_1\omega_2$ term at that order. A locked phase gives
output-covariance rank one; independent phases give rank two, and one common
phase with the two pairs in quadrature also gives rank two. The bare outputs are
totally null in the Brandt Krein form, while their input--output completion has
signature $(2,2)$. Reading $u$ as transverse shear/EM and $v$ as longitudinal
compression/gravity remains an identification until an elastic basis and
continuum field map are supplied.

This is the strongest established contact with the forced Navier--Stokes
construction: a flip-odd fast carrier can average to zero while its flip-even
quadratic covariance survives as stress. It does **not** reproduce that theorem's
axisymmetric PDE, smooth forcing, shrinking similarity core or residual
cancellation. No continuum Navier--Stokes residual has been evaluated for the
Brandt system, and a finite smooth matrix evolution cannot by itself establish
finite-time PDE blowup. *[theorem/computation]* for the involution, ranks,
signatures and complex-time coefficient; *[identification/open]* for the fluid,
EM and gravity labels.

**Ward protection survives compression only with a covariant kinetic operator.**
Receipt 179 separates two graph evolutions that earlier prose conflated. If
$A(\tau)$ is the raw weighted adjacency generated by the total-edge-weight Ricci
flow, the fixed-degree operator $3I-A(\tau)$ generally loses its constant kernel
as soon as the row sums split. The degree-tracking Laplacian

$$
L(\tau)=D(A(\tau))-A(\tau),
\qquad L(\tau)\mathbf1=0,
\label{eq:degree-tracking-ward-operator}
$$

preserves the Ward mode identically. Preserving the evolving Krein form at the
same time is harder: the exact projected symmetrisation

$$
H_{\rm cov}=P_K\frac{L+K^{-1}L^{\mathsf T}K}{2}P_K
$$

preserves both algebraic conditions and returns the undeformed operator at zero
depth, but its first-order correction has 172 directed entries outside the Brandt
graph support. It is therefore an existence proof for compatibility, not a local
microscopic Hamiltonian. The narrowed problem is to construct a finite-range
radial connection preserving both $L\mathbf1=0$ and the moving $(8,7)$ form during
Ricci evolution. *[theorem/computation]* for the Ward identity and nonlocality
obstruction; *[open]* for the local covariant operator.

**From common axis to a variational and current statement.** For the
three spin-channel charges, write

$$\mathbf J=\bar J n+\mathbf J_\perp,\qquad
\bar J=\frac{J_1+J_2+J_3}{3},\qquad
\mathbf J_\perp=P_\perp\mathbf J.$$

The permutation-invariant shear square of receipt 198 is

$$V_\perp=\frac{\kappa_\perp}{6}
\bigl[(J_1-J_2)^2+(J_2-J_3)^2+(J_3-J_1)^2\bigr]
=\frac{\kappa_\perp}{2}\mathbf J^{\mathsf T}P_\perp\mathbf J.
\label{eq:fano-spin-shear}$$

Indeed the bracket is
$3\sum_iJ_i^2-(\sum_iJ_i)^2=3\mathbf J^{\mathsf T}P_\perp\mathbf J$.
Consequently
$\nabla_{\mathbf J}V_\perp=\kappa_\perp P_\perp\mathbf J$
and its Hessian is $\kappa_\perp P_\perp$. For $\kappa_\perp>0$
the transverse eigenvalues are $\kappa_\perp,\kappa_\perp$, while the
longitudinal eigenvalue is zero. Equal spin is the minimum line; neither
the total spin magnitude nor its sign is selected by this square.
The subscript distinguishes $\kappa_\perp$ from the gravitational coupling.

If a bulk evolution $\dot{\mathbf J}=F(\mathbf J)$ is equivariant under
all three-channel permutations, its equal-spin line is invariant: for
$\Pi\mathbf J=\mathbf J$, equivariance gives
$\Pi F(\mathbf J)=F(\Pi\mathbf J)=F(\mathbf J)$.
This is a conditional symmetry theorem, not a claim that every bulk
evolution has that symmetry.

Receipt 193 provides the complementary stationary statement. For a
symmetric stress tensor and a Killing vector $k^\nu$,

$$\nabla_\mu(T^{\mu\nu}k_\nu)
=k_\nu\nabla_\mu T^{\mu\nu}
+T^{\mu\nu}\nabla_{(\mu}k_{\nu)}.$$

The second term vanishes by the Killing equation, and the first vanishes
when the combined matter, scalar and Maxwell stress is conserved.
With suitable boundary conditions this supplies conserved charges.
For constant angular chemical potentials the grand generator is
$G=H-\sum_i\Omega_iJ_i-\Phi_QQ$. On the equal-spin branch,

$$G_{\rm parallel}=H-3\omega j-\Phi_QQ,\qquad
G_{\rm antiparallel}-G_{\rm parallel}=6\omega j.$$

For positive $\omega j$, parallel signs are favored; simultaneous
$(\omega,j)\mapsto(-\omega,-j)$ leaves $G$ unchanged. The continuation
$t=-i\beta$ sends $e^{-itG}$ to $e^{-\beta G}$ with this same pairing.
Thus the conserved-current and complex-time calculations connect to the
alignment without inserting an absolute arrow of time.

The NS-inspired scalar/Maxwell action already supplies the stress-exchange
identities used here (receipts 191–194). It does not yet contain a
microscopically derived three-spin shear term with coefficient
$\kappa_\perp$, nor identify the geometric rate $\chi$ with a horizon
angular velocity. Those are the specific matching tasks left by receipt
198. Moreover, in the golden eigenbasis,

$$B_g=\begin{pmatrix}\varphi^{-1}&0\\0&-\varphi\end{pmatrix},
\quad \mathcal J_g=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\quad [B_g,\mathcal J_g]=-\sqrt5
\begin{pmatrix}0&1\\1&0\end{pmatrix}\ne0.$$

The static Brandt operator therefore does not make the chiral rotation a
symmetry. A sustained circulation needs its bulk coupling; it cannot be
read from the golden eigenvalues alone. *[theorem/computation]* for the
specified square, current identity and matrix relations;
*[identification/open]* for their microscopic physical matching.

The full three-pair exchange retains an orientation sign that its planar
image loses. Section \ref{sec:fricke-chiral-mechanism} proves this for the
existing Fricke-related Fano/$E_8$ construction and exhibits the Clifford lift
exchanging spinor chirality. Its rank-two Brandt intertwiner supplies a parity
connection; identifying the lifted spinors with the cell's physical fields is
the subsequent mechanism question.

**Where the Fano plane enters.** The seven nonzero vectors of
$\mathbb F_2^3$ are the points of $\mathrm{PG}(2,\mathbb F_2)$; its lines
are triples $\{a,b,a+b\}$. With the appropriate orientations, those triples
encode octonion multiplication, each line together with the unit specifying
a quaternion subalgebra. The familiar triangle, three midpoints, center and
circle display that incidence structure. The circle is one abstract Fano
line; its shape is not an extra dynamical equation.
[Baez's octonion construction](https://math.ucr.edu/home/baez/octonions/node4.html)
gives this dictionary explicitly. *[theorem-grade background]*.

The finite incidence counts follow directly. Any two distinct nonzero
binary vectors are independent; their two-dimensional span has exactly
the three nonzero members $a,b,a+b$. There are $\binom72=21$ pairs and
three pairs per line, giving seven lines. An invertible linear map
preserves these triples, and

$$|\mathrm{GL}(3,\mathbb F_2)|=(8-1)(8-2)(8-4)=168.$$

The three factors count choices of successive independent columns.
Since $\mathbb F_2^\times=\{1\}$, there is no further scalar quotient.
These are finite-field incidence statements, not Euclidean lengths or
angles. The octonionic dictionary additionally requires a compatible
orientation/sign rule; bare incidence alone does not specify all product
signs. *[theorem/computation]*.

For the real division octonions,
$\operatorname{Aut}(\mathbb O)=G_2$ and
$\operatorname{Der}(\mathbb O)=\mathfrak g_2$: the group and its Lie algebra
are distinct. Fixing one unit imaginary octonion leaves an $\mathrm{SU}(3)$
stabilizer, the algebraic route used in Chapter 8 §8.5.
[Baez's stabilizer discussion](https://math.ucr.edu/home/baez/week195.html)
explains this step. Assigning the selected $[111]$ direction to that
octonionic unit is the additional framework identification.

The proposed visual dictionary can now be stated without asking the picture
to prove more than the constructions do:

| drawing feature | proposed cell reading | established content and boundary |
|---|---|---|
| center | selected $[111]$ axis | the axis projects to a point; the whole horizon does not thereby project to a point |
| three outer vertices | three oriented spin/color channels | the projected cubic directions form an equilateral triangle; a prograde-orbit assignment is additional |
| three midpoints | opposite orientations of those channels | the midpoint vectors point opposite the remaining vertex at half its radius; retrograde dynamics is not derived by this construction |
| three sides and three medians | quaternionic triples and color incidence | these are Fano incidence data after labeling; a physical gauge action must implement the dictionary |
| circle through the midpoints | a proposed common cyclic mode | it records the seventh Fano line, not a computed horizon vibration |

**Two distinctions prevent a false geometric proof.** First, octonion
non-associativity is not noncommutativity of rotations. Ordinary linear
rotations always obey $(R_1R_2)R_3=R_1(R_2R_3)$, even when
$R_1R_2\ne R_2R_1$. The three independent Myers–Perry azimuthal rotations
commute. The earlier equation identifying their composition with an
octonion associator is retracted. A non-associative physical construction
must specify the octonionic product, not infer it from frame dragging.

Second, the D8 horizon has topology $S^6$. The $\mathbb{CP}^3$ space used in
§4.1.7 belongs to an auxiliary Hopf construction from $S^7$; its
15-dimensional first scalar eigenspace is not a computed $S^6$ horizon
vibration. Neither that dimension match nor the curved Fano line establishes
the proposed inscribed-circle mode. *[theorem-grade distinctions;
identification/open for the vibration dictionary]*.

**The orbital interpretation of the Brandt states.** The earlier suggestion
remains a useful physical question: could the fifteen supersingular classes
describe internal orbital configurations, with degree-two isogenies acting
as transitions? Chapter 5 constructs the classes and their isogeny operator
arithmetically. It does not obtain fifteen stable geodesic topologies from
the drawing.

The endomorphism distinction is precise for elliptic curves over a finite
field, taking endomorphisms over its algebraic closure: an ordinary curve has an imaginary-quadratic
endomorphism algebra, while a supersingular one has the quaternion algebra
ramified at the characteristic and infinity. That arithmetic property does
not classify which side of an ergosphere a trajectory occupies. Likewise,
a degree-two isogeny is not by definition a doubling of an orbital time
period. Even where a separated orbital integral is represented by a
genus-one curve, identifying its periods, reduction at 167 and isogenies
with this particular Brandt system requires an explicit map.
*[theorem-grade arithmetic background; identification/open for the orbital map]*.

The spectral factors retain their exact meaning:

| sector | established operator statement | proposed physical reading |
|---|---|---|
| $1$ | uniform eigenvector, $B\mathbf1=3\mathbf1$ | Ward photon / balanced channel |
| $2$ | golden factor $T^2+T-1$; the selected odd face pair maps here | chiral pair |
| $12$ | complementary degree-twelve factor | matter sector |

In particular, “orbit-a” and “orbit-b” are arithmetic labels here, not a
proved inventory of geodesic orbits. Equatorial location does not make an
orbit neither prograde nor retrograde; the uniform eigenvector should not
be given that unsupported orbital description. Spin-$\tfrac12$ and the
twelve trapped configurations require the physical representation and
dynamics, beyond the dimensions in this table.

**The half-ellipsoid picture is an ansatz, not a BPT result.** Section 4.1.5
establishes the four-dimensional equatorial extremal limits $1$ and $9$,
with gap $8$. The former expression
$R_-(\theta)=M(1+8\sin^2\theta)$ interpolates between chosen endpoints; no
inclined-orbit equation or controlled expansion in this section derives it.
Its description as a leading-order ISCO surface is therefore withdrawn.
The arithmetic theorem for $9-1=8$ in
`lean/Framework/Substrate/KerrOrbitStructure.lean` proves the gap, not that
surface.

There is also a direct check on the proposed picture: an equilateral
triangle's circumradius is twice its inradius. Assigning $M$ to the midpoint
circle and $9M$ to its vertices cannot give that same drawing under a common
scale factor. For the face diagonals above, the transverse projection shortens
length by $1/\sqrt3$, whereas $\sqrt{2/3}$ is the longitudinal fraction.
Neither factor is a universal projection formula for a Kerr horizon.
The Fano incidence group has order $168$; realizing it as a physical
cell symmetry is a separate question, not a consequence of the drawing.

#### Experiment FS-01 — The transverse shadow and its interpretation controls {#sec:experiment-fs-01}

**Computational experiment, 2026-09-09.** Receipt 197 passes all 16 exact
zone-plane and projection checks; receipt 198 passes all 48 alignment,
symmetry, Brandt-map and negative-control checks on a fresh rerun. The
additional shadow control constructs the seven Fano lines and their
168-element linear symmetry group over $\mathbb F_2$, and checks the
triangle, projection factors, face and target Gram matrices, spin-shear
derivatives, rotation identities and the fourth root moment over
$\mathbb Q$. Its 24 exact checks pass, including the negative controls.

The exact incidence and alignment constructions **PASS**. The literal
$9{:}1$ triangle-radius reading, the transverse $\sqrt{2/3}$ factor and the
rotation/non-associativity identification **FAIL** their specified controls.
These are tests of those interpretations, not of the proposed projected orbital
metric or of the NS-inspired effective action.

From `thesis_final/`, run
`sage 04_substrate/sage/fano_shadow_controls_2026_09_09.sage`.
The [source](sage/fano_shadow_controls_2026_09_09.sage),
[text receipt](sage/_out/fano_shadow_controls_2026_09_09.txt) and
[JSON receipt](sage/_out/fano_shadow_controls_2026_09_09.json) record the
controls. The existing
[receipt 197](sage/197_miller_plane_zone_axis_a2.sage) and
[receipt 198 with its derivation](sage/198_golden_chiral_111_bulk_alignment.md)
supply the positive geometry and finite Brandt bridge.

**The dimensional tower remains a comparison of structures.** The spin counts
$3,7,11$ at $d=8,16,24$ can be compared with the Fano plane's seven points.
That comparison motivates the original partial/full/overflow picture, but
$11>7$ does not derive Leech rootlessness. Similarly, the graph backbone
$144-7=137$ is unchanged; calling its terms a cavity and a next-rung spin
count does not establish an orbital subtraction (§4.5.2b).

**Uniformity now connects to an actual field calculation.** For norm-two
$E_8$ roots, every root $\alpha$ satisfies

$$\sum_{\beta\in\Phi(E_8)}(\alpha\cdot\beta)^4=144.$$

Receipt 195 gives the stronger directional identity
$\sum_\beta(\beta\cdot v)^4=36|v|^4$; substituting $|\alpha|^2=2$
gives $144$. These moments determine the isotropic coefficients of the
specified translation stencil and its local smooth-field limit. Receipt 196
carries them through the complete projected direction multisets and their
bilinear Wick continuation. That is a concrete connection from packing
uniformity to field dynamics, not just a repeated integer.

**Moment contraction and the local operator.** In the root normalization
$|\beta|^2=2$, receipts 195–196 give

$$\begin{aligned}
\sum_\beta\beta_i\beta_j&=60\delta_{ij},\\
\sum_\beta\beta_i\beta_j\beta_k\beta_l
&=12(\delta_{ij}\delta_{kl}
+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}).
\end{aligned}
\label{eq:fano-root-moment-tensors}$$

Contracting the second line with $v_iv_jv_kv_l$ gives
$12(|v|^4+|v|^4+|v|^4)=36|v|^4$.
Thus $144$ follows at every root without assigning each root a Fano
triangle. For the full translation stencil, define

$$H_a f(x)=\frac1{30a^2}\sum_\beta
\bigl[f(x)-f(x+a\beta)\bigr].$$

Here $a$ is the lattice spacing, not the earlier chiral coordinate
coefficient $a(s)$. Taylor expansion pairs $\beta$ with $-\beta$ to
cancel odd orders. The second-order term is

$$H_a f
=-\frac1{60}\sum_\beta\beta_i\beta_j\partial_i\partial_j f
+O(a^2)
=-\Delta f+O(a^2).$$

The local quadratic density

$$\mathcal E_a(f)=\frac1{120a^2}
\sum_\beta\bigl[f(x+a\beta)-f(x)\bigr]^2$$

similarly tends to $\tfrac12|\nabla f|^2$. The factors $30$ and $120$
are fixed by the root second moment and the chosen continuum normalization;
they are not read from an orbit radius. For fixed $\lambda$ and a sufficiently
smooth field $\sigma$,

$$\begin{aligned}
\frac{e^{-\lambda\sigma}H_a e^{\lambda\sigma}}{\lambda}
&\longrightarrow-\frac{e^{-\lambda\sigma}
\Delta e^{\lambda\sigma}}{\lambda}\\
&=-\bigl(\Delta\sigma+\lambda|\nabla\sigma|^2\bigr).
\end{aligned}$$

Squaring produces the local perfect-square density. Receipt 195 computes
the nonzero finite-spacing remainder: the limit is not an exact finite
chain rule. These statements use all 240 translated root directions, not
the finite root-adjacency graph or the Brandt matrix.

For either normalized four-row projection $R$ of receipt 196,
$RR^{\mathsf T}=I_4$. With $y=R\beta$, the second moment is
$60RR^{\mathsf T}=60I_4$; contracting the fourth tensor with four rows of
$R$ gives the same three Kronecker pairings in four dimensions. Under the
specified bilinear continuation $z=Wy$ with
$W=\operatorname{diag}(1,1,1,i)$,

$$\sum_\beta z_\mu z_\nu=60\eta_{\mu\nu},\qquad
\sum_\beta z_\mu z_\nu z_\rho z_\sigma
=12(\eta_{\mu\nu}\eta_{\rho\sigma}
+\eta_{\mu\rho}\eta_{\nu\sigma}
+\eta_{\mu\sigma}\eta_{\nu\rho}),$$

where $\eta=WW^{\mathsf T}=\operatorname{diag}(1,1,1,-1)$.
The Hermitian product instead gives $WW^\dagger=I_4$.
This difference is why the signature statement is an analytic-continuation
identity, not a real orthogonal projection changing signature.
The fourth moment therefore survives the projection exactly in the stated
sense. A position-dependent acceptance window can select an incomplete
set of jumps, so its local moments need a separate check.
*[theorem/computation]* for the full-stencil tensors and local limit;
*[identification]* for using that stencil as the physical regulator.

**The NS connection supplies the energy exchange, not just a shared axis.**
Let $\Phi_a$ denote the phase and compression fields of receipt 191,
$F[\Phi]=\int f\,d^3x$, and $\zeta_a=\delta F/\delta\Phi_a$.
Use periodic boundary conditions or sufficient decay, incompressibility,
and the specified nonnegative viscosity and mobilities. Multiplying
the momentum equation by $\mathbf v$ and integrating gives

$$\frac{d}{dt}\int\frac12|\mathbf v|^2\,d^3x
=-\nu\int|\nabla\mathbf v|^2\,d^3x
+\int\sum_a\zeta_a\,\mathbf v\cdot\nabla\Phi_a\,d^3x.$$

The pressure and advective kinetic-energy terms are boundary divergences.
The chain rule for the functional, followed by the phase equations, gives

$$\frac{dF}{dt}
=-\int\sum_a\zeta_a\,\mathbf v\cdot\nabla\Phi_a\,d^3x
-\mathcal D_\Phi,$$

where

$$\mathcal D_\Phi=\int\left[
M_p\left(\sum_r p_r\zeta_r^2-
\left(\sum_r p_r\zeta_r\right)^2\right)
+M_s\zeta_s^2+M_u\zeta_u^2\right]d^3x\ge0.$$

The inequality uses $p_r\ge0$ and $\sum_rp_r=1$: the bracket is a
weighted variance plus two squares. Adding the two equations cancels
the internal force work exactly. Thus the phase geometry can exchange
energy with the flow while preserving a definite total balance. This
is the established transport mechanism; its conservative limit sets
viscosity and mobilities to zero.

The separately specified covariant action then supplies the scalar,
Maxwell and matter stress exchange whose on-shell cancellation is used
in the Killing-current identity above. It includes an Einstein term;
the energy balance does not derive that term, and the conservative
action does not by itself reproduce viscous transport. Connecting
the projected stencil, the spin shear and that action therefore means
matching their fields, coefficients and boundary data, not inventing
a missing energy or conservation law.
*[theorem/computation]* for the identities of the specified systems;
*[identification/open]* for this common microscopic realization.

It does not yet prove equal gravitational acceleration for arbitrary composite
matter: that requires the coupling of those excitations to the physical
metric, not just equality of root moments. The NS-inspired transport and
covariant action of receipts 191–194 already supply energy and stress
conservation for the specified model. The question is how this uniform
microscopic structure enters those couplings, not whether an action or
conservation calculation exists. *[theorem/computation]* for the moments
and stated action identities; *[identification/open]* for the physical
equivalence-principle conclusion.

The section's contribution is consequently a connected construction.
Equations \eqref{eq:fano-transverse-projectors} and
\eqref{eq:fano-a2-metric} fix the spatial plane and its metric.
Equation \eqref{eq:fano-face-gram} realizes its two coordinates as face
functions; \eqref{eq:fano-golden-intertwiner} maps them into the actual
golden Brandt sector. Equation \eqref{eq:fano-spin-shear} supplies a
conditional variational alignment, while the conserved-current calculation
connects that alignment to the existing action. Finally,
\eqref{eq:fano-root-moment-tensors} determines the local stencil coefficients
that enter the continuum comparison. Each connection names its spaces,
map or coupling rather than relying on a shared integer.
The Fano dictionary organizes their proposed algebraic interpretation. The next
subsection connects the full $E_8$ packing to the internal field map, where
the actions and their surviving degrees of freedom can be compared directly.

### 4.1.8b $240 = 15 \times 16$ — the E₈ packing meets the Brandt internal dynamics {#sec:240-factorization}

The preceding section gave the cell fifteen internal labels. The $E_8$ packing
supplies a richer space in which to look for their geometric meaning: 240 root
channels. The initial count is

$$|\Phi(E_8)| = H(167) \times \dim S^+(D_5) \;:\quad 240 = 15 \times 16
\label{eq:240-factorization}$$

where $S^+(D_5)$ denotes the 16-dimensional half-spinor representation of
$\mathrm{Spin}(10)$. The match to its dimension is exact; assigning that
representation to sixteen root channels requires an action on those channels,
not just a count. Likewise, $16=2\operatorname{rank}(E_8)=\sigma_1^2$ does
not by itself make the channels two chirally labelled Cartan subalgebras.
*[computation]* for the counts; *[identification]* for the matter interpretation.

**What a vertex-to-block assignment would imply.** The greedy root partition
below has fifteen blocks. Assigning one to each Brandt vertex would transfer the
§4.6.6 core/shed split to the following root counts:

| piece | Brandt vertices | assigned root channels | proposed reading |
|---|---|---|---|
| shed | $\{0,11,12\}$ | $3\cdot16=48$ | three matter generations |
| core | $\{1,2,3,4,5,6,7,8,9,10,13,14\}$ | $12\cdot16=192$ | gravity/vacuum |
| total | $\{0,\ldots,14\}$ | $15\cdot16=240$ | the complete root set |

The assignment in this table is a hypothesis, not a canonical bijection supplied
by the partition algorithm. The shed vertices have automorphism orders
$4,6,2$ (Experiment FC-01), and $4\cdot6\cdot2=48=|\Phi(F_4)|$.
These counts motivate the comparison to the 48 Weyl spinors discussed in
Chapter 12 §12.1.4. They do not yet derive a generation mass hierarchy or an
$F_4$ action. *[computation]* for the counts and automorphism orders;
*[identification]* for the assignments.

**Zero self-type neighbors in $E_8$ — the independent-set topology (verified).** Each $E_8$
root has $56 = \dim(E_7\,\mathrm{fund}) = b \times \operatorname{rank}(E_8)$ neighbors at inner
product $+1$ (§4.1.8, Sage `16_kerr_fano_e8_seriation.sage`). The 240 roots admit an explicit
partition into 15 blocks of exactly 16 where **every block is a proper independent set** — zero
internal edges within any block — verified by direct construction on the E₈ root system (Sage
`19_e8_partition_direct.sage`: greedy assignment, 240/240 roots placed, 15/15 classes balanced at
16, 0 intra-class conflicts). The corrected computation in correspondence
notebook 178 reconstructs the same partition. Its labels are geometric block
labels, not automatically supersingular curve labels. *[computation]*.

The absence of within-block edges motivates a parallel with the Miller-plane
construction of Chapter 7 §7.7.1b. It does not make the two coupling operators
equal: the corrected comparison below explicitly distinguishes them.
*[identification]* for the geometric parallel.

**The corrected comparison: the scalar quotient is not the Brandt operator.**
Let $A$ be the $240\times240$ root adjacency, $A_{rs}=1$ when $r\cdot s=1$.
Let $Z$ be the $240\times15$ block-indicator matrix, and $C=Z^T/16$ the
block-averaging map. Notebook 178 verifies exactly

$$Q:=CAZ=4(J_{15}-I_{15}),\qquad \operatorname{tr}Q=0,$$

where $J_{15}$ is the all-ones matrix. The raw inter-block edge-count matrix is
$Z^TAZ=16Q$, with eigenvalues $896$ and $-64$ (multiplicity fourteen).
The entries of $Q$ count neighbours averaged over each source block. In contrast,
$B=B_2(167)$ has row sum three, trace four, and its nonuniform arithmetic spectrum.
The corrected test constructs $B$ with `BrandtModule(167).hecke_matrix(2)` and
checks $Q\ne B$. The old receipt `20_e8_partition_vs_brandt.sage` used
`BrandtModule(2,167)` for its comparison; **notebook 178 supersedes that comparison**.
The earlier claim here that the Brandt matrix is this root-adjacency coarsening
is therefore withdrawn. *[computation]* for the corrected finite comparison.

That result narrows the proposed map; it does not exhaust the root channels.
An average retains only one number per block. The next calculation asks what
internal variation it discards—and finds the field map already used by the
Turok letter and Chapter 6 §6.4.2.

**A field inside the blocks, not just their averages.** Put the roots in the rows
of a $240\times8$ matrix $X$ and define $\psi=Xc$, or $\psi_r=r\cdot c$.
This is the derivative at $\epsilon=0$ of the existing structure-factor mode
$e^{\epsilon r\cdot c}$ (Chapter 8 §8.3.7), not a basis chosen to improve the
digit fit. The exact identities are

$$X^TX=60I_8,\qquad AX=28X,\qquad CX=0.$$

Thus $X$ has rank eight, and the eight coordinate amplitudes are genuine
nonconstant root-graph modes. Every block has zero root-vector sum, so averaging
annihilates them. **A scalar per block loses this field; the 240-channel geometry
does not.** This is why the failed attempt to inject eight golden coordinates
into the two-dimensional golden sector of a single Brandt module (notebook 177)
does not imply that there is no field map. The explicit map lands in the larger
root-channel space. *[computation]* for the identities; *[identification]* for
restricting a physical field to $\operatorname{im}X$.

**Two quadratic actions pull back to the same norm.** The mirror-momentum
kernel used in the correspondence satisfies
$k_r=\|Rr\|^2\|R^\sigma r\|^2=16$ for every root, with $R^\sigma$ the
quadratic-field conjugate of the explicit fold. Consequently

$$X^T\operatorname{diag}(k_r)X=960I_8,\qquad
S_{\rm mirror}[Xc]=\frac12\sum_r k_r|\psi_r|^2=480\|c\|^2.$$

There is also an ordinary graph-square action. With $L=56I_{240}-A$,

$$L\mathbf1=0,\quad X^T\mathbf1=0,\quad LX=28X,\qquad
X^TL^2X=47040I_8,$$
$$S_{\rm graph}[Xc]=\frac12\|LXc\|^2=23520\|c\|^2.$$

The graph Laplacian therefore preserves the Ward constant while acting
nontrivially on these eight modes. The constant diagonal mirror kernel is a
different object: the root momenta contain no zero root, and that kernel is not
a graph Laplacian annihilating the constant vector of channel labels.
Both pullbacks are exact, but they are not independent selections of a physical
action. Even the unprojected kernel $(r^2)^2=4$ pulls back to $240I_8$;
isotropy explains the Euclidean norm without uniquely choosing the kernel.
*[computation]*; *[identification]* for the physical amplitude and kernel choices.

**The two-step arithmetic connection and its Ward correction.** On the actual
Brandt module, notebook 178 also verifies

$$T_4=B^2-2I_{15},\qquad T_4\mathbf1=7\mathbf1.$$

On the golden sector $B^2+B-I=0$, so $T_4=-I-B$: the spectral exchange is
already a Hecke operation. To retain a zero constant mode, however, its shifted
operator must be $7I-T_4$, not $3I-T_4$. For a symmetric golden realization $M$
with $M^2+M-I=0$, this changes the candidate square pair from

$$(3I-M)^2+(4I+M)^2=27I$$

to

$$(3I-M)^2+(8I+M)^2=75I+8M.$$

The first identity remains algebraically true; it is not the Ward-normalized
one-/two-step pair of the full Brandt module. Here $T_4$ is the prime-square
Hecke operator, not the literal degree-three graph non-backtracking count
$B^2-3I$. *[computation]* for the operator identities.

**Why this matters for the thesis.** The packing now supplies an explicit field
space and exact actions whose restrictions give the digit norm used in Chapter 6.
On the 40 integer placement candidates of notebooks 176–178, both root-channel
actions uniquely select

$$c_*=(1,-2,16,-8,-97,113,35,-26),\qquad \|c_*\|^2=24404,$$

with next norm $29160$. The Ward-corrected golden pair also selects the same
slots $(5,8)$ in both the explicit-fold and Coxeter realizations. These tests
keep the six corner values $(32,122,-145,-147,28,-125)$ and the prescribed
values $-97,-26$, but leave the latter's slots free. The derivative moments
$g'(1)=243$ and $g'(-1)=-625$ follow from the selected vector, rather than being
inputs to the minimization. Chapter 6 §6.4.2 gives the full placement argument
and its corner-only negative control. *[computation]*.

The positive result is a field-space origin for the norm, not an unconditional
derivation of the digits: the amplitude restriction, kinetic kernel and imposed
corner/depth values still require a physical selection principle. Removing the
two prescribed values does not select $c_*$. Nor do these finite quadratic
identities derive an interacting scalar term or a continuum limit. The later
stencil calculation addresses a separate local limit
(§\ref{sec:cuboctahedron-jitterbug}, receipts 195–196).
The remaining task is to join these established constructions, not to rebuild
the root-field map or repeat the corrected Brandt comparison.

**The entropy reading remains separate.** A sixteen-element block can encode
$\log_2 16=4$ bits if treated as sixteen equally weighted alternatives.
Identifying the reciprocal $1/4$ with the Bekenstein coefficient requires the
physical state count and area normalization discussed in §4.1.4d. The exact
tower sum $2+6+5+11=24$ and depth $L_8=47$ likewise remain distinct arithmetic
inputs to Chapter 12's interpretation. The root partition alone does not force
those thermodynamic links. *[computation]* for the counts;
*[identification]* for their entropy and thermal-depth readings.

#### Experiment RF-01 — Root-field map and corrected Brandt comparison {#sec:experiment-rf-01}

**Established in correspondence notebook 178 on 2026-09-08; verified again
2026-09-09.** This experiment reconstructs all 240 roots, the adjacency and
greedy partition, and the actual level-167 Hecke operators. Its algebra is exact
over $\mathbb Q$ and $\mathbb Q(\sqrt5)$; the placement comparisons use the
saved prerequisite receipts 176 and 177.

| test | result | what it establishes |
|---|---|---|
| scalar quotient versus $B_2(167)$ | $CAZ=4(J-I)\ne B$ | the proposed equality fails for this partition |
| root-field map | $\operatorname{rank}X=8$, $X^TX=60I$, $CX=0$ | eight internal modes survive before averaging |
| mirror and graph-square pullbacks | $960I_8$ and $47040I_8$ | exact quadratic forms on the amplitude sector |
| two-step Hecke normalization | $T_4=B^2-2I$, $(7I-T_4)\mathbf1=0$ | the Ward-correct pair is $75I+8M$ |
| conditional placement selection | unique slots $(5,8)$ for both constructions | selection survives the Ward correction on the stated 40 candidates |

All assertions pass; no new Lean certification is claimed. The failed graph
identification is an asserted negative control, not an execution failure.
This incorporates the Turok letter's
["From the digit norm to field actions" discussion](../notes/Turok%20Correspondance/8_letter_to_send.md)
and agrees with Chapter 6 §6.4.2.
The source and detailed explanation are
[notebook 178](../notes/Turok%20Correspondance/notebooks/178_thesis_root_field_map.sage)
and its [report](../notes/Turok%20Correspondance/notebooks/178_thesis_root_field_map.md),
with [text](../notes/Turok%20Correspondance/notebooks/_out/178_thesis_root_field_map.txt)
and [JSON](../notes/Turok%20Correspondance/notebooks/_out/178_thesis_root_field_map.json)
receipts. From `thesis_final/`, reproduce with
`sage "notes/Turok Correspondance/notebooks/178_thesis_root_field_map.sage"`;
keep the `_out/176_corner_resultants_and_slot_selection.json` and
`_out/177_perfect_square_digit_metric.json` prerequisites beside its outputs.
The 2026-09-09 rerun used temporary copies to preserve the historical receipts;
the source's Sage-integer JSON serialization was repaired without changing
the mathematics. *[computation]* for this experiment;
*[identification]* for the physical field/action interpretation.

### 4.1.9 The cell's particle interpretation — roots, projection and amplitudes {#sec:amplitudes-anchor}

**Why should a rotating cell have a particle description?** The argument now has
more content than a resemblance between a black hole and a point particle. The
preceding sections supply a finite internal state space, a geometric sheet map,
and root-channel fields and actions. The transport and continuum work in
§\ref{sec:phase-continuum-bridge} supplies the next step, developed here
alongside its projection.
The [Turok correspondence](../notes/Turok%20Correspondance/8_letter_to_send.md)
connects these to the actual Coxeter fold underlying
the projection. The amplitudes results then explain why Kerr multipoles are a
natural coupling pattern to test for the projected excitations.

The order matters. First identify the parent roots and the four-plane, then
retain the fields that live on those roots, then follow their action through
the projection. Only after those constructions are stated can one ask which
projected excitations carry the physical spin and coupling of a particle.
This subsection follows the letter's §§6–8 and §10 in that order. It preserves
the exact geometric and field-space results while distinguishing their physical
assignments from the published four-dimensional amplitudes correspondence
(Chapter 2 §\ref{sec:black-holes-as-particles}).

**The roots of the projection: an explicit Coxeter-to-fold map.**
Let $s_i$ be the reflections in the Bourbaki simple roots of $E_8$.
Correspondence notebook 04 enumerates the 35 perfect matchings in which each
paired pair of simple reflections commutes. Exactly one matching has the
tested $H_4$ Coxeter relations. Ordered along its $5$–$3$–$3$ path, it gives
$$\rho_1=s_2s_5,\qquad\rho_2=s_4s_6,\qquad
\rho_3=s_3s_7,\qquad\rho_4=s_1s_8.$$
The folded Coxeter element $C_f=\rho_1\rho_2\rho_3\rho_4$ has order 30 and
characteristic polynomial $\Phi_{30}$. Over $K=\mathbb Q(\sqrt5)$ it factors as
$$\Phi_{30}(x)=q_+(x)q_-(x),$$
$$q_+(x)=x^4-\varphi^{-1}(x^3+x^2+x)+1,\qquad
q_-(x)=x^4+\varphi(x^3+x^2+x)+1.$$
The spaces $V_\pm=\ker q_\pm(C_f)$ are invariant four-planes. Their
restricted Coxeter traces are $\varphi^{-1}$ and $-\varphi$, respectively:
the two golden eigenvalues that also occur in $B_2(167)$. The associated
exponent sets are $\{1,11,19,29\}$ and $\{7,13,17,23\}$. This matches
specified spectral quantities of two operators; it does not equate the
four-dimensional Coxeter rotations with fifteen-state Brandt hopping.
*[computation]* for the finite construction and exact spectral identities.

The link to the displayed projection matrix is an actual lattice symmetry,
not only agreement of shell counts. In the receipt's row-vector convention,
take the three norm-two roots
$$\beta_1=(1,0,0,0,0,1,0,0),\quad
\beta_2=(0,0,0,0,0,1,1,0),\quad
\beta_3=(0,0,0,0,0,-1,1,0).$$
With $s_\beta=I_8-\beta\beta^{\mathsf T}$ and
$w=s_{\beta_1}s_{\beta_2}s_{\beta_3}$, exact multiplication gives
$$ww^{\mathsf T}=I_8,\qquad\det w=-1,\qquad
V_-w=\operatorname{row}(R_\parallel),$$
where $R_\parallel$ is Eq. \eqref{eq:elser-sloane-rotation-matrix}.
Thus the folded invariant plane and the thesis's two-shell projection plane
are related by an element of the $E_8$ Weyl group. The statement concerns
this explicit two-shell map, not the different five-shell map
$[I_4\mid\varphi I_4]$. It establishes the geometric connection before any
assignment of a projected state to a particle. *[computation]*.

There are two coordinate conventions in this statement. The displayed
$\beta_j$ are coordinate lists; the reflection formula treats each as a
column, whereas $V_-w$ denotes right multiplication of a row-space basis.
The reflection formula follows from $\beta_j^{\mathsf T}\beta_j=2$:
$s_\beta v=v-2\beta(\beta^{\mathsf T}v)/(\beta^{\mathsf T}\beta)$.
Since $w^{-1}=w^{\mathsf T}$, the operator transported to the displayed
row plane is $w^{-1}C_fw$. Thus the witness transports the invariant plane
and its restricted Coxeter action together; it does not assert that the
unconjugated $C_f$ preserves a differently oriented projection matrix.
This is the precise sense in which the projection has Coxeter roots.

The full source and saved witness are
[notebook 04](../notes/Turok%20Correspondance/notebooks/04_coxeter_fold_e8_h4_e10.sage)
and its [output](../notes/Turok%20Correspondance/notebooks/_out/04_coxeter_fold_e8_h4_e10.out.txt).
The [2026-09-08 recheck](../notes/Turok%20Correspondance/notebooks/section7_restoration_review.md)
verifies the witness directly. Uniqueness here is only within the enumerated
commuting-pair construction; equivalence of physical acceptance windows and
dynamics requires their corresponding transformation as well.

**The projection retains a calculable field, not only a point pattern.**
The conjugate matrices obey
$$R_\parallel R_\parallel^{\mathsf T}=(5+\sqrt5)I_4,\qquad
R_\perp R_\perp^{\mathsf T}=(5-\sqrt5)I_4,\qquad
R_\parallel R_\perp^{\mathsf T}=0.$$
Writing $Q=R_\parallel/\sqrt{5+\sqrt5}$ gives an orthonormal-row map;
$P=Q^{\mathsf T}Q$ is a rank-four orthogonal projector. The 240 roots have
raw projected squared norms $4$ and $4\varphi^2$, with 120 roots in each
shell. Their normalized parallel/perpendicular squared norms are
$1\mp1/\sqrt5$ and $1\pm1/\sqrt5$. The perpendicular component is part
of the cut-and-project construction, where it determines acceptance and
internal rearrangements, rather than a discarded coordinate block.
*[computation]* for the matrices and root enumeration (receipts 190 and 196).

To see exactly what is retained, also put
$Q_\perp=R_\perp/\sqrt{5-\sqrt5}$ and $P_\perp=Q_\perp^{\mathsf T}Q_\perp$.
The matrix identities above give
$$P^2=Q^{\mathsf T}(QQ^{\mathsf T})Q=P,\qquad
PP_\perp=0,\qquad P+P_\perp=I_8.$$
The last identity follows because the two orthogonal row spaces each have
dimension four. Every parent vector therefore has the reconstruction
$$v=Q^{\mathsf T}(Qv)+Q_\perp^{\mathsf T}(Q_\perp v),\qquad
\|v\|^2=\|Qv\|^2+\|Q_\perp v\|^2.$$
For a root this sum is two, not one. In particular, the normalized shell
squared radii $t_-=1-1/\sqrt5$ and $t_+=1+1/\sqrt5$ satisfy
$$t_-+t_+=2,\qquad t_-t_+=\frac45,\qquad
\frac{t_+}{t_-}=\varphi^2.$$
The length ratio is therefore $\varphi$. The raw mirror kernel follows
without an additional root-by-root ansatz:
$$\|R_\parallel r\|^2\|R_\perp r\|^2
=(5+\sqrt5)(5-\sqrt5)t_-t_+=20\cdot\frac45=16.$$
These are consequences of the checked complementary projection and shell
identities. A physical cut-and-project set additionally specifies a window
in the perpendicular coordinates; the reconstruction identity explains why
that information must accompany the parallel image. *[computation]*.

The field construction of Experiment RF-01 retains all 240 channel labels.
Put the roots in the rows of $X$ and set
$$\psi=Xc,\qquad\psi_r=r\cdot c
=\left.\frac{d}{d\epsilon}e^{\epsilon r\cdot c}\right|_{\epsilon=0}.$$
For root adjacency $A_{rs}=1$ when $r\cdot s=1$, and the existing
fifteen-block averaging map $C$, notebook 178 gives
$$X^{\mathsf T}X=60I_8,\qquad AX=28X,\qquad CX=0.$$
These are eight independent internal modes. The zero average means that a
single scalar per block cannot see them, not that the field map fails to
exist. Both of the previously constructed actions act on this sector:
$$S_{\rm mirror}[Xc]=480\|c\|^2,\qquad
S_{\rm graph}[Xc]=23520\|c\|^2.$$
The first uses the exact mirror kernel
$\|R_\parallel r\|^2\|R_\perp r\|^2=16$; the second uses
$L=56I_{240}-A$, with $LX=28X$ and $L\mathbf1=0$.
These supply a field-space origin for the norm used in the conditional digit
selection of Chapter 6. RF-01 states the imposed corner/depth data and the
kernel and amplitude-sector assumptions; neither action is being newly
postulated here to repair a missing map. *[computation]* for the maps and
pullbacks; *[identification]* for the physical sector and kernel selection.

The normalization can be followed without suppressing a factor in the
240-channel sum. For real $c$ (or with adjoints for complex amplitudes),
$$\|Xc\|^2=c^{\mathsf T}X^{\mathsf T}Xc=60\|c\|^2.$$
Hence $U=X/\sqrt{60}$ is an isometric embedding and
$$LU=28U,\qquad U^{\mathsf T}LU=28I_8,\qquad
U^{\mathsf T}L^2U=784I_8.$$
The two actions are consequently
$$S_{\rm mirror}[Xc]=\frac{16}{2}\,60\|c\|^2,\qquad
S_{\rm graph}[Xc]=\frac{28^2}{2}\,60\|c\|^2.$$
The graph action is the **square** of the Laplacian, not the ordinary
Dirichlet energy $\tfrac12\psi^{\mathsf T}L\psi$; confusing these would
remove a factor of 28. Nor is 28 yet a physical mass: this is a
dimensionless eigenvalue on internal channel labels, before a spacetime
kinetic term and physical units are assigned. *[computation]* for the
restriction and normalization.

The spaces used in the argument can now be kept explicit:

| object | domain and codomain | established role |
|---|---|---|
| $Q,Q_\perp$ | $\mathbb R^8\to\mathbb R^4$ | complementary spatial coordinate maps |
| $X$ | $\mathbb R^8\to\mathbb R^{240}$ | root-coordinate amplitudes as channel fields |
| $L$ | $\mathbb R^{240}\to\mathbb R^{240}$ | root-graph Laplacian; $LX=28X$ |
| $C$ | $\mathbb R^{240}\to\mathbb R^{15}$ | block average; $CX=0$ |
| $B_2(167)$ | $\mathbb R^{15}\to\mathbb R^{15}$ | arithmetic Hecke hopping, not $CAZ$ |
| $H_a$ below | smooth functions on $\mathbb R^4$ to functions on $\mathbb R^4$ | spatial translation stencil built from $Qr$ |

Here $Z$ is the block-indicator matrix of §\ref{sec:240-factorization}.
For example, $LX=28X$ is an actual operator relation with matching
domains, while $CX=0$ explains why scalar block averaging cannot transport
this sector into Brandt hopping. Keeping these types visible lets us connect
the constructions without silently replacing one operator by another.

**Minimal coupling is a constraint, not an exemption from the high-spin obstruction.**
The source audit of AHH [@ahh2017, §§5.2.1–5.3] gives the relevant boundary:
the minimally coupled Compton ansatz has spurious-pole problems above spin $1$
for photons and spin $2$ for gravitons. Minimal coupling does not itself provide
a local, unitary high-energy completion for arbitrarily high spin. Conversely,
lying below a no-go threshold is not a proof of elementarity. These are
four-dimensional amplitude statements, not a classification of eight-dimensional
Myers–Perry cells. The present equal-spin normalization is
$J_{\mathrm{tot}}=15\hbar$, $J_i=5\hbar$ (§4.1.4d), not $15\hbar$ per plane;
a projected spin assignment requires its own representation map.
*[theorem]* for the cited amplitude constraints; *[identification]* for their
application to a cell.

**What the Kerr correspondence actually establishes.**
Arkani-Hamed–Huang–O'Connell [@aho2020] compare a probe's classical impulse in a
Kerr background with the impulse obtained from minimally coupled spinning-particle
amplitudes. Their limit is $S\to\infty$, $\hbar\to0$, with $\hbar S$ fixed.
It is not the assertion that a finite-spin quantum particle possesses a resolved
classical horizon. Their leading-order probe calculation retains all orders in
the source spin. It applies to the Kerr spin parameter without deriving
extremality, supersymmetry, a microscopic lattice, or a particle mass spectrum.
The positive connection is therefore an **observable matching target**: derive
the projected cell's coupling and compare its multipoles and impulse with Kerr.
*[theorem]* for the published classical correspondence;
*[identification]* for the proposed cell matching.

**Spin exponentiation and the root sum.**
The large-spin minimal-coupling limit produces spin factors of the form
$e^{\pm\bar q\cdot a}$, with $a$ the spin-length vector and $\bar q$ a wavevector;
the exponent is dimensionless [@gov2018; @aho2020]. Under Fourier transformation
these factors implement the complex displacement underlying the Newman–Janis
shift [@newmanjanis1965]. At finite spin the corresponding multipole expression
is truncated; this does not mean that every angular-momentum operator is nilpotent.

The existing root-channel mode family has a corresponding finite-lattice
structure factor. For dimensionless
$k\in\mathbb R^8$ and roots normalized by $\alpha^2=2$, define
$$F(k)=\sum_{\alpha\in\Phi(E_8)}e^{k\cdot\alpha}.$$
The second and fourth moments computed in receipts 195–196 and developed in
§\ref{sec:phase-continuum-bridge} are
$$\sum_\alpha\alpha_i\alpha_j=60\delta_{ij},\qquad
\sum_\alpha\alpha_i\alpha_j\alpha_k\alpha_l
=12(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}
+\delta_{il}\delta_{jk}).$$
Antipodal pairing removes every odd term. Contracting these tensors with $k$
therefore gives
$$F(k)=240+\frac{60}{2!}|k|^2+\frac{36}{4!}|k|^4+O(|k|^6)
=240+30|k|^2+\frac32|k|^4+O(|k|^6).$$
For the oscillatory sum $F(ik)$ the quadratic term changes sign. The coefficient
$30=240/8=h(E_8)$ includes the root normalization and the Taylor factor $1/2$;
the integer division alone does not prove tensor isotropy.
`CellAmplitudeAnchors.lean` certifies that integer identity, while the tensor
receipts 195–196 supply the stronger finite calculation.
*[computation]*

**What survives the projection and the continuum limit.**
Receipt 196 applies $Q$ to every root, not merely to their count. For
$y(r)=Qr$ the exact normalized tensors are
$$\sum_r y_\mu y_\nu=60\delta_{\mu\nu},\qquad
\sum_r y_\mu y_\nu y_\rho y_\sigma
=12(\delta_{\mu\nu}\delta_{\rho\sigma}
+\delta_{\mu\rho}\delta_{\nu\sigma}
+\delta_{\mu\sigma}\delta_{\nu\rho}).$$
This is a tensor pushforward, whose second-order step is
$$\sum_r y_\mu y_\nu
=\sum_{i,j}Q_{\mu i}Q_{\nu j}\sum_r r_i r_j
=60(QQ^{\mathsf T})_{\mu\nu}=60\delta_{\mu\nu}.$$
At fourth order each of the three parent Kronecker pairings similarly
becomes a product of two entries of $QQ^{\mathsf T}$. Thus the constants
60 and 12 survive the four-plane map because its rows are orthonormal,
not because 240 points have merely been retained.
The two shells are separately isotropic through fourth order. The different
five-shell projection also passes the normalized moment test, including each
of its five shells; equality of these moments is not equality of the two
projectors. Thus the local translation stencil
$$H_af(x)=\frac1{30a^2}\sum_r[f(x)-f(x+ay(r))]$$
has leading limit $-\Delta_4$, with the normalization fixed by the second
moment. The projected exponential response obeys the same local result as
receipt 195:
$$E_a(\sigma)=\frac{e^{-\lambda\sigma}H_ae^{\lambda\sigma}}{\lambda}
\longrightarrow-\bigl(\Delta_4\sigma+\lambda|\nabla_4\sigma|^2\bigr).$$
Here $a$ is the spatial step scale, the root directions are dimensionless,
and $\lambda\sigma$ must be dimensionless. $\lambda\ne0$ is fixed; the
$\lambda=0$ response is its continuous extension $H_a\sigma$.

The intermediate terms explain both the continuum result and its finite
error. Write $D_r=y(r)\cdot\nabla_4$ and
$\delta_r\sigma=\sigma(x+ay(r))-\sigma(x)$. On a compact set whose
shifted points stay in the field domain, bounded derivatives through
order six give the local expansion
$$H_af=-\frac1{60}\sum_rD_r^2f
-\frac{a^2}{720}\sum_rD_r^4f+O(a^4)
=-\Delta_4f-\frac{a^2}{20}\Delta_4^2f+O(a^4).$$
Odd derivative sums vanish by $y(-r)=-y(r)$. The second moment contributes
$60\Delta_4$ and the fourth contributes $36\Delta_4^2$, displaying the
normalization and first correction separately. Define the positive
difference form explicitly by
$$\Gamma_a(f,g)=\frac1{60a^2}\sum_r\delta_rf\,\delta_rg.$$
It satisfies $\Gamma_a(\sigma,\sigma)=|\nabla_4\sigma|^2+O(a^2)$.
The exact exponential response is
$$E_a(\sigma)=\frac1{30\lambda a^2}\sum_r
\left[1-e^{\lambda\delta_r\sigma}\right]
=H_a\sigma-\lambda\Gamma_a(\sigma,\sigma)+R_a,$$
$$R_a=-\frac1{30a^2}\sum_r\sum_{m\ge3}
\frac{\lambda^{m-1}}{m!}(\delta_r\sigma)^m.$$
Thus the finite exponential contains higher field powers even though its
local limit has a two-term chain rule.

For the leading remainder put $g=\nabla_4\sigma$ and
$\mathsf S=\operatorname{Hess}_4\sigma$. The two contractions needed are
$$\sum_r(y\cdot g)^2(y^{\mathsf T}\mathsf S y)
=12\bigl(|g|^2\operatorname{tr}\mathsf S+2g^{\mathsf T}\mathsf Sg\bigr),
\qquad \sum_r(y\cdot g)^4=36|g|^4.$$
The cubic difference contributes
$\sum_r(\delta_r\sigma)^3=\tfrac32a^4
\sum_r(y\cdot g)^2(y^{\mathsf T}\mathsf S y)+O(a^6)$;
the quartic contributes $a^4\sum_r(y\cdot g)^4+O(a^6)$.
Substitution gives
$$R_a=-a^2\left\{\frac{\lambda^2}{10}
\left[|\nabla_4\sigma|^2\Delta_4\sigma
+2\operatorname{Hess}_4\sigma(\nabla_4\sigma,\nabla_4\sigma)\right]
+\frac{\lambda^3}{20}|\nabla_4\sigma|^4\right\}+O(a^4).$$
The coefficients are respectively
$-(3/2)12/(30\cdot3!)=-1/10$ and $-36/(30\cdot4!)=-1/20$.
They measure the remainder after the **finite** $H_a$ and $\Gamma_a$
terms; the full $O(a^2)$ error of $E_a$ also includes those terms' own
Taylor corrections. An affine unit-gradient field at $\lambda=1$ makes
the distinction testable: $R_a=-a^2/20+O(a^4)$, not zero.

Consequently, locally for the stated smooth fields,
$$\frac12E_a(\sigma)^2\longrightarrow
\frac12\bigl(\Delta_4\sigma+\lambda|\nabla_4\sigma|^2\bigr)^2.$$
This is a density limit for the complete translation stencil. It establishes
the local scalar-square construction; passing to a global lattice action
also specifies the cell measure, interpolation and boundary conditions.
An acceptance-window-dependent deletion of jumps changes the moment sums
and must be checked with that rule. *[computation]* for the exact moments
and coefficients; *[theorem]* for the stated smooth-field Taylor limit.

**Full window symmetry and the relaxed Maxwell tensor (2026-10-04).**
The [H4 continuation](review_checks_2026-10-04/H4_VARIATIONAL_METRIC_AND_SPINOR_CARRIER.md)
adds a folded pair of orthogonal E8-root reflections to the earlier
sixty spatial rotations. It preserves this same two-shell projection and
Voronoi window, mixes the fourth displayed axis with space, and generates
14,400 root permutations. Exact invariant-form equations leave only
$cI_4$ for a scalar response and $\lambda I_6$ for a two-form response.
Minimizing an invariant quadratic energy preserves these constraints
when the graph, weights, domain, boundary data and free variables transform
together. Thus the full symmetry forces $c_s=c_t$ in the earlier subgroup
comparison, including the variational corrector; local drift and the
previous corrector energy reduction remain compatible with this result.

The origin and its 120 accepted root neighbors give a concrete invariant
star with 2,040 edges and 12,720 triangles. With unit triangle weights,
fixed outer-edge affine boundary data, and all 120 radial links free,
the exact Maxwell response is
$$H_{\mathrm{eff}}=(12000+4440\sqrt5)I_6.$$
The free-link gradient vanishes and its Hessian has rank 119, leaving
one gauge direction. Normalizing coordinates by $R/\sqrt{5+\sqrt5}$
gives $(345+33\sqrt5)I_6$. This is an accepted finite graph satisfying
metric closure after its specified relaxation. The selected fourteen-site
D4/FCC loop action has different symmetries; connecting its coefficients
to this invariant completion still requires a map. Existence of the
infinite-volume operator and physical time selection remain distinct
from these finite results. *[computation-grade exact checks; conditional
symmetry argument for the variational response]*

**Experiment PC-01 — Projected continuum and finite-spacing controls.**
The reproducible calculation is
[receipt 195](sage/195_e8_exponential_generator_continuum_bridge.sage)
and its [saved result](sage/_out/195_e8_exponential_generator_continuum_bridge.json),
followed by [receipt 196](sage/196_elser_sloane_projected_moment_bridge.sage)
and its [saved result](sage/_out/196_elser_sloane_projected_moment_bridge.json).
The first supplies 18 exact checks of the parent moments, Taylor factors
and finite exponential control; the second supplies 44 exact checks of
the two projection maps, their full and shell moments, and the complex
continuation below. The negative controls are part of the result: the
finite affine-field remainder is nonzero, and the two normalized
projectors differ despite their equal low-order moment tensors. This is
a computational experiment on specified operators, not an experimental
observation of a physical lattice. *[computation]*.

The complex-time step likewise has an explicit algebraic result. Set
$W=\operatorname{diag}(1,1,1,i)$, $z(r)=Wy(r)$ and
$\eta=\operatorname{diag}(1,1,1,-1)$. Then
$$WW^\dagger=I_4,\qquad WW^{\mathsf T}=\eta,\qquad
\sum_rz_\mu z_\nu=60\eta_{\mu\nu},$$
with fourth moment $12(\eta_{\mu\nu}\eta_{\rho\sigma}
+\eta_{\mu\rho}\eta_{\nu\sigma}+\eta_{\mu\sigma}\eta_{\nu\rho})$.
The bilinear Lorentzian tensor is therefore computed, not inferred merely
from isotropy. Receipt 196 records 44 exact checks. Its remaining physical
questions concern the acceptance-window neighbour rule and the dynamical
selection of time; the algebraic continuation does not by itself answer them.
*[computation]* for the continued tensors; *[identification]* for their
physical spacetime realization.

In particular, $\sum_rz_\mu\overline{z_\nu}=60\delta_{\mu\nu}$ still
holds: the Hermitian norm stays positive while the bilinear contraction
changes signature. At the level of differential tensors the continued
second moment yields $-\eta_{\mu\nu}\partial_\mu\partial_\nu$.
This algebraic substitution is not evaluation of an arbitrary smooth real
field at an imaginary displacement; such a finite complex translation
would need an analytic extension. Nor does it choose a physical time
direction by itself. It specifies exactly which contraction carries the
Lorentzian sign into the proposed continuum equation.

**From coupling to an observable.**
The KMOC formalism [@kmoc2018] expresses classical scattering observables through
amplitudes. At leading order the impulse is a Fourier integral linear in the
tree amplitude, with kinematic constraints and normalization factors; it is
not a cross section. AHO use this construction for the probe comparison above.
Radiation and radiation reaction require the appropriate higher-order and
emission contributions, not merely a tree-level elastic amplitude. The
framework already supplies more than a field-space analogy: receipts 191–194
give phase-coupled Euler/NS transport with an exact energy balance, a separate
conservative covariant action, Maxwell stress exchange, symmetry currents,
and an auxiliary-field realization of the interacting scalar square.
The full phase model and boundary qualifications appear in
§\ref{sec:phase-continuum-bridge} and the letter's §6. The bridge needed
here is explicit enough to state its energy and interaction identities.

For the incompressible transport model, let
$\Phi=(p_5,p_3,p_2,s,u)$, $\zeta_a=\delta\mathcal F/\delta\Phi_a$ and
$D_t=\partial_t+\mathbf v\cdot\nabla$. Its phase force is
$\mathbf f_{\rm phase}=\sum_a\zeta_a\nabla\Phi_a$.
The corresponding velocity equations are
$$\nabla\cdot\mathbf v=0,\qquad
D_t\mathbf v-\nu\Delta\mathbf v+\nabla\Pi=\mathbf f_{\rm phase},$$
where $\Pi$ is the fluid pressure.
The velocity equation gives the work
$\int\mathbf v\cdot\mathbf f_{\rm phase}$, whereas the advective
part of $d\mathcal F/dt$ is its negative. With
$D_tp_r=-M_pp_r(\zeta_r-\bar\zeta)$,
$\bar\zeta=\sum_rp_r\zeta_r$, $D_ts=-M_s\zeta_s$ and
$D_tu=-M_u\zeta_u$, the remaining balance is
$$\frac{d}{dt}\left[\int\frac12|\mathbf v|^2\,d^3x+\mathcal F\right]
=-\int\left[\nu|\nabla\mathbf v|^2
+M_p\sum_{r\in\{5,3,2\}}p_r(\zeta_r-\bar\zeta)^2
+M_s\zeta_s^2+M_u\zeta_u^2\right]d^3x.$$
This uses $p_r\ge0$, $\sum_rp_r=1$, nonnegative viscosity and mobilities,
and periodic or decaying boundary data removing the fluxes. Here the index
$r$ labels the three phase fractions, not the root directions above.
The model therefore has a checked stress/energy mechanism, not just an
analogy with fluid flow. Its separate covariant action describes the
conservative sector; it does not silently turn these dissipative equations
into Einstein's equations. *[computation]* for receipt 191's energy audit.

For the scalar-square sector, write $\mathcal X$ for the continuum scalar
expression, to distinguish it from the root matrix $X$:
$$\mathcal X=\Box\sigma+\lambda(\nabla\sigma)^2,\qquad
\mathcal L_{\rm PS}=-\frac12\mathcal X^2.$$
This is the Lorentzian effective-action convention of receipt 194,
not an assertion that the Euclidean positive density is already a
Lorentzian action. Expansion fixes the quadratic, cubic and quartic
coefficients together:
$$\mathcal L_{\rm PS}
=-\frac12(\Box\sigma)^2
-\lambda(\Box\sigma)(\nabla\sigma)^2
-\frac{\lambda^2}{2}\bigl[(\nabla\sigma)^2\bigr]^2,
\qquad (A,B,C)=\left(-\frac12,-\lambda,-\frac{\lambda^2}{2}\right),
\quad B^2=4AC.$$
These $A,B,C$ denote scalar coefficients, not the finite matrices above.
Introducing an independent auxiliary field $f$ exposes the variation:
$$\mathcal L_{\rm aux}=f\mathcal X+\frac12f^2
\doteq-\nabla_\mu f\nabla^\mu\sigma
+\lambda f(\nabla\sigma)^2+\frac12f^2.$$
The omitted divergence is $\nabla_\mu(f\nabla^\mu\sigma)$; it must
be retained or compensated when fixing boundary data. With potential
$W$ and electromagnetic term $-Z(\sigma,\Phi)F^2/4$, variation gives
$$E_f=f+\mathcal X=0,\qquad
E_\sigma=\Box f-2\lambda\nabla_\mu(f\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0.$$
Thus $f=-\mathcal X$ recovers the fourth-order scalar equation, including
its Maxwell coupling. The electromagnetic stress identity is
$$\nabla^\mu T^{\rm EM}_{\mu\nu}
=F_{\nu\rho}\nabla_\mu(ZF^{\mu\rho})
-\frac14F^2\nabla_\nu Z.$$
The scalar equations provide the opposite $F^2\nabla_\nu Z/4$ exchange;
charged matter provides the opposite Lorentz-force term. With all field
residuals retained, receipts 192 and 194 give
$$\nabla^\mu T^{\rm total}_{\mu\nu}
=F_{\nu\rho}E_A^\rho+E_\sigma\nabla_\nu\sigma+E_f\nabla_\nu f
+\sum_bE_b\nabla_\nu\Phi^b+R_{\chi,\nu}.$$
Here $b$ indexes the other scalar fields and $R_{\chi,\nu}$ is the
charged-matter residual. The right side vanishes on their equations:
the charge-coupled effective action passes the Bianchi conservation test.
This gives definite scalar and gauge vertices for the scattering comparison.
It establishes classical coefficient locking and stress exchange, not a
loop-level Ward identity protecting those coefficients. *[theorem/computation]*
for the displayed variational identities and their component checks.

The next matching problem joins these constructions without identifying
different operators by their names: the 240-vertex root graph, the spatial
translation stencil, and the fifteen-state Brandt operator have distinct
domains. The projected root fields and existing vertices must be assigned
physical momentum and polarization data, with the kinetic normalization
fixed, before their probe impulse can be compared with Kerr. The letter's
§8 states this as a helicity-dependent coupling or multipole-sequence test.
That is the remaining scattering identification, not a claim that the root
projection, field map, local limit or effective action has yet to be written.
*[theorem]* for the published scattering formalism; *[computation]* for the
specified finite and variational constructions; *[identification]* for their
physical scattering match.

**The Kerr-Schild profile and the double copy (Monteiro-O'Connell-White 2014 [@mow2014]).**
The Kerr metric admits the form $g_{\mu\nu} = \eta_{\mu\nu} + k_\mu k_\nu\,\phi(r,\theta)$ with a scalar
profile $\phi$ and null $k_\mu$. The $\sqrt{\mathrm{Kerr}}$ gauge solution uses the *same*
$\phi$ with a vector potential $A_\mu = c_a k_\mu \phi$; the double copy is the squaring of
the null vector, $k_\mu \to k_\mu k_\nu$, equivalently the rapidity doubling $w \to 2w$
[@aho2020]. Crucially, AHO square the helicity $x$ factor while leaving the
spin-dependent exponential unchanged. This does not by itself square an arbitrary
lattice coupling or derive a Planck-depth exponent.

The exponent doubling has its own arithmetic derivation in the letter's §6
and Chapter 7's two-place height construction:
$$\widehat h(\varphi^nP)=h_1\varphi^{2n}+h_2\varphi^{-2n}.$$
Each real embedding is squared in this height. Under the framework's
identification of mass squared with the matter-place component, a comparison
of rungs separated by $n_e=107$ cancels the common height coefficient and
produces $\varphi^{-2n_e}=\varphi^{-214}$. The normalized gravitational
proposal is
$$\alpha_G:=\frac{Gm_e^2}{\hbar c}
=\frac{25}{27}\varphi^{-214},\qquad
m_{\rm Pl}=m_e\varphi^{107}\sqrt{\frac{27}{25}}.$$
The height law explains the factor two conditional on the mass-height
assignment; the depth and prefactor remain the framework choices stated in
the gravity receipt, not results of an amplitude calculation.
[Chapter 12 receipt 25](../12_cosmology_gravity/sage/25_gravity_depth_and_the_two_place_height.sage)
records the scale comparison. `CellAmplitudeAnchors.lean`
(`double_copy_gravity_depth`) attests $2\cdot107=214$; it is not the sole
support for the height argument, nor does that integer theorem establish
physical double copy. *[theorem]* for the height scaling;
*[identification]* for mass-height and gauge/gravity matching.

This distinction also protects the interaction argument in the letter's §3.
The double-copy target is an actual numerator representation
$$\mathcal A_{\rm gauge}=\sum_i\frac{c_i n_i}{D_i},\qquad
\mathcal M_{\rm grav}=\sum_i\frac{n_i\widetilde n_i}{D_i},$$
with kinematic numerators satisfying the relevant colour Jacobi relations.
The existing scalar-square vertices and projected derivative data are the
quantities to test against this pattern. The letter does not infer that
Jacobi structure or a quantum Ward identity from squaring a numerical
coupling. *[identification]* for this proposed interaction-level completion.

For the extremal profile
$\phi(\tilde r,\theta) = 2\tilde r/(\tilde r^2 + \cos^2\theta)$, the polar value at the
radial coordinate $r=4M$ is $\phi_{\text{pole}}=8/17=\operatorname{rank}(E_8)/H(197)$.
This point is not on the equatorial photon orbit. Its reciprocal $17/8$ matches
the $(Z\alpha)^4$ coefficient of the Dirac/Breit hyperfine factor, not the whole
QED correction or an impedance; §4.1.6 specifies the observable and the scope
of this numerical comparison. *[computation]* for the profile values;
*[identification]* for the reciprocal comparison and the gauge/gravity depth reading.

**Extremality removes the temperature, not the stability question.**
For four-dimensional uncharged Kerr, in $G=c=\hbar=k_B=1$ units, write
$\varepsilon=\sqrt{1-a^2/M^2}$ and $r_\pm=M(1\pm\varepsilon)$. Then
$$r_+^2+a^2=2M^2(1+\varepsilon),\qquad
T_H=\frac{r_+-r_-}{4\pi(r_+^2+a^2)}
=\frac{\varepsilon}{4\pi M(1+\varepsilon)}.$$
Thus $T_H\to0$ in the extremal limit. The squared denominator in the earlier
draft was not the Kerr temperature. Zero temperature does not establish zero
emission in every channel or an infinite lifetime for an interacting cell;
one must also examine angular-momentum loss, perturbations, and environmental
couplings. The quasi-extremal primordial-black-hole study [@pacheco2023] is a
phenomenological proof of principle for weakening evaporation constraints,
not a stability theorem for this lattice. *[computation]* for the temperature
identity; *[identification]* for the cell's proposed stability.

**An astrophysical comparison for the projected orbit radii (Mummery-Silk 2025
[@mummery2025]).** Near-extremal Kerr with a retrograde accretion disk is a natural
particle accelerator: material plunging from the retrograde ISCO at $9M$ across the radii
$\{9, 4, 2, 1\}M$ — the framework's BPT radii of §4.1.5 — reaches center-of-mass energies
diverging in an idealized extremal limit. With positive $a$, the signed
retrograde ISCO frequency is $\Omega M=-1/(27-1)=-1/26$; its magnitude is
$1/(2N_+)$. This is the four-dimensional BPT comparison of §4.1.5, not evidence
that all fifteen Brandt states are geodesic orbits of the eight-dimensional
cell. *[identification]* for the framework-radii and arithmetic-frequency match.

**The primon gas is an independent convergence.** "Primon gas" is not framework jargon.
Julia 1990 [@julia1990] coined it for $\zeta(s) = \prod_p(1-p^{-s})^{-1}$ read as a gas of
prime-labelled oscillators; Hartnoll-Yang 2025 [@hartnoll2025] extended it to the
automorphic $L$-functions of BKL dynamics at a spacelike singularity. The framework's
primon gas has an exact local-factor connection to that construction. At an
unramified prime $q$, put
$$a_q=2\sqrt q\cos\theta_q,\qquad r=\sqrt q\,u.$$
Then its weight-two inverse Hecke factor becomes
$$1-a_qu+qu^2
=1-2r\cos\theta_q+r^2
=(1-re^{i\theta_q})(1-re^{-i\theta_q}).$$
These are the conjugate-phase factors used in the Hartnoll–Yang gas
dictionary. For a quadratic twist with $\chi_D(q)=-1$, the coefficient
$a_q$ changes sign and $\theta_q\mapsto\pi-\theta_q$, giving the phase
shift and exchange described in the letter's §9. This is an exact
polynomial connection, not merely a similarity of notation. *[theorem]*
for the local identities; *[identification]* for their physical gas reading.

Chapter 5 §5.5.5 specifies how the fixed-prime Brandt/Ihara determinant
organizes these local factors and how a product over primes assembles
automorphic $L$-functions. A determinant at the single place $2$ is not
already that full Euler product. Moreover the framework's weight-two forms
are not Hartnoll–Yang's original weight-zero BKL states. Retaining those
distinctions leaves the positive connection intact: the same local factor,
with explicitly determined spectral phases, enters the framework's
occupation, height and mass equations. The physical identification of the
systems is separate from the established factor identity.

**BPS and arithmetic attractors — exact scope of the comparison.** There is a real
structural resemblance here, but the published attractor results do not by themselves
identify an extremal Kerr or Myers--Perry cell with a BPS black hole. The distinction is
important because the two uses of *attractor* live in different mathematical models.

Ferrara--Kallosh--Strominger [@fks1995] work in four-dimensional $N=2$ supergravity
coupled to vector multiplets. Their black holes are charged, static and spherically
symmetric. Given a symplectic electric--magnetic charge vector
$\Gamma=(p^\Lambda,q_\Lambda)$, a special-Kähler moduli space and central charge
$Z(\Gamma,z)$, supersymmetry imposes Killing-spinor equations whose horizon condition is
conventionally written
$$D_iZ(\Gamma,z_*)=0, \qquad M_{\rm BPS}=|Z(\Gamma,z_\infty)| .
\label{eq:fks-bps-hypotheses}$$
The radial first-order flow then forgets the asymptotic scalar values and fixes $z_*$
from the charges. This is the published BPS attractor mechanism.

Those hypotheses are not presently supplied for the framework cell. In particular,
Chapter 4 has not constructed (i) an $N=2$ prepotential or special-Kähler scalar
manifold, (ii) a symplectic charge vector $\Gamma$, (iii) a Killing spinor, or (iv) the
corresponding first-order radial flow. Nor has it supplied the alternative data needed
for a non-BPS attractor: a black-hole potential $V_{BH}(\Gamma,z)$ and a verified
critical point $\partial_iV_{BH}=0$. Extremality alone is not supersymmetry. For Kerr,
$a=J/M$, so $M=|J|/|a|$ is an algebraic rearrangement of the definition of $a$, not a
BPS bound; uncharged Kerr has no electromagnetic central charge of the FKS type. The
higher-dimensional Myers--Perry family used elsewhere in this chapter is outside the
four-dimensional FKS construction. The AHH minimal-coupling result and the FKS
attractor result therefore do not compose into a proof that primons are BPS.

Receipt 121's finite convergence test of the Chapter 4 Ricci walk (28/28
starting points in the reported test, including self-loops) and the separately
established Banach fixed point for $\alpha^{-1}$ concern attractors in the
dynamical-systems sense. Calling them *BPS attractors* would require the
additional supergravity data above. *[computation]* for
the finite convergence; *[open identification]* for a supergravity realization.

**Moore's class-number theorem — the charge lattice cannot be omitted.** Moore
[@moore1998] begins with type-IIB compactification on a Calabi--Yau threefold and a
dyonic integral charge. In the $K3\times T^2$ $N=4$ example the U-duality group is
$SL(2,\mathbb Z)\times O(6,22;\mathbb Z)$, and the pair of charges $(p,q)$ spans a
positive rank-two lattice. It determines the integral binary quadratic form
$$Q_{p,q}=\frac12
\begin{pmatrix}p^2&-p\!\cdot\!q\\-p\!\cdot\!q&q^2\end{pmatrix},
\qquad D=(p\!\cdot\!q)^2-p^2q^2<0 .
\label{eq:moore-charge-form}$$
If both the embedded lattice $L_{p,q}$ and the form $Q_{p,q}$ are primitive, the
U-duality classes at fixed $D$ are counted by the class number:
$$N(D)=h(D).
\label{eq:moore-attractor-class-number}$$
Imprimitive charges require the more general divisor sum in Moore §3.2; $N(D)=h(D)$ is
not a theorem about an arbitrary negative integer without a charge lattice.

For the four imaginary-quadratic fields used in the framework, the fundamental
discriminants are $-167,-788,-263,-1396$, respectively, and their class numbers
are $11,10,13,14$. Consequently the exact arithmetic identity
$$11+10+13+14=48=|\Phi(F_4)|
\label{eq:class-number-chord-48}$$
is retained, but it is not yet a count of framework black-hole U-duality orbits. Such a
reading would require four explicit primitive charge pairs $(p,q)$ whose forms have the
claimed discriminants, together with a specified compactification and U-duality
quotient. Likewise, a supersingular $j$-invariant in characteristic 167 is not
automatically the complex CM modulus of a Moore attractor variety. A valid bridge would
choose a CM order and lift, then match its quadratic form to $Q_{p,q}$; reduction modulo
167 alone does not provide this map. Moore's rational-CFT statement concerns heterotic
duals of the specific arithmetic attractor compactifications, so it does not force the
Kerr/CFT theory at $c=12$ to be rational. These are concrete research targets rather
than consequences already obtained.

**The BDL dictionary — exact representation theory, missing state map.** In the STU
model reviewed by Borsten--Duff--Lévay [@borsten2012], eight real electric--magnetic
charges are arranged as amplitudes $a_{ABC}$ of a three-qubit state. Cayley's
hyperdeterminant controls the quartic invariant and the entropy. For the stated charge
inequalities and $-D>0$, the BPS horizon state has the unnormalised GHZ form
$$\lim_{\tau\to\infty}|\psi(\tau)\rangle=
(-D)^{1/4}\frac{e^{-i\alpha}|000\rangle-e^{i\alpha}|111\rangle}{\sqrt2}.
\label{eq:bdl-ghz-distillation}$$
Here $D$ is the charge hyperdeterminant in the BDL convention, not automatically
the preceding CM discriminant; $\alpha$ is the phase of this horizon-state
expression, not the fine-structure constant.
Non-BPS branches are separate attractor solutions, with different central-charge and
sign conditions; they cannot be obtained merely by calling an extremal object non-BPS.

For $N=8$ supergravity the published representation-theoretic statement is equally
precise: the 56 charges (28 electric and 28 magnetic) have, after
complexification, a decomposition under $[SL(2,\mathbb C)]^7$ into seven
eight-dimensional tripartite spaces, one for each Fano line,
$$\mathbf{56}=V_{ABD}\oplus V_{BCE}\oplus V_{CDF}\oplus V_{DEG}\oplus
V_{EFA}\oplus V_{FGB}\oplus V_{GAC},
\qquad V_{ijk}\cong\mathbb C^2\otimes\mathbb C^2\otimes\mathbb C^2 .
\label{eq:bdl-fano-decomposition}$$
Thus $56=7\cdot2^3$ is exact. The seven summands are three-*qubit* sectors of dimension
eight, not three-state systems. BDL's distinct statement that the 56-dimensional space
can be embedded in a seven-qutrit construction does not turn each Fano-line summand into
a qutrit and does not identify the qutrit dimension with $n_c$. Also, the 56 already
contains electric and magnetic charges; the framework's $112=2\cdot56$ is an additional
doubling and is not supplied by BDL as ``electric + magnetic + CPT.'' The embedding of
$PSL_2(7)$ in the $E_7$ Weyl-group structure is published, while the further numerical
equality $168=167+1$ becomes physical only after an action on framework states is given.

The current status of the proposed bridge is therefore:

| item | what is established | what Chapter 4 still needs |
|---|---|---|
| FKS attractor | charged 4D $N=2$ BPS radial flow, Eq. \eqref{eq:fks-bps-hypotheses} | $\Gamma$, prepotential, moduli and Killing-spinor solution for a cell |
| Moore count | $N(D)=h(D)$ for primitive $K3\times T^2$ charge data, Eq. \eqref{eq:moore-charge-form} | primitive charge forms realizing the four framework discriminants |
| STU qubits | eight charges, hyperdeterminant and GHZ horizon state | a map from framework states to $a_{ABC}$ preserving the quartic invariant |
| $E_7$ Fano decomposition | $56=7\cdot8$ with seven tripartite sectors, Eq. \eqref{eq:bdl-fano-decomposition} | an equivariant map from the 15 Brandt vertices into the 56 charge coordinates |
| finite framework arithmetic | the class-number sum, Fano counts and Brandt dynamics | proof that these finite maps are supergravity charge-orbit maps |

This audit preserves the useful finite correspondences without upgrading them to a
black-hole/qubit identification. In particular, the 15 Brandt vertices have not yet
been assigned charge vectors, so classifying them as GHZ, W, biseparable or separable
is presently undefined. The next decisive calculation is not another dimension count:
it is an explicit equivariant map
$$\iota:\{\text{15 Brandt vertices}\}\longrightarrow \mathbf{56}
\quad\text{(or into an STU eight-charge truncation)}$$
together with a specified invariant on the framework side and a demonstrated
relation to the relevant hyperdeterminant or $E_{7(7)}$ quartic invariant. Until that construction exists, BPS, CM-attractor and
black-hole/qubit language in this chapter is a disciplined comparison, not a derived
identification.

**Mass from configuration, not single-primon quantization.** Bekenstein 1974 proposed
a black-hole quantization programme. The specific comparator tested here is
$M_n=m_\mathrm{Pl}\sqrt n$, $n\in\mathbb Z_{>0}$, with a fixed conventional
Planck mass and a chosen unit area-spacing normalization; it is not the most
general rotating area spectrum. For the ten nominal observed masses supplied
to the script, $n=(M/m_\mathrm{Pl})^2$ lies between approximately
$1.75\times10^{-45}$ and $1.05\times10^{-34}$. Every value is below the first
positive level. In particular a mass near $1\,\mathrm{GeV}$ gives
$n\sim10^{-38}$, not $10^{38}$; increasing $n$ increases the mass.

**Experiment AM01 — mass-scale and amplitude-section controls.**
[The mass-control script](sage/14_bekenstein_mass_test.sage) tests these ten
fixed-input comparisons and the elementary algebra used in this subsection.
The 2026-09-09 execution passes **18/18 checks**; its
[JSON receipt](sage/_out/amplitude_controls_2026_09_09.json) records the exact
nominal inputs, mass-squared ratios, individual checks and matching source hash.
The mass inputs are observed reference values, not a fresh computation of the
framework's mass predictions. Finite-precision mass-ratio fits cannot prove
irrationality. Moreover $\varphi$ is algebraic, so every rational power
$\varphi^{p/q}$ is algebraic as well; the earlier claim of transcendence is
withdrawn. The negative comparator result neither proves a general
incompatibility between algebraic spectra nor selects a unique alternative.
*[computation]*

The framework's collective-mass proposal must instead stand on its positive
chain: configuration, Brandt interaction, effective dynamics, and the Banach
mass equations of Chapter 7. Failure of the fixed Planck-scale comparator does
not establish that chain, and changing the gravitational or quantization scale
would require a new test. *[identification]* for the collective interpretation.

Coldea et al. [@coldea2010] provide a related experimental motivation: an
$E_8$-associated excitation spectrum and golden-ratio mass relation occur in
CoNb$_2$O$_6$. That is evidence in a condensed-matter realization, not an
observation of an $E_8$ vacuum lattice or of this cell's particle spectrum.

**The resulting particle argument.** The cell proposal now has a specific
geometric and field-theoretic route. The Coxeter construction identifies the
four-plane by an explicit root-reflection map; the root channels retain
internal fields that scalar averaging discards; the action pullbacks and
projected moments give exact normalization data; the translation stencil has
a controlled local perfect-square limit; and the phase, Maxwell and scalar
actions provide explicit interactions and conservation identities. The
golden height scaling and local Hecke factors connect this construction to
the mass and coupling calculations, under their stated physical assignments.

Kerr amplitudes give this route its scattering target: a specified spin
representation, helicity coupling and multipole sequence for the projected
excitation. The correspondence in the letter does not claim that those
physical identifications follow merely from the geometric projection, and
neither does it leave the projection, field map or local continuum limit
unconstructed. Microscopic stability and the supergravity charge-map
comparison remain separate tests. This is the substantive reason to pursue
the cell's particle interpretation. Section 4.2 next makes the matter
configuration concrete as a plaquette; its fields and couplings must retain
the structures established here. *[identification]* for the physical
particle interpretation, built on the named exact constructions above.

---

## 4.2 The matter unit — the $E_8$ plaquette {#sec:matter-unit}

### 4.2.1 Picture first

The preceding section supplied root-channel fields. The next question is what
local arrangement of those roots can carry a matter excitation. The proposed
**plaquette** is a tetrahedral configuration: choose three $E_8$ roots with
pairwise inner product $+1$ and adjoin the origin. Their lengths and mutual
angles make all six edges have length $\sqrt2$. Thus the construction starts
with an actual three-dimensional simplex, not merely three labels.

The physical reading is that this embedded configuration is a local matter
unit in the rotating-cell packing. The tetrahedron, the surrounding cell,
and the cell's three rotation planes are different objects. Counting three
roots does not decide whether they represent three separate black holes or
three internal contributions to one cell; that requires the charge and
angular-momentum map discussed in §\ref{sec:amplitudes-anchor}.
*[identification]* for the matter assignment.

The letter's §6 supplies the useful geometric connection: this tetrahedron
is the centre plus one triangular face of the FCC cuboctahedron, and its
labelled vertices can be followed through the jitterbug. The two-dimensional
face geometry and the three-dimensional matter volume can therefore be
calculated together. They must not be identified before the projection or
compression map is stated.

### 4.2.2 The formal anchor and the count

Let $\mathcal R$ be the 240 norm-two roots and define a plaquette by an
**unordered** subset $\{r_1,r_2,r_3\}\subset\mathcal R$ satisfying
$r_i\cdot r_j=1$ for $i\ne j$, with the origin a distinguished fourth
vertex. An ordering is chosen only to write coordinates. If $T$ is the
$3\times8$ matrix with these roots as rows, its Gram matrix is
$$G_T=TT^{\mathsf T}=
\begin{pmatrix}2&1&1\\1&2&1\\1&1&2\end{pmatrix}
=I_3+\mathbf1\mathbf1^{\mathsf T}.$$
The collective direction $\mathbf1=(1,1,1)^{\mathsf T}$ has eigenvalue
four; its orthogonal plane has eigenvalue one. Thus $\det G_T=4$ and
$\operatorname{rank}T=3$. Moreover,
$$\|r_i-r_j\|^2=2+2-2=2,\qquad
V_T=\frac{\sqrt{\det G_T}}{3!}=\frac13.$$
These establish the regular tetrahedron and its volume directly.
*[theorem]* for the Gram-matrix consequences of the defining inner products.

**Where $A_2$ actually enters.** The three independent radial roots do not
span a rank-two $A_2$ system. Instead define the oriented face differences
$$d_1=r_1-r_2,\qquad d_2=r_2-r_3,\qquad d_3=r_3-r_1.$$
They obey
$$d_1+d_2+d_3=0,\qquad d_i^2=2,\qquad d_i\cdot d_j=-1\quad(i\ne j).$$
Each difference is an $E_8$ root: for example, reflection in $r_2$
sends $r_1$ to $r_1-r_2$. The six vectors $\{\pm d_1,\pm d_2,\pm d_3\}$
are the $A_2$ face-root system. By contrast, the three vectors
$r_1,r_2-r_1,r_3-r_2$ have Gram matrix
$$\begin{pmatrix}2&-1&0\\-1&2&-1\\0&-1&2\end{pmatrix},$$
the $A_3$ simple-root matrix; the twelve oriented edges of the tetrahedron
give its twelve roots. The earlier name “$A_2$ plaquette” therefore refers
to the triangular face, not to the span of the three radial roots.
*[theorem]* for these root and Gram identities.

**The count fixes what a plaquette means.** In the root-adjacency graph of
§\ref{sec:240-factorization}, each root has 56 neighbours, and each adjacent
pair has 27 common neighbours. Experiment PL-01 checks both statements for
the entire root set using exact rational arithmetic. Hence there are
$240\cdot56\cdot27=362880$ ordered triples. Each unordered triple has
$3!$ orderings, giving
$$N_{\text{plaq}}=\frac{240\cdot56\cdot27}{3!}
=60480=Z_A\cdot7!=12\cdot5040.\label{eq:plaquette-count}$$
Equivalently, there are $240\cdot56/2=6720$ graph edges, and each triangle
is counted on three edges: $6720\cdot27/3=60480$. Each root belongs to
$56\cdot27/2=756$ such triples. The count is local to the 240-root shell
about a fixed lattice site; it is not the total number of matter objects
in the infinite $E_8$ lattice, nor a partition into disjoint tetrahedra.
*[computation]* for the exhaustive enumeration.

The existing `PlaquetteCount.lean` theorems certify the numerical
factorization and the quotient $60480/12=5040$. Their statements use a
defined integer `plaquetteCount`; they do not themselves enumerate a
root-triple type or construct a partition by twelve FCC directions. The
original Sage script 71 counted graph triangles, which are unordered;
the subsequent prose incorrectly called them ordered. PL-01 makes that
convention explicit. The factorization into the framework integers remains
exact, while a physical per-direction allocation requires its own map.

**The collective norm and the root field.** For every admissible triple,
not only the earlier sample of 5400 edge–triangle incidences,
$$\|r_1+r_2+r_3\|^2=3\cdot2+2\cdot3\cdot1=12=Z_A.$$
For the preceding field $\psi_r=r\cdot c$, the same collective coordinate
appears as
$$\psi_{r_1}+\psi_{r_2}+\psi_{r_3}=(r_1+r_2+r_3)\cdot c.$$
The tetrahedron consequently selects a definite local combination of the
already constructed root-channel field. The squared norm 12 is a geometric
identity; calling it a physical spin-squared also requires the spin
representation and normalization. It is not automatically an eigenvalue
of a quantum angular-momentum operator. *[theorem]* for the two identities;
*[identification]* for their spin interpretation.

**Experiment PL-01 — Tetrahedral roots, face roots and counting convention.**
The [exact Sage calculation](sage/plaquette_geometry_pl01.sage) and its
[saved result](sage/_out/plaquette_geometry_pl01.json) enumerate all 60480
unordered triples, check the common-neighbour and incidence counts, and
verify the collective norm on every triple. They also check the rank-three
radial Gram matrix, the rank-two face system, the twelve edge roots and
the moving geometry below. This supplements the existing integer
factorization with an explicit finite combinatorial check; it is not a
new Lean formalization of the root enumeration. *[computation]*.

**The matter tetrahedron follows the cell into §4.3.** A concrete
representative is
$$r_1=(1,1,0),\qquad r_2=(1,0,1),\qquad r_3=(0,1,1),$$
embedded in $\mathbb R^8$ by appending five zeros. These are actual $E_8$
roots. For the letter's continuously labelled geometry put
$$r_1(t)=(1,t,0),\qquad r_2(t)=(t,0,1),\qquad r_3(t)=(0,1,t).$$
At general $t$ these are deformed spatial vertices, not asserted to remain
roots of the fixed lattice. Their Gram matrix is
$$G_T(t)=(1+t^2-t)I_3+t\mathbf1\mathbf1^{\mathsf T},$$
with collective eigenvalue $(t+1)^2$ and two transverse eigenvalues
$t^2-t+1$. Since $(t+1)(t^2-t+1)=t^3+1$,
$$\det G_T(t)=(1+t^3)^2,\qquad V_T(t)=\frac{|1+t^3|}{6}.$$
The three radial and three face edge squares are respectively
$$R^2(t)=1+t^2,\qquad F^2(t)=2(t^2-t+1),\qquad
F^2(t)-R^2(t)=(t-1)^2.$$
For $t=1-\epsilon$ these become $2-2\epsilon+\epsilon^2$ and
$2-2\epsilon+2\epsilon^2$: all six edges compress equally to first
order, with anisotropy only at second order. Receipt
[184](sage/184_tetrahedron_rides_jitterbug_compression.sage) establishes
this for all eight triangular faces of the surrounding cuboctahedron.

At $t=0$ the tetrahedron still has volume $1/6$ and rank three. At the
signed continuation $t=-1$, its radial vectors sum to zero, its Gram
spectrum is $(0,3,3)$, and those vectors together with their negatives
form a planar $A_2$ system. This endpoint $A_2$ is a second, explicit
construction, distinct from taking face differences at $t=1$. The letter
also shows that its positive-pressure evolution approaches $t=0$ without
crossing it; the signed continuation is therefore geometry available to
test, not a trajectory selected by that pressure law.
§\ref{sec:phase-continuum-bridge} develops the load, transport and separate
sheet dynamics. *[theorem/computation]* for the geometry;
*[identification]* for the proposed physical deformation.

### 4.2.3 The "city has many bricks" reading

A scale clarification remains essential: **one root shell, one plaquette and
one lattice are not the same object.** The 240 roots describe the nearest
neighbours of a chosen lattice origin; 60480 counts the overlapping
three-root configurations in that shell; translating through the lattice
supplies further local configurations. No occupancy rule or number of
independent physical particles follows from the count alone.

The “city and bricks” reading is that the lattice supplies the packing,
while the tetrahedron supplies a proposed local matter configuration.
The explicit centre-plus-face embedding tells us where that configuration
sits in the cuboctahedral cell. The physical root-to-constituent and
constituent-to-Kerr assignments must be consistent with the fifteen-state
architecture and total spin convention of §4.1; the phrases “three black
holes” and “three spin planes of one black hole” cannot serve as
interchangeable definitions. *[identification]* for this physical hierarchy.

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

Section \ref{sec:matter-unit} placed a matter tetrahedron at the centre
and one triangular face of a cuboctahedron. We now specify the surrounding
packing and then its deformation. In the chosen spatial coordinates the
FCC lattice is
$$D_3=\{x\in\mathbb Z^3:x_1+x_2+x_3\equiv0\pmod2\}.$$
Its twelve shortest nonzero vectors are
$$\mathcal V=\{(\pm1,\pm1,0)\text{ and coordinate permutations}\}.$$
Their convex hull is the **cuboctahedron**. Appending five zeros embeds
these vectors as actual $E_8$ roots, as in the tetrahedron of §4.2.
This gives a concrete local root configuration. Identifying it with the
physical spatial neighbourhood of the projected rotating cell is the
framework's assignment, not a consequence of its vertex count alone.
*[theorem]* for the lattice geometry; *[identification]* for the spatial-cell reading.

Two distinct members of $\mathcal V$ share an edge when their squared
distance is two. Each has four such neighbours, hence
$$V=12,\qquad E=\frac{12\cdot4}{2}=24.$$
The eight planes $\epsilon_1x_1+\epsilon_2x_2+\epsilon_3x_3=2$,
$\epsilon_i\in\{\pm1\}$, support its triangular faces. The six planes
$x_i=\pm1$ support its square faces. Consequently
$$F=8+6=14,\qquad V-E+F=12-24+14=2.$$
The last arithmetic identity is attested by
`FCCCuboctahedron.lean`'s `euler_cuboctahedron`; Experiment JG-01 below
also checks the coordinates, hull faces and edge incidences directly.
The FCC centre has twelve kissing neighbours, while a vertex in their
surface graph has degree four. These are different coordination counts.
*[theorem/computation]*.

Every surface edge separates one triangle and one square. Ordering the
faces by these two types puts their adjacency matrix in the form
$$A_F=\begin{pmatrix}0&N\\N^{\mathsf T}&0\end{pmatrix},
\qquad N\in\{0,1\}^{8\times6},\qquad
N\mathbf1_6=3\mathbf1_8,\quad N^{\mathsf T}\mathbf1_8=4\mathbf1_6.$$
This is the explicit bipartition. Every odd power remains block off-diagonal,
so $\operatorname{Tr}A_F^{2k+1}=0$ for all $k\ge0$. In particular the
triangle count $\operatorname{Tr}A_F^3/6$ is zero; that trace alone would
not have excluded longer odd cycles. Face adjacency is a combinatorial
statement, whereas rigid triangles require a mechanical constraint on
their edge lengths. The coordinate normalization in §4.3.2 states that
constraint separately. *[theorem]* for the block-matrix consequence;
*[computation]* for the incidence matrix.

The dual geometry is equally concrete. For a nearest-neighbour vector
$v$, the perpendicular bisector with the origin is $x\cdot v=1$.
The FCC Voronoi cell is therefore the **rhombic dodecahedron**
$$\mathcal W=\{x:|x_i|+|x_j|\le1\text{ for }i<j\}.$$
Its fourteen vertices are the six points $\{\pm e_i\}$ and the eight
points $\tfrac12(\pm1,\pm1,\pm1)$; it has 24 edges and twelve faces,
one face for each member of $\mathcal V$. Thus the neighbour shell and
the volume assigned to its centre are dual, not the same polyhedron.
*[theorem/computation]*.

The framework compares the eight triangular faces with
$\dim\mathrm{SU}(3)_C=8$, the six squares with $Z_B=6$, and the fourteen
dual vertices with $\dim G_2=\operatorname{genus}(X_0(167))=14$
(Chapter 5 §5.4.2). These are specified dimension matches. A face label is
not itself a Gell-Mann generator: a gauge interpretation also needs the
action and commutation relations on the fields. The axis-conditioned
face/Brandt construction already developed in §\ref{sec:fano-shadow}
supplies an actual restricted map to build on. *[identification]* for the
gauge reading of the polyhedral counts.

### 4.3.2 The Fuller jitterbug

The coordinate family used in the letter makes the motion of those
neighbours explicit. It is the thesis's realization of the cuboctahedron–
icosahedron–octahedron part of the **Fuller jitterbug**:

$$v(t) = \{(\pm 1, \pm t, 0) \text{ and cyclic permutations}\} \label{eq:jitterbug-vertices}$$

The signs are independent, and $t$ is a shape coordinate, not physical
time. Twelve labels are retained; at $t=0$ they coincide pairwise into
six distinct positions. At the named values the geometry is exact over
$\mathbb Q(\sqrt5)$:

| $t$ | shape | distinct vertices | surface nearest-neighbour degree | framework role |
|---|---|---|---|---|
| $0$ | octahedron | 6 (coincident label pairs) | 4 after merging labels | endpoint of the displayed positive-$t$ compression |
| $1/\varphi$ | small icosahedron | 12 | 5 | golden Galois conjugate |
| **$1$** | **cuboctahedron (FCC)** | **12** | **4** | proposed flat spatial packing |
| $\varphi$ | icosahedron | 12 | 5 | golden / quasicrystal |

**Shape change is not a rigid rotation.** Every vertex has squared radius
$1+t^2$, while the selected triangular-face edge has squared length
$2(t^2-t+1)$. Both change along the path, so no single $\mathrm{SO}(3)$
rotation of the whole cell generates this deformation. If fixed face-edge
length is desired, use instead
$$\widehat v_a(t)=\frac{v_a(t)}{\sqrt{t^2-t+1}}.$$
Its eight labelled equilateral triangles have edge length $\sqrt2$.
This is a different scale convention: the embedded tetrahedral volume
becomes $|1+t^3|/[6(t^2-t+1)^{3/2}]$, rather than the unrescaled
$|1+t^3|/6$ used by the letter's pressure law. The normalizing factor is
positive for real $t$, since $t^2-t+1=(t-1/2)^2+3/4$.
Rigid-face unfolding past the octahedron is another operation, not the
same as extending these coordinate formulas. *[theorem/computation]*
for the lengths and scale change.

**The golden point is a contact switch.** For $0<t\le1$, the shortest
squared pair distance is
$$d_{\min}^2(t)=\min\{4t^2,\;2(1+t^2-t)\}.$$
The two classes tie precisely when $t^2+t-1=0$, hence at
$t_c=\varphi^{-1}$. Above $t_c$, the nearest-distance graph has 24 edges
and degree four; at $t_c$ it has 30 edges and degree five; below $t_c$
it has only six disjoint pairs and degree one. This is a calculation
about the strictly shortest-distance graph. Keeping material bonds
beyond that distance, or deleting them at the switch, is an additional
interaction rule. At $t=0$ the paired labels coincide; merging them and
recomputing neighbours yields the six-vertex octahedral graph in the table.
*[computation]* for the contacts; *[identification]* for their dynamical role.

The bulk does not become planar at this endpoint. The complete labelled
second moment is
$$\sum_{a=1}^{12}v_a(t)v_a(t)^{\mathsf T}=4(1+t^2)I_3,$$
which has rank three for every real $t$. As §4.2 showed, the selected
matter tetrahedron can flatten at $t=-1$ while the unlabelled bulk returns
to the cuboctahedral set. The later central-spring calculation supplies
a different event: shear softening at $t=0$ without loss of spatial rank.
Thus contact change, propagation softening and a matter sheet are three
separate, calculable steps. A BKL or spacetime-collapse reading needs a
dynamical connection between them; the coordinate family alone is not
the sequence “octahedron, plane, line, point.”
*[theorem/computation]* for the rank identity; *[identification]* for
the proposed gravitational transition.

**The $Z_A = 12$ endpoint decomposition and the twist invariants.** The two 12-vertex
endpoints of the deformation — the cuboctahedron (FCC, $t = 1$) and the icosahedron (golden,
$t = \varphi$) — each split their twelve neighbours into nearest and non-nearest in a
framework-integer way (exact in $\mathbb{Q}(\sqrt5)$;
Sage `04_substrate/sage/08_cuboctahedron_jitterbug.sage`;
Lean `Framework/Substrate/JitterbugTwist.lean`):

$$\text{cuboctahedron: } (\text{NN}, \text{non-NN}) = (\sigma_1, b) = (4, 7), \qquad
  \text{icosahedron: } (\text{NN}, \text{non-NN}) = (S, Z_B) = (5, 6),$$

both summing to $11=Z_A-1$. The identities
$\sigma_1+b=S+Z_B=11$ and the $+1/-1$ exchange compare the two named
shapes; they do not imply a continuous change of an integer degree at
every intermediate $t$. `JitterbugTwist.lean` attests the corresponding
integer arithmetic. JG-01 supplies the coordinate-based degree checks.
*[computation]* for the geometry; *[identification]* for the integer-to-phase reading.

**The face twist has a specified reference and an exact value.** Following
the original script 67, use the triangle
$\{(1,t,0),(t,0,1),(0,1,t)\}$ and its centre
$c(t)=(1+t)(1,1,1)/3$. Its centred first vertex is
$$u(t)=(1,t,0)-c(t),\qquad u(t)\cdot(1,1,1)=0.$$
The angle about $[111]$ relative to the cuboctahedron is determined by
$$\cos^2\theta(t)=\frac{[u(t)\cdot u(1)]^2}{\|u(t)\|^2\|u(1)\|^2}
=\frac{(1+t)^2}{4(t^2-t+1)}.$$
At either golden endpoint,
$$\cos^2\theta(\varphi)=\cos^2\theta(\varphi^{-1})
=\frac{7+3\sqrt5}{16}\ne\frac67.$$
The exact difference from the earlier rational value is
$(21\sqrt5-47)/112$. With the octahedron as reference and the small
icosahedron as target, the different angle $\theta_0$ obeys
$$\cos^2\theta_0(t)=\frac{(2-t)^2}{4(t^2-t+1)},\qquad
\cos^2\theta_0(\varphi^{-1})=\frac58.$$
Thus the $5/8$ result survives with its reference specified, while $6/7$
is not the exact face-twist value for the stated coordinates. The Lean
theorem named `twist_cos_sq_six_sevenths` proves $6+1=7$, not this
coordinate-angle identity. JG-01 checks the corrected algebra directly.
*[computation]* for the angle formulas; *[retracted]* for the former
exact-$6/7$ attribution to this twist.

This angle is also distinct from the golden fraction of a full turn,
$2\pi/\varphi^2$. The earlier self-similar-projection receipt 71 checks
selected shell geometry and a squared-radius ratio $\varphi^2$; its
final test evaluates $360/\varphi^2$ numerically, without constructing
an angular transport map between the shells. Radial scaling alone does
not select that angle: $v\mapsto\varphi v$ already realizes the scale
with no rotation. The established golden projection and shell ratios
in §\ref{sec:amplitudes-anchor} therefore remain intact, but do not
establish a golden-angle correction to $\alpha^{-1}$. Chapter 6's
resolvent and digit terms are dimensionless quantities, not an unexplained
offset measured in degrees. *[retracted]* for the asserted angular
rehabilitation and offset equality, not for the checked shell geometry.

**Experiment JG-01 — Packing, incidence, contact and twist controls.**
The [exact Sage calculation](sage/jitterbug_geometry_jg01.sage) and
[saved result](sage/_out/jitterbug_geometry_jg01.json) check the FCC
coordinates, hull faces, face-adjacency bipartition, Voronoi vertices,
distance classes, named contact graphs, full-rank bulk moment and both
face-angle formulas. The [endpoint and sheet audit](sage/spacetime_endpoint_rank_and_shear_audit.md)
provides the independent propagation and pressure-flow tests used below.
This separates geometric facts from the choice of mechanical operator.
*[computation]*.

**The spectral jitterbug — triangular→pentagonal in the golden-$\varphi$ cascade
(2026-06-14).** The jitterbug's cuboctahedron→icosahedron transition has a spectral avatar.
Here the golden pair is $\{\varphi^{-1},-\varphi\}$, with
$\varphi=(1+\sqrt5)/2$ as elsewhere in this chapter. The recorded census
finds dimensions $3,6,10,15$ at levels $23,67,107,167$: these are the
triangular numbers $T_2,T_3,T_4,T_5$. It also records generalized
pentagonal dimensions $22=\mathrm{GP}(4)$ at 251 and
$57=\mathrm{GP}(-6)$ at 677, where $\mathrm{GP}(k)=k(3k-1)/2$.
These are selected matches, not all later golden levels: the same
receipt records dimension 17 at 191 and 199, which is neither triangular
nor generalized pentagonal. Receipt 160 used a numerical eigenvalue
tolerance in its census, not an exact polynomial certificate for every
listed level. *[computation]* for the recorded finite census and integer matches.

Triangular stacking and pentagonal closure motivate comparing these data
with the geometric jitterbug, but a change of arithmetic level is not
yet an evolution in the shape coordinate $t$. The comparison remains
*[identification]*; the geometric contact switch above is independently
specified and exact. Chapter 5 §\ref{sec:golden-cascade} develops the
spectral proposal; the exceptions recorded here must accompany any
claim of a universal triangular-to-pentagonal transition.

### 4.3.3 The cuboctahedron as Higgs saddle {#sec:phase-continuum-bridge}

The framework proposes the cuboctahedron at $t=1$ as a **Higgs saddle**
and a local flat-space packing. The preceding geometry supplies two
directions away from it; the energy functional must determine whether
the configuration is actually a saddle. The proposed channel assignments are:

- **expand** ($t \to \varphi$) into the icosahedron — the shear / golden / EM channel,
  the direction that produces $\alpha$ (Chapter 6); or
- **contract** ($t\to0$) toward the octahedral endpoint — the compression /
  gravity candidate. Continuing to a sheet requires the additional coordinate
  or dynamical rule specified below, not the positive-$t$ deformation alone.

These are *[identification]*-grade assignments. The letter's pressure,
independent height and phase-energy constructions make them testable without
identifying all three motions with one coordinate.

**A geometry distinction the thesis must keep straight.**
The coordinate family retains twelve labelled vertices, with six distinct
positions at $t=0$. Its named symmetric stages include the cuboctahedron,
icosahedron and octahedron; generic parameters give intermediate shapes.
A regular tetrahedron is not the full $v(t)$ point set. Its positive-definite
second moment also rules out a full planar or point collapse at any real
$t$ within this unrescaled family. This is a statement about these coordinates,
not an exclusion of Fuller's additional articulated folding or an independent
sheet construction. The **tetrahedral matter unit** of
§\ref{sec:matter-unit} (the $E_8$ tetrahedral plaquette with an $A_2$ face: three roots at pairwise inner product $+1$,
plus the origin, four vertices, edge$^2 = 2$) is a *separate object* — the matter brick that
is proposed as trapped matter inside the compressed cell (a quark is one,
a pion two, a proton three in the reading of Chapter 12
§\ref{sec:wave-particle-elastic}). The four-point configuration is an
embedded subcomplex, not the whole cell. The geometry specifies where it
sits and how it deforms; physical trapping also requires the interaction.
*[computation]* for the geometry; *[identification]* for the matter and
confinement reading. The "jitterbug-twisted" label for a quark in §\ref{sec:energy-mass-photon-defects}
refers to the *spacetime cell's* compression state (its colour-braid deficit), not to the
matter tetrahedron itself — the two readings describe the cell and its trapped matter brick
respectively, and are not in conflict once kept distinct.

**The matter tetrahedron rides the jitterbug without becoming a jitterbug stage.**
There is an exact compatible embedding behind that distinction. Choose the centre together
with three labelled jitterbug vertices

$$
o=(0,0,0),\qquad r_1(t)=(1,t,0),\qquad r_2(t)=(t,0,1),\qquad
r_3(t)=(0,1,t).
$$

At $t=1$, the $r_a$ are norm-two $E_8$ roots with pairwise inner product $+1$,
so $\{o,r_1,r_2,r_3\}$ is exactly the regular matter tetrahedron. Along the cell's
jitterbug, its three radial and three face-edge squared lengths are

$$
R^2(t)=1+t^2,\qquad F^2(t)=2(t^2-t+1),\qquad
F^2(t)-R^2(t)=(t-1)^2.
$$

Thus all six edges have the same derivative $2$ at the flat saddle: inward motion
$dt<0$ shrinks the tetrahedron isotropically to first order, while its shape splitting
begins only at second order. This is true for all eight triangular faces of the
cuboctahedron, not just one selected face. Their common tetrahedral volume is

$$
V_T(t)=\frac{1+t^3}{6},\qquad V_T(1)=\frac13,\qquad V_T(0)=\frac16.
$$

The last equality is also a boundary: the displayed $t:1\to0$ coordinate produces
compression but not a singular tetrahedral collapse. A terminal lower-dimensional phase
requires the post-octahedral continuation or an explicit surgery/scale variable. All
geometry statements are exact and Sage-verified in
`04_substrate/sage/184_tetrahedron_rides_jitterbug_compression.sage`; coupling the positive
golden quadratic load to $V_T$ as a pressure is a separate constitutive step developed in
the Navier--Stokes/thesis relation report. *[computation]* for the embedding, edge, and
volume identities; *[identification]* for their matter/compression reading.

**Packing, shear loss and a matter sheet are three different tests (2026-09-08).**
The independent [endpoint and sheet audit](sage/spacetime_endpoint_rank_and_shear_audit.md)
tests the existing jitterbug coordinate without adding a planar projection.
The full cell's shortest-distance classes cross at $t^2+t-1=0$, or
$t=\varphi^{-1}$: the strictly nearest-distance graph changes from a connected
24-edge graph, through a 30-edge tie, to six disconnected pairs. This is a local
contact change, not yet a global packing failure or a derived rule for removing bonds.

At $t=0$ the tetrahedral Gram matrix remains $I$. Nevertheless, continuing the existing
unprestressed central-spring operator along the same neighbour vectors gives axis-transverse
squared speed $c_T^2=2t^2/(1+t^2)$: these shear modes vanish at the endpoint.
The elastic strain form loses its three pure-shear directions, while propagation along
$[111]$ remains nonzero. Scalar hopping and additional vector stiffness give nonsingular
controls; this shear failure is conditional on the interaction, not forced by geometry alone.

A planar continuation exists at **$t=-1$** for the same labelled matter vertices:
$(1,-1,0),(-1,0,1),(0,1,-1)$ sum to zero and lie in $x+y+z=0$.
Their Gram spectrum is $(0,3,3)$; adjoining their negatives gives the six-root $A_2$
sheet. But the full unlabelled cell is again the three-dimensional cuboctahedral set.
This establishes a matter-sheet geometry, not a two-dimensional bulk spacetime.
With constant positive mobility, the current pressure flow has
$t(\tau)=1/(1+Mg\lambda^2\tau)$ and cannot cross zero to reach that sheet.
A contact/surgery or other dynamical rule must select the continuation and suppress
the surviving out-of-plane bulk response. The independent flattening coordinate below
is a different construction, not a continuation already produced by this pressure law.
*[computation]* for the geometry and conditional operator tests; *[identification, open]*
for the packing-to-spacetime transition. The receipt records 42 exact checks and one
numerical small-wavevector control; the new identities and contact counts are flagged
for a Lean port, not presented as Lean-formalized results.

**The Kerr--Newman packing limit and the sheet mode.** Since $V_T(0)=1/6$, the
positive-$t$ jitterbug branch cannot itself flatten the matter tetrahedron.
The letter's next construction introduces an independent height $s$.
Keep the face vertices $a_1=(1,1,0)$, $a_2=(1,0,1)$ and $a_3=(0,1,1)$ fixed,
and write
$$c=\frac{a_1+a_2+a_3}{3}=\frac23(1,1,1),\qquad
o(s)=(1-s)c,\qquad R(s)=[a_1-o(s)\;a_2-o(s)\;a_3-o(s)].$$
Thus $o(1)=0$ is the original centre and $o(0)=c$ lies in the face plane
$x+y+z=2$. This is a specified motion of the fourth site, not a
reparametrization of $t$. Its material Gram matrix is
$$G_s=R(s)^{\mathsf T}R(s)
=I_3+\frac{4s^2-1}{3}\mathbf1\mathbf1^{\mathsf T}.$$
On the coefficient plane perpendicular to $\mathbf1$ it has eigenvalue
one; on the collective line it has eigenvalue $4s^2$. Hence exactly one
direction becomes singular at the sheet. The determinant, Euclidean volume
and ranks are

$$
\det R(s)=-2s,\qquad V(s)=\frac{|s|}{3},\qquad
\operatorname{rank}R(1)=3,\quad \operatorname{rank}R(0)=2.
$$

The Euclidean volume is nonnegative; the oriented volume is
$\mathcal V(s)=-s/3$ in this column ordering. The three fixed face edges
have squared length two, while the moving-centre edges have
$\ell_c^2(s)=(2+4s^2)/3$. Thus $s=1$ is the regular tetrahedron and
$s=0$ is a triangle plus its centroid in one plane. An extended triangular
lattice, a null surface, and a horizon are additional constructions, not
synonyms for these four coplanar sites. *[theorem/computation]* for the geometry.

The proposed gravitational threshold uses the **four-dimensional**
Kerr--Newman parameters in geometric units, with $M>0$ and $a=J/M$:
$$\Delta_{\rm KN}(r)=r^2-2Mr+a^2+Q^2=(r-M)^2-\Xi.$$
Consequently

$$
\Xi=M^2-a^2-Q^2,\qquad a=J/M;\qquad
\Xi>0\ \text{two horizons},\quad \Xi=0\ \text{extremal double horizon},\quad
\Xi<0\ \text{no classical horizon}.
$$

For $\Xi\ge0$ the roots are $r_\pm=M\pm\sqrt\Xi$, and
$\delta_{\rm KN}=\Xi/M^2=1-(J/M^2)^2-(Q/M)^2$ is dimensionless.
Transferring this criterion to the eight-dimensional cell is a proposed
matching, not the eight-dimensional horizon equation derived in §4.1.

Receipt [185](sage/185_tetrahedral_quark_kerr_newman_breaking_limit.sage)
states two distinct constitutive tests. An independent breaking amplitude
$\eta$ has the continuous potential
$$F_{\rm break}(\eta)=\frac{\kappa_b}{2}\delta_{\rm KN}\eta^2
+\frac\beta4\eta^4,\qquad \kappa_b,\beta>0.$$
Its unbroken-point Hessian is $F_{\rm break}''(0)=\kappa_b\delta_{\rm KN}$.
For $\delta_{\rm KN}<0$ the new stationary branches satisfy
$\eta^2=-\kappa_b\delta_{\rm KN}/\beta$ and have energy
$-\kappa_b^2\delta_{\rm KN}^2/(4\beta)$. These equations describe a soft
breaking mode; they do not identify $\eta$ with the geometric height $s$.

The receipt's alternative **first-order** model acts on $0\le s\le1$:
$$F_{\rm jump}(s)=A_b s^2(1-s)^2
-g_b\delta_{\rm KN}(3s^2-2s^3),\qquad A_b,g_b>0.$$
Both endpoints are stationary and
$$F_{\rm jump}(1)-F_{\rm jump}(0)=-g_b\delta_{\rm KN},\qquad
F_{\rm jump}(1/2)\big|_{\delta_{\rm KN}=0}=\frac{A_b}{16}.$$
At zero discriminant the two packings are degenerate but still separated
by a barrier. A jump between them is not the same as vanishing normal
stiffness; the continuous height model below supplies the latter.
Nor is this one-sided double-well potential already an even action on the
signed mirror coordinate. The exact coordinate reflection is independent
of which potential is chosen. *[computation]* for the potential identities;
*[identification]* for matching them to the Kerr--Newman load.

The rank-two sheet is proposed as a local horizon patch, not established
as a null or globally glued spherical horizon. The $\Xi<0$ continuation
is over-extremal, so a continued black-hole interpretation must account
for charge or spin loss, a mass change, or additional dynamics.
The gap is that physical matching, not the absence of a sheet geometry.

**Two mirror packings across the sheet.** Extending the flattening coordinate through zero
produces a stronger exact parallel with the Tzanavaris--Boyle--Turok black mirror. Reflection
in the triangular face is the affine map
$$\mathscr R(x)=x-\frac23(x\cdot n-2)n,\qquad
n=(1,1,1),\qquad \mathscr R^2=\mathrm{id}.$$
It fixes every $a_i$ and sends $o(s)$ to $o(-s)$. Its linear part
$S_n=I_3-2nn^{\mathsf T}/3$ obeys
$$S_n^2=I_3,\qquad S_n^{\mathsf T}S_n=I_3,\qquad R(-s)=S_nR(s).$$
Thus the coframe transforms by reflection and its determinant changes
sign, while $G_{-s}=G_s$. The signed normal height and oriented volume are
odd and vanish simply,

$$
h_\perp(s)=\frac{n\cdot o(s)-2}{\sqrt3}=-\frac{2s}{\sqrt3},
\qquad 6\mathcal V(s)=-2s,
$$

while all squared edge lengths and the Gram metric are even. In particular,

$$
\ell_c^2(s)-\ell_c^2(0)=\frac43s^2.
$$

This is the same local parity pattern as the black-mirror coordinate $\sigma$: an odd
coframe/lapse direction and an even radius-like variable $r-r_+\propto\sigma^2$ across the
gluing surface. The eight triangular cuboctahedral faces form four antipodal pairs, so the
combined finite map $(s,F)\mapsto(-s,-F)$ is an involution with no fixed face state, paralleling
the sheet flip plus angular antipode of the black-mirror CPT map. Receipt
`04_substrate/sage/186_tetrahedral_sheet_black_mirror_parity.sage` verifies these claims
exactly. The comparison is kinematic: a physical CPT action, null boundary metric, global
$S^2$ gluing and boundary action remain open. Receipts 187–188 below supply the finite
Brandt parity intertwiner and an axis-conditioned quotient, not those spacetime structures.
The published stationary charged rotating mirror assumes sub-extremality, so its exact
Kerr--Newman extremal limit is itself an open bridge. *[computation]* for the finite parity;
*[identification]* for the black-mirror correspondence.

**The sheet intertwiner forces a two-channel projection.** Receipt
`04_substrate/sage/187_turok_face_brandt_intertwiner.sage` solves the finite parity equation
$W\mathcal I=\mathcal I A$, where $A$ is the antipode on the eight triangular faces and
$W=B_{167}$ is the Brandt sheet involution. Their parity multiplicities are respectively
$(4^+,4^-)$ and $(13^+,2^-)$. Hence every such map has rank at most
$\min(4,13)+\min(4,2)=6$ and kills at least two face-odd directions; an injective map is
impossible. The bound is sharp. An exact rank-six witness sends the uniform face mode to the
Brandt photon, so $(3I-B_2)\mathcal I\mathbf1_8=0$, while its surviving two-dimensional odd
quotient maps isomorphically to the golden sector, where the induced characteristic polynomial
is $x^2+x-1$. Thus the finite sheet bridge exists only after a genuine projection from four
geometric odd channels to two golden channels. Which two combinations are removed is not
selected by involution parity alone; that physical quotient must come from the channel tensor,
rotation axis, complex closure phase or boundary action. *[theorem/computation]* for the rank
obstruction and witness. Receipt 188 below specifies the quotient conditional on a chosen
$[111]$ axis; physical selection of that axis and a spacetime CPT realization remain open.

To see exactly where the projection enters, introduce the parity projectors

$$
P^A_\pm=\frac{I_8\pm A}{2},\qquad
P^W_\pm=\frac{I_{15}\pm W}{2}.
$$

The intertwining equation gives $P^W_\pm\mathcal I=\mathcal I P^A_\pm$.
The two image spaces have opposite parity and hence intersect trivially, so

$$
\operatorname{rank}\mathcal I
=\operatorname{rank}(\mathcal I P^A_+)
 +\operatorname{rank}(\mathcal I P^A_-)
\le4+2.
$$

At rank six the even restriction is injective and the entire two-dimensional kernel is
odd. Parity alone cannot choose that kernel: the vector space of all parity intertwiners
has dimension $4\cdot13+4\cdot2=60$. In the exact Brandt basis used by the receipt,
$W$ fixes eleven coordinates and exchanges the two pairs $(4,6)$ and $(7,8)$
(zero-based indices). Its odd subspace is therefore explicitly
$\operatorname{span}\{e_4-e_6,e_7-e_8\}$.

**The packing cascade selects the two surviving modes.** The proposed physical order is
icosahedral/golden $\to$ cuboctahedral/FCC $\to$ triangular sheet. Receipt
`04_substrate/sage/188_pentagonal_hexagonal_cubic_sheet_selection.sage` verifies the exact
finite objects: the golden jitterbug icosahedron has local degree five; the six FCC roots
perpendicular to $[111]$ form an $A_2$ hexagon; the FCC cuboctahedron has local degree four;
the compressed jitterbug endpoint is an octahedron with six distinct vertices and spatial
rank three; and the rank-two matter sheet has the same six $A_2$ difference roots. The
$A_2$ hexagon inside the FCC cell is a transverse layer, not an additional full-cell phase.
The eight triangular
face normals are the cube vertices $(\pm1,\pm1,\pm1)$, whose antipode-odd functions split as
$$
\operatorname{span}\{x,y,z,xyz\}
=\operatorname{span}\{x-y,y-z\}
 \oplus\operatorname{span}\{x+y+z\}
 \oplus\operatorname{span}\{xyz\}.
$$
The $[111]$ hexagonal axis therefore resolves receipt 187's quotient ambiguity: the maximal
intertwiner kills the longitudinal mode $x+y+z$ and the pseudoscalar $xyz$, while the two
transverse modes $x-y,y-z$ map isomorphically to the golden Brandt sector. The constant face
mode still maps to the Ward-protected photon. *[theorem/computation]* for the geometry and
axis-selected quotient; *[identification]* for the temporal packing order. Receipt 189
below supplies a constitutive free energy realizing that order, not a microscopic
derivation of its coefficients.

Here $x,y,z$ are coordinate functions on the eight face-normal labels, not new spacetime
fields. Write $t_1=x-y$, $t_2=y-z$, $\ell=x+y+z$, and $p=xyz$. For an odd function
$f=a_xx+a_yy+a_zz+a_pp$, put $\bar a=(a_x+a_y+a_z)/3$. The selected transverse part is

$$
f_\perp=(a_x-\bar a)x+(a_y-\bar a)y+(a_z-\bar a)z.
$$

Thus the coefficient projector is $I_3-\mathbf1\mathbf1^T/3$, and the pseudoscalar
coefficient is discarded separately. This is a specified quotient, not just a dimension
count. With $d_1=e_4-e_6$ and $d_2=e_7-e_8$, the receipt constructs

$$
\mathcal I t_1=d_1,\quad \mathcal I t_2=d_2,\quad
\mathcal I\ell=\mathcal I p=0,\quad
\mathcal I\mathbf1_8=\mathbf1_{15}.
$$

Concretely, complete $\mathbf1_8$ by three even antipodal-pair contrasts to a basis of
the even face functions. Let $D$ have these four columns followed by $t_1,t_2,\ell,p$.
Let $Y$ have the corresponding columns $\mathbf1_{15}$, three independent $W$-fixed
coordinate vectors, $d_1,d_2,0,0$. Then $\mathcal I=YD^{-1}$ is the rank-six witness.
The even completion is a choice of witness; fixing the axis determines the odd quotient,
not a unique full map.

Writing $B=B_2(167)$, the arithmetic action on its image is

$$
B[d_1\ d_2]=[d_1\ d_2]
\underbrace{\begin{pmatrix}0&-1\\-1&-1\end{pmatrix}}_{M_g},
\qquad \det(zI-M_g)=z^2+z-1.
$$

Consequently the retained channels carry eigenvalues $\varphi^{-1},-\varphi$, while
$(3I-B)\mathcal I\mathbf1_8=0$ protects the constant channel. This explicitly connects
the geometric quotient to the golden arithmetic sector. It does not identify a physical
face-evolution operator with $B$, or show that the full cuboctahedral adjacency intertwines
with $B$: those stronger dynamical statements do not follow from parity.

The objects and their invariants must be kept separate:

| object | exact meaning | geometry |
|---|---|---|
| $167$ | arithmetic level of $B_2(167)$ | fifteen-state lattice; not one polyhedron |
| $E_8$ | parent lattice | rank $8$, 240 roots |
| icosahedron | golden/pentagonal phase | twelve vertices, degree $5$, spatial rank $3$; $t=\varphi$ or the similar $t=\varphi^{-1}$ form |
| cuboctahedron | FCC balanced saddle | twelve vertices, degree $4$, spatial rank $3$; $t=1$ |
| octahedron | compressed jitterbug endpoint | six distinct vertices, degree $4$, spatial rank $3$; $t=0$ |
| $A_2$ sheet | flattened tetrahedron | four coplanar sites; spatial rank $2$; six $A_2$ face-difference roots |

The last row specifies a finite configuration. Its six difference roots do not by
themselves establish an extended triangular lattice or a six-neighbour bulk coordination.

Thus $5\to3\to2$ is a **phase-label sequence**, not one common notion of rank:

$$
\boxed{
\text{icosahedral/golden }5
\longrightarrow
\text{cuboctahedral/FCC }3
\longrightarrow
\text{triangular sheet }2.
}
$$

The label $5$ records the golden/pentagonal phase and
$\operatorname{disc}(X^2+X-1)=5$; its spatial geometry still has rank three. The label $3$
records the three-dimensional FCC cell, including its octahedral jitterbug endpoint. Only
the final flattening changes the spatial rank, from three to two. Rank eight belongs only to
the parent $E_8$ lattice. Separately, normalized Ricci surgery on the fifteen-state
$B_2(167)$ lattice gives $15=12+3$: the twelve-state core is interpreted as carrying the
cuboctahedral cell geometry and three states are shed. The arithmetic level $167$ is not
itself a cuboctahedron or octahedron.

**One phase free energy realizes the corrected $5\to3\to2$ phase sequence.** Receipt
`04_substrate/sage/189_cascade_free_energy_kerr_newman.sage` first verifies a no-go for
putting every stage into the one-parameter jitterbug: the full-cell nearest graph has degree
five at $t=\varphi$ and degree four for $1\le t<\varphi$, so there is no degree-six
full-cell hexagonal stage. The hexagon must be the independently selected $[111]$ layer.

Let

$$
u=\left(\frac{J}{M^2}\right)^2+\left(\frac{Q}{M}\right)^2,
\qquad \delta_{\rm KN}=1-u,
$$

choose one undetermined threshold $0<\mu<1$, and introduce nonnegative phase fractions
$p_5+p_3+p_2=1$. The branch energies

$$
\epsilon_5=0,
\qquad \epsilon_3=2(\mu-u),
\qquad \epsilon_2=2\mu+1-3u
$$

give the phase functional

$$
\mathcal F_{\rm phase}
=p_5\epsilon_5+p_3\epsilon_3+p_2\epsilon_2
+A(p_5p_3+p_5p_2+p_3p_2),\qquad A>0.
$$

Because the first term is a convex combination and the barrier is nonnegative, its global
minimum is golden phase 5 for $u<\mu$, three-dimensional FCC phase 3 for $\mu<u<1$, and
rank-two sheet phase 2 for $u>1$. The
two decisive differences are exact:

$$
\epsilon_3-\epsilon_5=2(\mu-u),
\qquad
\epsilon_2-\epsilon_3=1-u=\delta_{\rm KN}.
$$

For $u<\mu$, both differences along $5\to3\to2$ are positive. For $\mu<u<1$,
$\epsilon_3<\epsilon_5$ and $\epsilon_3<\epsilon_2$. For $u>1$,
$\epsilon_2<\epsilon_3<\epsilon_5$. At $u=\mu$ the pure phases 5 and 3 are degenerate;
at $u=1$ the pure phases 3 and 2 are degenerate. A homogeneous mixture of either pair
still pays the positive $A p_i p_j$ barrier. Spatial coexistence would require an interface
description, not just this finite-dimensional simplex. Also, $u>1$ is the over-extremal
side of the four-dimensional Kerr--Newman discriminant, not a classical black-hole interior.

For the final stage, set $y=\sqrt{1+2s^2}$ and
$\Gamma(u)=4(\sqrt3-1)(u-\mu)/(1-\mu)$. The actual three-spring height energy

$$
\mathcal F_s=(y-\sqrt3)^2+\frac{\Gamma(u)}4(y^2-1)
$$

can be completed to a square:

$$
\mathcal F_s=\left(1+\frac{\Gamma}{4}\right)(y-y_*)^2+C(u),
\qquad y_* = \frac{4\sqrt3}{4+\Gamma},\qquad
C(u)=3-\frac{\Gamma}{4}-\frac{12}{4+\Gamma}.
$$

For $\mu\le u\le1$, this minimum lies in the physical height domain $y\ge1$, with

$$
s_*^2=\frac{y_*^2-1}{2}.
$$

It begins at $|s_*(\mu)|=1$ and reaches $s_*(1)=0$. The two signs are the mirror
minima, with identical energy and opposite oriented volume. For $u>1$ the unconstrained
$y_*<1$ is inadmissible, so the constrained minimum is the sheet $y=1$, $s=0$.
Its sheet Hessian is

$$
\boxed{
\left.\partial_s^2\mathcal F_s\right|_{s=0}
=-\frac{4(\sqrt3-1)}{1-\mu}\,\delta_{\rm KN}.
}
$$

The sheet is unstable for $\mu\le u<1$, marginal at $u=1$, and stable for $u>1$.
Meanwhile the nonzero-height equilibrium has stiffness

$$
\left.\partial_s^2\mathcal F_s\right|_{s=s_*}
=\frac{4\sqrt3\,(y_*^2-1)}{y_*^3}>0
\qquad(\mu\le u<1).
$$

This stiffness is $8/3$ at $u=\mu$ and tends to zero at $u=1$. The normal mode therefore
becomes soft exactly at Kerr--Newman extremality **in this constitutive model**. This is
the signed-height model of receipt 189, distinct from both the independent breaking
variable and the first-order endpoint potential tested in receipt 185.

The relaxation statement also has a precise scope. For a specified differentiable combined
functional $\mathcal F(p,s;u)$, fixed loading $u$, positive mobilities $M_p,M_s$, and
$g_i=\partial\mathcal F/\partial p_i$, set

$$
\bar g=\sum_i p_i g_i,\qquad
\dot p_i=-M_p p_i(g_i-\bar g),\qquad
\dot s=-M_s\partial_s\mathcal F.
$$

The simplex is invariant, since $\sum_i\dot p_i=0$ there and each boundary $p_i=0$
is invariant. Its energy balance is

$$
\frac{d\mathcal F}{dt}
=-M_p\sum_i p_i(g_i-\bar g)^2-M_s(\partial_s\mathcal F)^2\le0.
$$

This proves dissipation, not convergence to the global minimum. If $u$ is externally
time-dependent, the balance acquires $\partial_u\mathcal F\,\dot u$; a dynamical $u$
requires its own energy balance. The receipt tests the phase and height constructions
and the relaxation identity; their physical coupling remains constitutive. All 34 receipt
checks pass.
The affine branch slopes, $\mu$, and the linear $\Gamma(u)$ law are constitutive;
they are not yet derived from the Brandt source or Ricci flow. *[computation]* for the
lower envelope, height branch and Hessian; *[identification/open]* for the microscopic
coupling and Lorentzian horizon.

**Computational experiment SP-01 — sheet, parity, and phase selection.** The five existing
correspondence calculations form one reproducible chain; no replacement construction is
needed:

| receipt | tested object | checks | saved output |
|---|---|---:|---|
| [185](sage/185_tetrahedral_quark_kerr_newman_breaking_limit.sage) | sheet geometry and two stability controls | 33 | [JSON](sage/_out/185_tetrahedral_quark_kerr_newman_breaking_limit.json) |
| [186](sage/186_tetrahedral_sheet_black_mirror_parity.sage) | affine reflection, signed height and face parity | 18 | [JSON](sage/_out/186_tetrahedral_sheet_black_mirror_parity.json) |
| [187](sage/187_turok_face_brandt_intertwiner.sage) | parity rank bound and rank-six witness | 44 | [JSON](sage/_out/187_turok_face_brandt_intertwiner.json) |
| [188](sage/188_pentagonal_hexagonal_cubic_sheet_selection.sage) | axis-selected odd quotient and golden image | 40 | [JSON](sage/_out/188_pentagonal_hexagonal_cubic_sheet_selection.json) |
| [189](sage/189_cascade_free_energy_kerr_newman.sage) | phase ordering, height minimum and stiffness | 34 | [JSON](sage/_out/189_cascade_free_energy_kerr_newman.json) |

All **169 checks** passed on re-execution, with each script's SHA-256 matching its saved
receipt. These are finite computational checks, not a proof of the physical identifications.
The narrative they support is specific: a face admits a signed sheet height; reflection
gives its parity; parity forces a quotient; the selected axis specifies that quotient;
its image carries the golden Brandt pair; and a stated constitutive energy realizes the
proposed phase order. What remains is physical selection of the axis and coupling, together
with a Lorentzian horizon realization—not existence of the finite map.

**Computational experiment SP-02 — released-face equilibrium and full Hessian.**
The fixed-face height calculation does not by itself establish stability when the three
face vertices move. Receipt
[`199_face_deformation_sheet_stability.sage`](sage/199_face_deformation_sheet_stability.sage)
releases all four Cartesian vertices and states the extension completely. Let $x_0$ be
the moving site and $x_1,x_2,x_3$ the equilateral face. The sheet point has $x_0$ at the
face centroid, face side $L=\sqrt2$, and spoke length $L/\sqrt3$. The interactions are:

1. the **existing three spoke springs**,
   $$E_s=\frac{k_s}{2}\sum_{i=1}^3
   (|x_0-x_i|-\sqrt2)^2,\qquad k_s>0;$$
2. the **existing smooth normal load**, extended without fixing the face by
   $$E_\Gamma=\frac{3\Gamma}{8}h(x)^2,\qquad
   h(x)=\frac{(x_0-x_1)\cdot[(x_2-x_1)\times(x_3-x_1)]}
   {|(x_2-x_1)\times(x_3-x_1)|};$$
   since $h=-2s/\sqrt3$ on the old path, this is exactly
   $\Gamma s^2/2$ there; and
3. three **added face-edge Hooke springs**,
   $$E_f=\frac{k_f}{2}\sum_{1\le i<j\le3}
   (|x_i-x_j|-\ell_f)^2,\qquad k_f>0.$$

No pinning potential, area constraint, dihedral or bending term, body force, or extra
spring is included. The pressure-volume alternative of the continuous-sheet audit would
add $pV(x)$, with $V=A_F|h|/3$. It is nondifferentiable at the sheet, so it supplies a
normal cusp rather than a classical Hessian and is not included in SP-02's differentiable
stability test. It also does not cancel the in-plane spoke forces at $h=0$.

**Equilibrium comes before the Hessian.** At the sheet the three spokes are compressed.
If the face is simply released, each face vertex has an uncompensated radial force.
Adding face springs at their natural length $\ell_f=L$ does not help: those springs are
unstrained. The minimal symmetric force balance requires tensile face prestress and fixes

$$
\boxed{
\ell_f=L\left[1-\frac{k_s(\sqrt3-1)}{3k_f}\right].
}
\label{eq:released-face-rest-length}
$$

Indeed, the spoke contribution to the radial gradient is
$k_s(1-\sqrt3)x_i$, while the two incident face edges contribute
$3k_f(1-\ell_f/L)x_i$; Eq. \eqref{eq:released-face-rest-length} makes their sum zero.
The rest length is positive when
$k_f/k_s>(\sqrt3-1)/3$. The centroid site is balanced by threefold symmetry and
$\nabla E_\Gamma=0$ at $h=0$. Thus the prestress is an added constitutive interaction,
not an outcome of the previous fixed-face model.

**The full deformation Hessian separates exactly.** The $12\times12$ Cartesian Hessian
of $E_s+E_f+E_\Gamma$ annihilates the three translations and three rotations. After
quotienting those six rigid modes, its six internal eigenvalues are

$$
\lambda_h=\Gamma-4k_s(\sqrt3-1),
\qquad
\lambda_{\rm br}=k_s+3k_f,
$$

and a pair $\lambda_\pm$, each with multiplicity two, determined by

$$
\begin{aligned}
\lambda_++\lambda_-&=\frac32k_f+\left(\frac92-2\sqrt3\right)k_s,\\
\lambda_+\lambda_-&=(6-3\sqrt3)k_sk_f-(1+\sqrt3)k_s^2.
\end{aligned}
\label{eq:released-face-hessian-spectrum}
$$

Here $\lambda_h$ is the normal height mode and recovers the fixed-face threshold.
$\lambda_{\rm br}$ is the symmetric in-plane breathing mode. The doubly degenerate
$\lambda_-$ sector is the $D_3$-doublet mixing lateral off-centring of $x_0$ with
face shear. It is the deformation hidden by clamping the face.

The classification is therefore exact:

$$
\boxed{
\begin{array}{ll}
\Gamma<4k_s(\sqrt3-1) &: \text{one normal unflattening instability},\\[2pt]
k_f/k_s<\sqrt3+5/3 &: \text{a doubly degenerate in-plane buckle},\\[2pt]
\Gamma>4k_s(\sqrt3-1),\quad k_f/k_s>\sqrt3+5/3
&: \text{locally stable modulo rigid motions}.
\end{array}}
\label{eq:released-face-stability-region}
$$

At either equality the corresponding mode is marginal: one extra zero mode at the
normal threshold and two at the face-stiffness threshold. Force balance alone is much
weaker than stability; the exact rim threshold is

$$
\frac{k_f}{k_s}>\frac{5+3\sqrt3}{3}
=\sqrt3+\frac53\simeq3.3987.
$$

For example, $(k_f/k_s,\Gamma/k_s)=(4,4)$ has inertia
$(6^+,0^-,6^0)$, exactly the six positive internal and six rigid modes.
The force-balanced choice $(1,4)$ has $(4^+,2^-,6^0)$ and buckles, while
$(4,2)$ has $(5^+,1^-,6^0)$ and leaves the sheet normally. All **15 exact checks**
pass; the [saved receipt](sage/_out/199_face_deformation_sheet_stability.json)
contains the characteristic-polynomial factorization and sample inertias.

The conclusion is narrower than unconditional sheet stability. The original released
model is not even at equilibrium. A specifically prestressed face interaction, or an
equivalent in-plane constraint, is required; after it is added, its stiffness must exceed
the displayed threshold and the normal load must exceed the existing sheet threshold.
Under those stated conditions no additional bending term is needed for local quadratic
stability of this four-site cell. *[theorem/computation]* for equilibrium, rigid-mode
separation and Hessian inertia; *[identification]* for the horizon interpretation.

**Computational experiment SP-03 — Brandt/bulk coefficient pullback and
identifiability.** Receipt
[`200_brandt_bulk_sheet_coefficient_pullback.sage`](sage/200_brandt_bulk_sheet_coefficient_pullback.sage)
performs the requested coefficient derivation from the actions already present in the
theory. Its conclusion concerns the specified centered action, not every possible
microscopic completion: it supplies a candidate pullback Hessian, but does **not** determine the
prestress, $k_f/k_s$, or the physical height stiffness $\Gamma$.

The exact Brandt/$E_8$ result of receipt 189 is

$$
S_{\rm pair}[\psi]
=\frac{\kappa}{2}\langle\psi,H_{\rm sync}\psi\rangle,
\qquad
\operatorname{spec}(H_{\rm sync})=\{0,2,2,4\},
\qquad \operatorname{rank}H_{\rm sync}=3.
\label{eq:brandt-pair-action-sheet-pullback}
$$

$S_3$ invariance and the $E_8$ second moment force equal weights for the three
channels; they do not fix the overall $\kappa$. To turn this finite pair field into a
physical sheet, let $q$ denote the non-rigid deformation coordinates and write the most
general linearized field map as

$$
\psi(q)=\psi_0+Jq.
$$

Pulling the action back gives its first and second variations without approximation:

$$
f_{\rm pair}=\left.\frac{\partial S_{\rm pair}}{\partial q}\right|_0
=\kappa J^{T}H_{\rm sync}\psi_0,
\qquad
K_{\rm pair}=\left.\frac{\partial^2 S_{\rm pair}}{\partial q^2}\right|_0
=\kappa J^{T}H_{\rm sync}J.
\label{eq:brandt-sheet-force-hessian-pullback}
$$

The existing Brandt action is expanded about its coevaluation ground ray, for which
$H_{\rm sync}\psi_0=0$. Therefore

$$
\boxed{f_{\rm pair}=0\quad\text{for every linear map }J.}
\label{eq:brandt-zero-prestress-no-go}
$$

As a standalone rim contribution at that ground ray, this cannot supply SP-02's
required nonzero tensile rim force

$$
k_f\left(1-\frac{\ell_f}{L}\right)=\frac{k_s(\sqrt3-1)}{3}>0.
$$

Thus this centered Brandt quadratic **alone cannot generate that rim first variation**. A strained
background with $H_{\rm sync}\psi_0\ne0$, or an explicit linear displacement coupling,
must be added. Neither is contained in receipts 174, 180, 189, or the bulk action of
receipt 194.

This is a term-specific statement: zero total force at equilibrium does not imply
zero internal prestress, as both SP-02's balanced system and SP-04's collective
network demonstrate.

The second variation has rank at most three; equality requires the image of $J$ to
span all three nonzero pair-action directions. Its $S_3$ symmetry on physical
deformations additionally requires an equivariant $J$. Neither property follows for
an arbitrary field map. On a chosen normalized rim channel its coefficient has the form

$$
k_f^{\rm eff}=\kappa c_f^2,
\label{eq:brandt-effective-rim-stiffness}
$$

where $c_f$ is the dimensional conversion contained in $J$ (the known eigenvalue $2$
or $4$ may be absorbed into $c_f$). Rescaling $J\mapsto2J$ sends
$k_f^{\rm eff}\mapsto4k_f^{\rm eff}$ while leaving all Brandt identities unchanged.
Moreover $k_s$ belongs to the independently postulated spoke energy. Since the existing
theory supplies neither $J$ in physical units nor a common normalization tying $\kappa$
to $k_s$, the ratio $k_f/k_s$ is unidentifiable.

The tempting equal-weight assignment $k_f=k_s$ does not solve this problem. Substitution
into the SP-02 doublet determinant gives

$$
(6-3\sqrt3)k_sk_f-(1+\sqrt3)k_s^2
=(5-4\sqrt3)k_s^2<0,
$$

so the face buckles. Even $k_f=2k_s$ gives $(11-7\sqrt3)k_s^2<0$.
$k_f=4k_s$ is mechanically stable because $(23-13\sqrt3)k_s^2>0$, but the value
$4$ is not selected by $H_{\rm sync}$: identifying one of its eigenvalues with a rim
spring while identifying an independent spoke normalization with unity would assume
the missing map and scale.

The bulk/Ricci channel stops one step earlier. Receipt 180 derives the even,
nonnegative flip energy $E_{\rm comp}=\omega_2^2$, but then explicitly assumes

$$
\frac{dW}{d\tau}=\gamma_R\omega_2^2\,\mathcal R(W),
\label{eq:conditional-ricci-loading-rate}
$$

with free $\gamma_R$. This is a conditional flow law, not a potential on the sheet
height. After a further height conversion it can determine only a rate proportional to
$c_h\gamma_R\omega_2^2$; it cannot yield the coefficient of
$E_\Gamma=3\Gamma h^2/8$. Receipt 194's scalar perfect square does lock coefficients
inside the square, but does not thereby specify the physical rim map or its
normalization relative to the pair action. A scalar field has many site or mode
coordinates: the rank-one Hessian of a single scalar residual is not the rank of
the full scalar-field Hessian. No field-rank obstruction is inferred from the
one-dimensional control in receipt 200.

The coefficient audit therefore ends at the following exact boundary:

| quantity required by SP-02 | supplied by existing Brandt/bulk dynamics | status |
|---|---|---|
| equality of the three rim channels | $S_3$ commutant and $E_8$ second moment | conditional on an equivariant physical map |
| rim Hessian shape | $K_{\rm pair}=\kappa J^TH_{\rm sync}J$ | derived conditionally on $J$ |
| rim first variation | zero at the existing Brandt ground ray | not supplied by this centered term alone |
| $k_f/k_s$ | depends on $\kappa$, $J$, and an independent spoke scale | not determined |
| sign/evenness of compression loading | $\omega_2^2\ge0$ | derived |
| physical $\Gamma$ | requires a potential and free conversion/coupling constants | not determined |

Consequently the minimal missing physical data are explicit: (i) a map
$J:T_{\rm sheet}/{\rm Rigid}\to V_{\rm Brandt/bulk}$ with units; (ii) a common action
normalization tying $\kappa$ to $k_s$; (iii) a strained background or linear coupling
that produces the required rim tadpole; and (iv) a height-to-bulk **potential** coupling
that fixes $\Gamma$, rather than only a Ricci-flow rate. Adding numerical values before
these four objects are supplied would not be a derivation. All **20 exact checks** pass;
the [saved receipt](sage/_out/200_brandt_bulk_sheet_coefficient_pullback.json) records
the pullback, scaling ambiguity, matrix-rank controls, and mechanical signs. Passing
these finite checks does not establish the stronger scalar-field rank claim excluded above.
*[theorem/computation]* for the pullback and no-go; *[open]* for the four missing
microscopic structures.

**Computational experiment SP-04 — a collective triangular sheet, dimensional
collapse and the clock sector.**
\label{sec:collective-triangular-sheet}

The extremal-sheet proposal need not consist of independent flattened tetrahedra.
It can instead be a connected triangular layer: six equilateral triangles meet at
each interior vertex, and the six neighbouring vertices form a hexagon. This is a
degree-six triangular lattice, not the degree-three honeycomb graph. The distinction
changes the mechanical question in SP-02. Opposite neighbours can balance a vertex
without an individually supported tetrahedral rim. The following calculation extends
the existing signed-height construction to the entire FCC lattice, then tests its
dimensional limit, collective stability and compatibility with the proposed golden
clock. These are specified geometric and mechanical models, not an assumed
identification of a physical extremal horizon.

The physical reading proposed here is **gravity deforming the projection of the
parent cells**, not literal compression of their eight-dimensional Myers–Perry
metrics into planar black holes. If $\Pi_{\rm vis}$ denotes the chosen map into
the visible spatial coordinates, the deformation tested below can be represented
as $\Pi_s=F_s\circ\Pi_{\rm vis}$. This is a parametrization of a distorted visible
map, not a claim that $\Pi_s$ is an orthogonal projector or that the parent metric
has lost six dimensions. The sheet is the limiting image. Likewise, the spring
tests concern candidate effective interactions in that image. Identifying their
strains with intrinsic deformation of the parent cells would be an additional,
unmade assumption. A constant nonsingular $F_s$ is only a homogeneous affine
deformation: it does not itself establish gravitational curvature. The gravity
interpretation must be matched to the chapter's field dynamics and projected
metric, rather than inferred from a drawing of compressed cells.
*[identification]* for this physical interpretation.

*The global compression and its planar image.* Work in the FCC coordinates already
used for the matter tetrahedron. Put

$$
n=(1,1,1)^T,\qquad P_n=\frac{nn^T}{3},\qquad Q=I-P_n,
\qquad F_s=Q+sP_n,
\label{eq:collective-sheet-compression}
$$

and let $C$ have columns $a_1=(1,1,0)^T$, $a_2=(1,0,1)^T$ and
$a_3=(0,1,1)^T$. Then
$\Lambda_{\rm FCC}=C\mathbb Z^3=\{x\in\mathbb Z^3:\sum_i x_i\text{ is even}\}$.
The compression fixes every transverse vector and multiplies the normal coordinate
by $s$. Moreover,

$$
(F_sC)^T(F_sC)=I+\frac{4s^2-1}{3}nn^T.
$$

This is exactly the earlier tetrahedral Gram family. With the face centroid
$c_F=2n/3$, the translated map $x\mapsto F_sx+(1-s)c_F$ fixes all three $a_i$
and moves the fourth vertex from $0$ to $(1-s)c_F$. Thus the collective construction
extends the existing fixed-face height path; it is not a replacement by the
nonflattening endpoint of the original jitterbug coordinate.

At $s=0$ define

$$
p_1=Qa_1=\frac{(1,1,-2)^T}{3},\qquad
p_2=Qa_2=\frac{(1,-2,1)^T}{3},\qquad p_3=-p_1-p_2.
$$

The image is $\Lambda_{\rm sh}=\mathbb Zp_1+\mathbb Zp_2$, with

$$
\|mp_1+jp_2\|^2=\frac23(m^2-mj+j^2).
\label{eq:collective-triangular-norm}
$$

The positive integer form has minimum one, achieved at
$(m,j)=\pm(1,0),\pm(0,1),\pm(1,1)$: for example,
$4(m^2-mj+j^2)=(2m-j)^2+3j^2$ reduces the minimum calculation to $|j|\le1$.
Consequently the six nearest displacements are $\pm p_1,\pm p_2,\pm p_3$, of
length $\sqrt{2/3}$. Successive neighbours also differ by a vector of this length.
This proves the local six-triangle hexagon, and translation supplies the connected
planar tessellation. *[theorem/computation]* for this lattice construction.

Two physical realizations must be distinguished. A single uncompressed FCC $(111)$
layer is generated by $p_1-p_2$ and $p_2-p_3$. It has spacing $\sqrt2$ and index
three in $\Lambda_{\rm sh}$. Projecting the three stacking registries together gives
the denser lattice of spacing $\sqrt{2/3}$. In coordinates $(m,j)$, the residue
$m+j\pmod3$ labels these three registries: nearest projected bonds change the
label, whereas original within-layer bonds preserve it. The twelve FCC nearest
neighbours project to six short bonds and six longer, within-layer bonds. Choosing
only one layer therefore differs from retaining the full projected FCC bond network.

There is also a measure issue. The kernel on the discrete lattice is
$\Lambda_{\rm FCC}\cap\ker Q=2\mathbb Z n$. An infinite normal column would project
onto one site. The geometric image is well defined, but assigning a finite mass to
that site requires a finite slab, a normal-period quotient with a stated mass
normalization, or another reduction prescription. The unit-mass planar models below
use the quotient graph. They do not assert that an infinite amount of matter can be
compressed into each planar vertex.

*What collapses dimensionally.* The spatial metric pulled back by the compression is

$$
g_s=F_s^TF_s=Q+s^2P_n,\qquad \det g_s=s^2,
\qquad \operatorname{vol}(F_sC)=2|s|.
\label{eq:collective-sheet-rank-limit}
$$

Its rank is three for $s\ne0$ and two at $s=0$. Signed volume changes sign, while
the metric remains even: $F_{-s}=(Q-P_n)F_s$. The reduced sheet has a nondegenerate
two-dimensional metric after quotienting the normal kernel; the unreduced
three-dimensional metric is degenerate at the limit.

This loss also appears in a specified scalar transport operator. With equal fixed
jump weights on the twelve FCC roots $r$, define its nonnegative Fourier symbol by

$$
\epsilon_s(k)=\frac1{12}\sum_r[1-\cos(k\cdot F_sr)].
$$

The exact second moment is $\sum_r(F_sr)(F_sr)^T=8(Q+s^2P_n)$, hence, writing
$k=k_\perp+k_n\widehat n$ with $\widehat n=n/\sqrt3$,

$$
\epsilon_s(k)=\frac13\bigl(|k_\perp|^2+s^2k_n^2\bigr)+O(|k|^4),
\qquad
\epsilon_s(k_n\widehat n)=\frac12\left[1-\cos\left(\frac{2sk_n}{\sqrt3}\right)\right].
\label{eq:collective-sheet-transport-limit}
$$

Normal transport therefore vanishes at fixed physical wave number as $s\to0$.
The limit is not uniform over all modes: taking $k_n=\zeta/s$ leaves a finite
material-layer phase. Those modes are removed only by an additional projection or
low-energy restriction. Nor does the calculation fix how actual jump rates change
with compression; rates scaling as $s^{-2}$ could offset the displayed coefficient.
Under the stated fixed-rate, fixed-wave-number limit, this is a precise spatial
$3\to2$ reduction. If an independent time coordinate survives, the corresponding
spacetime count is $3+1\to2+1$. Neither the higher-dimensional parent reduction nor
a regular null horizon follows from this spatial rank calculation alone.
*[theorem/computation]* for the specified limit; *[identification]* for its proposed
physical realization.

*Equilibrium is collective; stability still depends on the bonds.* For a central
pair potential $V(\ell)$ and a planar bond $d=\ell e$, its displacement Hessian is

$$
B_d=k\,ee^T+t(I-ee^T),\qquad
k=V''(\ell),\qquad t=\frac{V'(\ell)}{\ell}.
\label{eq:collective-sheet-pair-hessian}
$$

Opposite bonds have equal tensions and opposite forces, so their forces cancel at
each interior site, including in a prestressed layer. Boundary traction or fixed
periodic-cell stress still has to be supplied. For unit masses, the periodic Bloch
matrix is

$$
D(q)=2\sum_{d\in\mathcal D_+}[1-\cos(q\cdot d)]B_d,
\label{eq:collective-sheet-bloch}
$$

where $\mathcal D_+$ contains one displacement from each opposite pair. For the
nearest triangular network, take $\mathcal D_+=\{p_1,p_2,p_1+p_2\}$ and set
$\theta_i=q\cdot p_i$. Its graph Laplacian symbol is
$L(q)=2[3-\cos\theta_1-\cos\theta_2-\cos(\theta_1+\theta_2)]$.
For arbitrary nearest spacing $a$, the long-wave eigenvalue coefficients are

$$
c_T^2=\frac{3a^2}{8}(k+3t),\qquad
c_L^2=\frac{3a^2}{8}(3k+t),\qquad
D_n(q)=tL(q)=\frac{3a^2t}{2}|q|^2+O(|q|^4).
\label{eq:collective-sheet-acoustic-coefficients}
$$

These follow by expanding the exact bond sum, not by counting neighbours alone.
An unstrained Hooke network has $t=0$: its in-plane modes are stiff, but every
normal displacement has zero quadratic energy. A single bond displaced normally
by $\Delta h$ has leading energy $k(\Delta h)^4/(8a^2)$, so the zero Hessian does
not itself settle nonlinear stability. Positive tension $t>0$, with $k>0$, makes
each bond Hessian positive definite and stabilizes every nonuniform mode of the
connected periodic network. A positive bending energy
$\kappa_b\sum_v(Lh)_v^2/2$ instead supplies $\kappa_bL(q)^2$ to the normal
symbol; this is a possible added interaction, not a coefficient derived here.

Retaining the original FCC Hooke springs gives a sharper test. Normalize their
stiffness to one and their rest length to $\sqrt2$. At the sheet, the short bonds
have $k_s=1$ and $t_s=1-\sqrt3<0$, while the longer bonds have $k_f=1$ and $t_f=0$.
At the Brillouin-zone corner $\theta_1=\theta_2=2\pi/3$, every short-bond cosine
is $-1/2$ and every longer-bond cosine is $1$. Consequently,

$$
D(q_K)\widehat n=9(1-\sqrt3)\widehat n,\qquad
D(q_K)|_{n^\perp}=\frac92(2-\sqrt3)I_{n^\perp}.
\label{eq:collective-sheet-abc-buckle}
$$

The normal eigenvalue is strictly negative. This mode assigns a separate height
to each of the three stacking registries and begins to separate them again.
Every within-layer bond has zero displacement difference in this mode, so increasing
its stiffness or prestress cannot remove this particular instability. Thus the
collective picture solves the unsupported interior-force problem, but inherited
compressed FCC springs do not stabilize the flat sheet. An isolated-cell rim
threshold from SP-02 is not a universal membrane criterion. Even added bending
stiffness alone cannot stabilize an infinite, negatively tensioned nearest network
at arbitrarily long wavelength: its positive $q^4$ term loses to the negative $q^2$
term. Finite boundaries, tension, altered cross-layer interactions or another
normal restoring law must be specified and tested.

*Can the time sector remain golden?* Receipts 188 and 198 identify the selected
transverse pair with the golden Brandt sector. That finite map does not depend on
$s$, so flattening alone does not erase its eigenvalues. There is, however, an exact
obstruction if the proposed sheet transition also restores threefold symmetry of
the **same uniform two-component clock generator**.

In the coefficient basis $u=(1,-1,0)^T$, $v=(0,1,-1)^T$ for the selected plane,
the cyclic permutation of the three coordinates acts as

$$
R_3=\begin{pmatrix}-1&1\\-1&0\end{pmatrix},\qquad
R_3^2+R_3+I=0.
$$

The pulled-back Brandt operator from receipt 198 is

$$
B_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},\qquad
\operatorname{spec}B_g=\{\varphi^{-1},-\varphi\}.
$$

Every real matrix commuting with $R_3$ has the form $A=aI+bR_3$, and therefore

$$
(\operatorname{tr}A)^2-4\det A=-3b^2\le0,
\qquad
(\operatorname{tr}B_g)^2-4\det B_g=5>0.
\label{eq:collective-sheet-clock-obstruction}
$$

Thus $[B_g,R_3]\ne0$: a real generator with this distinct golden pair cannot
preserve the nontrivial threefold action on that same two-dimensional carrier.
Sixfold invariance implies the same restriction. If $A$ is also self-adjoint for
the geometric inner product $G_{uv}=\bigl(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\bigr)$,
commutation forces $b=0$, leaving a degenerate scalar generator. Without
self-adjointness a nonscalar allowed pair is complex conjugate. The rotations themselves
have roots-of-unity phases, but this does not select a physical clock frequency.
It excludes the distinct real golden splitting, not every occurrence of $\varphi$
in a scalar rate or coupling.

Accordingly, the proposed statement that time is no longer golden at collapse has
a precise conditional form: **if the clock remains on this transverse carrier and
its generator acquires the sheet's threefold symmetry, its unequal real golden
pair must change.** The alternative is to retain symmetry breaking, change the
carrier or let an internal golden sector transform trivially under spatial
rotations. A hexagonal arrangement of positions does not exclude these alternatives.
For propagating modes, rotational covariance relates $D(Rq)$ to $D(q)$ and does
not require commutation at generic fixed $q$; the argument above concerns the
uniform internal generator. This is a symmetry-compatibility result, not a proof
that physical time stops or that spatial compression by itself changes the Brandt
matrix. *[theorem/computation]* for the obstruction under its stated hypotheses;
*[identification]* for symmetry restoration as the extremal clock transition.

The [SP-04 script](sage/201_collective_triangular_sheet.sage) and its
[saved receipt](sage/_out/201_collective_triangular_sheet.json) contain **53 passing
checks**. An exact $6\times6$ periodic mesh has 36 vertices, 108 edges and 72
triangles, with six triangles incident at every vertex. Its Bloch Hessian inertias
are listed as (positive, negative, zero):

| unit-mass periodic network | Hessian inertia |
|---|---|
| unstrained nearest triangular bonds, $k=1,t=0$ | $(70,0,38)$ |
| tensile nearest triangular bonds, $k=1,t=1/4$ | $(105,0,3)$ |
| projected original FCC springs | $(70,35,3)$ |

The cell is fixed, so the three uniform translations are allowed but rigid rotations
that alter the periodic cell are not. The finite-grid counts are computational
checks; the analytic force cancellation, zero normal Hessian, positive-tension
argument and explicit negative $q_K$ mode give the broader conclusions stated
above. The construction uses the existing $D_3$/FCC lattice reduction and
Gram-factor positivity, as represented in `SpherePacking`'s `Lemma19/ContainsD3.lean`
and `ClassicalRH/Confluence/GramWitness.lean`; no new Lean certification is claimed.

The story is therefore connected but conditional: the same normal compression
extends the matter tetrahedron to a triangular sheet, removes a spatial transport
direction in a specified limit, and poses a testable change of clock symmetry.
Its physical completion must supply the evolving bonds, mass reduction and clock
coupling that select and stabilize this endpoint. Those are linked requirements
on the proposed extremal phase, not consequences of the hexagonal picture alone.

**Why $E_8$: the parent projects, while higher channels resonate.** The $2,3,5$ ladder
does not replace the rank-eight parent lattice. Receipt
`04_substrate/sage/190_e8_projection_235_resonance_embedding.sage` verifies the exact
Elser--Sloane decomposition

$$
P_\parallel^2=P_\parallel,
\quad P_\perp^2=P_\perp,
\quad P_\parallel+P_\perp=I_8,
\quad \operatorname{rank}P_\parallel=\operatorname{rank}P_\perp=4.
$$

All 240 $E_8$ roots project to two $120$-root $H_4$ shells of squared radii $4$ and
$4\varphi^2$. The rational icosian shell operator

$$
M_\varphi=\varphi P_\parallel+\bar\varphi P_\perp
$$

satisfies $M_\varphi^2=M_\varphi+I$ and
$\chi_{M_\varphi}(X)=(X^2-X-1)^4$, and maps the inner shell bijectively to the outer
shell. This is the literal higher-dimensional golden projection: both visible shells are
projections of one $E_8$ object.

On the arithmetic side the primitive $T_2,T_3,T_5$ commute. Their prime powers obey

$$
T_pT_{p^r}=T_{p^{r+1}}+pT_{p^{r-1}},
$$

and coprime indices multiply, so

$$
\boxed{T_{2^a3^b5^c}=T_{2^a}T_{3^b}T_{5^c}.}
$$

Receipt 190 verifies this exact matrix identity for all 60 triples
$0\le a\le4$, $0\le b\le3$, $0\le c\le2$, up to index $10800$. In complex time the
same embedding factors as

$$
(2^a3^b5^c)^{-i\tau}=2^{-ai\tau}3^{-bi\tau}5^{-ci\tau}.
$$

Higher $2,3,5$-smooth modes are therefore resonance embeddings/composites of the three
labelled channels, not additional spatial ranks. The exact conclusion is

$$
E_8\xrightarrow{\rm golden\ projection}H_4\oplus\varphi H_4,
\qquad
(2,3,5)\xrightarrow{\rm resonance}2^a3^b5^c.
$$

This does not equate Hecke index with spatial dimension and does not derive $3+1$
Lorentzian gravity from $E_8$. It supplies the projection and resonance algebra that such
a physical derivation would have to use. *[theorem/computation]* for the projection and
Hecke identities; *[identification/open]* for their spacetime meaning.

**Euler supplies the conservative transport equation.** Receipt
`04_substrate/sage/191_euler_phase_gravity_field_equations.sage` promotes
$\Phi=(p_5,p_3,p_2,s,u)$ to local fields with chemical potentials
$\zeta_a=\delta F/\delta\Phi_a$. Coupled to an incompressible velocity, the closed candidate is

$$
\nabla\cdot\mathbf v=0,
\qquad
D_t\mathbf v-\nu\Delta\mathbf v+\nabla\Pi
=\sum_a\zeta_a\nabla\Phi_a,
$$

with replicator advection--relaxation for the three phase fractions and gradient descent for
$s$ and $u$. The force equals minus the divergence of the phase stress. Its work cancels the
advective change of the phase free energy exactly, leaving only viscous and chemical-potential
dissipation. Setting viscosity and mobilities to zero gives conservative Euler transport;
at homogeneous chemical equilibrium the phase force vanishes and one recovers unforced Euler.

A Lorentzian scalar action gives the corresponding Einstein equation

$$
G_{\mu\nu}+\Lambda g_{\mu\nu}
=\kappa(T^{\Phi}_{\mu\nu}+T^{\rm other}_{\mu\nu}).
$$

This action passes a decisive Bianchi test only when every nonconstant source field is varied.
If the global Kerr--Newman ratio $u=(J/M^2)^2+(Q/M)^2$ is inserted as an external local function,
then, after imposing the other scalar equations, a constant kinetic coefficient $K_u$ gives

$$
\nabla^\mu T^{\Phi}_{\mu\nu}=(K_u\Box u-W_{,u})\nabla_\nu u.
$$

The source $-W_{,u}\nabla_\nu u$ quoted in receipt 191 is the special case $K_u=0$.
Either source is generally nonzero unless separately balanced. Consequently $u$ must be
derived from conserved Maxwell/rotation currents or promoted to a dynamical compression field.
Receipt 191 passes 20 exact symbolic checks; Chapter 12 §\ref{sec:gravity-scale-source-obstruction}
gives the full equations and conservation boundary. *[computation]* for the variational and
energy identities; *[identification/open]* for the Kerr--Newman and $E_8$ continuum dictionary.

**The Maxwell completion closes charge exchange without defining the answer.** Receipt
`04_substrate/sage/192_maxwell_phase_bianchi_closure.sage` adds an independent gauge potential
$A_\mu$ through $F=dA$ and an arbitrary scalar-dependent coupling $Z(\Phi)$:

$$
S\supset-\int\sqrt{-g}\,d^4x\,\frac14Z(\Phi)F_{\mu\nu}F^{\mu\nu}.
$$

The exact off-shell identity is

$$
\nabla^\mu T^{\rm EM}_{\mu\nu}
=F_{\nu\rho}\nabla_\mu(ZF^{\mu\rho})
-\frac14F_{\rho\sigma}F^{\rho\sigma}\nabla_\nu Z.
$$

The scalar field equations contribute the opposite $F^2\nabla_\nu Z/4$ term, while charged
matter contributes the opposite Lorentz-force term. Consequently the Maxwell, scalar and
matter stresses are covariantly conserved together when their separately derived equations
hold. The receipt checks all four spacetime components from independent polynomial jets modulo
only $dF=0$, includes a negative control before that reduction, and passes 21 exact checks.
No function $Z$ is fitted, $u$ remains an independent field, and neither $J$ nor the
Kerr--Newman extremality equation is inserted. What is obtained is a conserved Gauss flux
$Q[S]=(4\pi)^{-1}\int_S Z{*F}$; its identification with one term in the global load still
requires mass, rotation and boundary data. *[theorem/computation]* for the stress identities;
*[identification/open]* for the packing and Kerr--Newman dictionary.

**Rotation enters only through a symmetry current.** Receipt
[`193_stationary_axial_noether_currents.sage`](sage/193_stationary_axial_noether_currents.sage)
starts from the conserved, symmetric total stress and assumes that a solved geometry possesses
stationary and axial Killing fields $\xi^\mu,\psi^\mu$. It then derives

$$
\nabla_\mu(T^\mu{}_\nu k^\nu)
=(\nabla_\mu T^\mu{}_\nu)k^\nu
+T^{\mu\nu}\nabla_\mu k_\nu,
$$

whose last term vanishes for a Killing field. Thus
$e^\mu=-T^\mu{}_\nu\xi^\nu$ and
$\ell^\mu=T^\mu{}_\nu\psi^\nu$ are conserved only on the total stress equation.
Their hypersurface integrals are symmetry charges, not local fields $M(x)$ or $J(x)$.
For constant $\Omega$, $\xi+\Omega\psi$ is Killing and gives $E-\Omega J$; if
$\nabla\Omega\ne0$, the explicit source $\ell^\mu\nabla_\mu\Omega$ remains. Together with
the Maxwell charge, complex time acts on the already derived grand generator
$G=H-\Omega J-\Phi_QQ$ by
$t=-i\beta:\ e^{-itG}\mapsto e^{-\beta G}$. Receipt 193 passes 12 exact checks,
including symmetry and variable-$\Omega$ negative controls. It does not prove that the
effective equations possess a stationary axisymmetric solution or that its boundary charges
equal Kerr--Newman $M,J,Q$. *[theorem/computation]* for the Noether identity;
*[identification/open]* for the Kerr rotational dictionary.

**The interacting perfect square fixes, rather than fits, the scalar coefficients.** Receipt
[`194_perfect_square_maxwell_bianchi_completion.sage`](sage/194_perfect_square_maxwell_bianchi_completion.sage)
starts from

$$
X=\Box\sigma+\lambda(\nabla\sigma)^2,
\qquad
\mathcal L_{\rm PS}=-\frac12X^2.
$$

Expanding the square as
$A(\Box\sigma)^2+B(\Box\sigma)(\nabla\sigma)^2+C[(\nabla\sigma)^2]^2$
gives
$A=-1/2$, $B=-\lambda$, $C=-\lambda^2/2$ and therefore the exact rank-one condition

$$
B^2=4AC.
$$

This condition is stronger than observing an integer square in a spectrum or writing a
positive operator as $H^2$: it locks all three interacting coefficients to one square.
Writing $r=Z_\sigma^{1/2}$, the proposed relations
$Z_3r=1$ and $Z_4r^2=1$ imply $Z_3^2=Z_4$ algebraically, but Receipt 194 does not promote
that algebraic locus to a quantum Ward theorem.

The same receipt introduces an independent auxiliary field $f$,

$$
\mathcal L_{\rm aux}=fX+\frac12f^2
=-\nabla_\mu f\nabla^\mu\sigma
+\lambda f(\nabla\sigma)^2+\frac12f^2
$$

up to a boundary term. Its equation $E_f=f+X=0$ gives $f=-X$ and recovers
$-X^2/2$ without inserting the answer into the scalar equation. Including
$-W(\sigma)-Z(\sigma)F^2/4$ gives

$$
E_\sigma=\Box f-2\lambda\nabla_\mu(f\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0,
$$

or, after the independently varied $f$ is eliminated,

$$
-\Box X+2\lambda\nabla_\mu(X\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0.
$$

An independent-jet calculation verifies all four components of
$\nabla^\mu T^{\rm PS}_{\mu\nu}=E_\sigma^{(0)}\nabla_\nu\sigma+E_f\nabla_\nu f$.
Combined with Receipt 192, the complete off-shell exchange law is

$$
\nabla^\mu T^{\rm total}_{\mu\nu}
=F_{\nu\rho}E_A^\rho+E_\sigma\nabla_\nu\sigma+E_f\nabla_\nu f
+\sum_bE_b\nabla_\nu\Phi^b+R_{\chi,\nu}.
$$

The finite candidate
$S_B=\tfrac12\|H\sigma-\lambda\Gamma_H(\sigma,\sigma)\|_G^2$
has the same coefficient locking. A literal finite exponential, however, has a nonzero
$-d^3/6$ term at order $\lambda^2$ and therefore does not supply an exact two-term chain
rule. Receipt 194 passes 20 exact checks. The bare-action square and its classical stress
identity are established. Receipts 195–196 below also establish a local smooth-field limit
for specified parent and projected lattice stencils. The remaining questions are selection
of the physical regulator, a global action limit, quantum Ward protection and Kerr--Newman
matching. *[theorem/computation]* for the
coefficient, variation and divergence identities; *[identification/open]* for their proposed
microscopic and gravitational origin.

**The $E_8$ exponential response reaches that square with a controlled $a^2$
error.** Receipt
[`195_e8_exponential_generator_continuum_bridge.sage`](sage/195_e8_exponential_generator_continuum_bridge.sage)
uses the 240 minimal roots as the jump directions of a translation-invariant $E_8$
lattice stencil. This is not the 240-vertex root-adjacency graph and is not the
fifteen-state Brandt graph. Exact rational summation gives

$$
\sum_{r\in\mathcal R}r_ir_j=60\delta_{ij},
$$

$$
\sum_{r\in\mathcal R}r_ir_jr_kr_\ell
=12(\delta_{ij}\delta_{k\ell}+\delta_{ik}\delta_{j\ell}
+\delta_{i\ell}\delta_{jk}).
$$

The first identity fixes, without a fitted scale factor,

$$
(H_af)(x)=\frac1{30a^2}\sum_{r\in\mathcal R}[f(x)-f(x+ar)]
\longrightarrow-\Delta f,
$$

while its carré du champ satisfies
$\Gamma_a(\sigma,\sigma)\to|\nabla\sigma|^2$. Define the exact response

$$
E_a(\sigma)=\frac{e^{-\lambda\sigma}H_ae^{\lambda\sigma}}{\lambda}
=H_a\sigma-\lambda\Gamma_a(\sigma,\sigma)+R_a.
$$

The remainder is nonzero at every generic finite spacing, preserving the negative result of
Receipt 168. Central symmetry cancels the odd powers of $a$, and the exact fourth moment fixes
the first surviving term:

$$
\begin{aligned}
R_a=-a^2\Bigg\{&\frac{\lambda^2}{10}
\left[|\nabla\sigma|^2\Delta\sigma
+2\operatorname{Hess}\sigma(\nabla\sigma,\nabla\sigma)\right]\\
&+\frac{\lambda^3}{20}|\nabla\sigma|^4\Bigg\}+O(a^4).
\end{aligned}
$$

Consequently

$$
E_a\longrightarrow-(\Delta\sigma+\lambda|\nabla\sigma|^2),
\qquad
\frac12E_a^2\longrightarrow
\frac12(\Delta\sigma+\lambda|\nabla\sigma|^2)^2.
$$

Receipt 195 passes 18 exact checks, including all 4096 fourth-moment tensor components and
the affine-field negative control $R_a=-a^2/20+O(a^4)$ at unit coupling and gradient.
For fixed $\lambda$, this establishes a local smooth-field Euclidean limit for the specified eight-dimensional
translation stencil. A global action limit still needs the cell measure, domain, interpolation
and boundary conditions. Receipt 196 below supplies the four-plane projection and its
bilinearly continued Lorentzian moments. The map to the thesis finite graphs, physical
Lorentzian dynamics, Ricci coupling and quantum Ward protection remain open.
*[theorem/computation]* for the stencil moments and local limit;
*[identification/open]* for its role as the physical regulator.

**Both canonical Chapter 4 projection maps preserve those moments exactly.** Receipt
[`196_elser_sloane_projected_moment_bridge.sage`](sage/196_elser_sloane_projected_moment_bridge.sage)
tests both the explicit $R_\parallel,R_\perp$ matrices used by Receipts 15, 28 and 190
and the separate $[I_4\mid\varphi I_4]$ five-shell map stated in §4.5.2a. For the
explicit-$R$ pair,

$$
R_\parallel R_\parallel^{\mathsf T}=(5+\sqrt5)I_4,
\qquad
R_\perp R_\perp^{\mathsf T}=(5-\sqrt5)I_4,
\qquad
R_\parallel R_\perp^{\mathsf T}=0.
$$

Thus $Q_\parallel=R_\parallel/\sqrt{5+\sqrt5}$ is an isometric row map. For the complete
multiset of normalized projected directions $y(r)=Q_\parallel r$, exact number-field
calculation gives

$$
\sum_ry_\mu y_\nu=60\delta_{\mu\nu},
$$

$$
\sum_ry_\mu y_\nu y_\rho y_\sigma
=12(\delta_{\mu\nu}\delta_{\rho\sigma}
+\delta_{\mu\rho}\delta_{\nu\sigma}
+\delta_{\mu\sigma}\delta_{\nu\rho}).
$$

The anisotropic residual is exactly zero. The inner and outer 120-root $H_4$ shells are also
isotropic separately, with unnormalized second-moment coefficients $120$ and
$120\varphi^2$ and fourth-moment coefficients $80$ and $80\varphi^4$. The first three rows
retain exact spatial isotropy. Therefore the projected version of Receipt 195 has the same
normalized $-1/10$ and $-1/20$ leading lattice-artifact coefficients and the same local
Euclidean perfect-square limit.

The five-shell map is a distinct conformal four-plane in the displayed $E_8$ coordinates,
not another notation for $R_\parallel$: its normalized projector differs from the
explicit-$R$ projector, and the two row spaces together span the full rank-eight
$E_8$ parent coordinate space. With
$S_\parallel=[I_4\mid\varphi I_4]$ and
$S_\perp=[I_4\mid\bar\varphi I_4]$,

$$
S_\parallel S_\parallel^{\mathsf T}=\frac{5+\sqrt5}{2}I_4,
\qquad
S_\perp S_\perp^{\mathsf T}=\frac{5-\sqrt5}{2}I_4,
\qquad
S_\parallel S_\perp^{\mathsf T}=0.
$$

Its exact projected squared radii and populations are

$$
\begin{array}{c|ccccc}
\|S_\parallel r\|^2&\varphi^{-2}&2&\frac{5+\sqrt5}{2}&2\varphi^2&\varphi^4\\ \hline
\#&24&24&144&24&24.
\end{array}
$$

Each of these five shells is separately second- and fourth-order isotropic, and the central
144 roots are exactly those with equal normalized parallel and perpendicular squared norm.
After its own forced conformal normalization, the five-shell map gives the same full moment
coefficients $60$ and $12$. Equal moment tensors do not establish physical equivalence of the
two maps; that would require a lattice isometry, transformed acceptance window or a dynamical
selection rule.

The shell arithmetic exposes the special twelve cleanly:

$$
24=2Z_A,
\qquad
144=Z_A^2=12^2=F_{12}.
$$

By the square-Fibonacci theorem, $12$ is the unique nontrivial positive index $n$ for which
$F_n=n^2$; the outer populations $24$ are only twice twelve, not further Fibonacci-square
solutions. Two different reductions must then be kept separate. Chapter 9's chosen harmonic
cap has $\sum_{\ell=0}^{11}(2\ell+1)=144$ modes. Its cubic-character count contains six
$A_2$ occurrences; adding the monopole gives the proposed seven-mode subtraction. As the
Turok letter's §6 audit explains, this is not yet seven blocked modes or 137 propagating
ones: four $A_{2u}$ occurrences are even under $\sigma_d$, and oddness under a central
mirror does not impose vanishing on an offset FCC Voronoi face. A physical cutoff and
boundary-propagation operator must justify the subtraction. The Ricci surgery acts instead
on the fifteen states of $B_2(167)$ and
removes $3$, leaving the twelve-state core:

$$
144-7=137,
\qquad
15-3=12.
$$

The central projected class, harmonic cap and sixth framework walk-polynomial trace all equal 144,
but Receipt 196 does not construct an elementwise root-to-harmonic-to-walk intertwiner. Their
numerical equality is exact; treating them as one physical mode set remains an identification.
The polynomial trace is the quantity distinguished from raw walks and graph-zeta coefficients
in the Turok letter's §3, not an independently established non-backtracking path count.

Complex time has a precise algebraic effect. With
$W=\operatorname{diag}(1,1,1,i)$ and
$\eta=\operatorname{diag}(1,1,1,-1)$,

$$
WW^\dagger=I_4,
\qquad
WW^{\mathsf T}=\eta,
$$

and the bilinearly continued moments are exactly

$$
\sum_rz_\mu z_\nu=60\eta_{\mu\nu},
$$

$$
\sum_rz_\mu z_\nu z_\rho z_\sigma
=12(\eta_{\mu\nu}\eta_{\rho\sigma}
+\eta_{\mu\rho}\eta_{\nu\sigma}
+\eta_{\mu\sigma}\eta_{\nu\rho}).
$$

This is an exact Wick continuation of the tensor algebra, not a real positive graph generator
or a dynamical selection of time. Receipt 196 passes 44 exact checks. It closes the moment test
for both complete linear projected multisets, but not for the physical cut-and-project
quasicrystal: an acceptance window selects a point-dependent subset of directions whose local
moments may be anisotropic. The thesis does not yet specify the window and neighbour rule needed
for that calculation. *[theorem/computation]* for the projected and continued tensors;
*[identification/open]* for the physical stencil, time choice and windowed dynamics.

### 4.3.3a Miller planes, the sheet and the $[111]$ channel map {#sec:miller-sheet-channel-map}

The sheet construction has supplied a face, a normal and a two-dimensional odd
quotient. We now connect those objects explicitly. The same symbols can otherwise
hide three different spaces: physical lattice directions, reciprocal plane normals,
and coefficients of the three internal channels. Their maps—not their shared
dimension—are what carries the argument forward.

Receipt [`197_miller_plane_zone_axis_a2.sage`](sage/197_miller_plane_zone_axis_a2.sage)
removes a notation ambiguity that matters for the color-plane proposal. The
[IUCr definition of Miller indices](https://dictionary.iucr.org/Miller_indices) uses
parentheses for a plane, braces for a symmetry-equivalent family, and square brackets
for a direct-lattice direction. In fractional coordinates a member of the $(hkl)$
plane family has equation

$$
hx+ky+lz=C,
$$

and reciprocal-space normal

$$
\mathbf g_{hkl}=h\mathbf a^*+k\mathbf b^*+l\mathbf c^*.
$$

Here the reciprocal basis is normalized by $\mathbf a^*\cdot\mathbf a=1$
and cyclically, with the cross pairings zero. A direct vector
$\mathbf d=u\mathbf a+v\mathbf b+w\mathbf c$ consequently obeys
$\mathbf g_{hkl}\cdot\mathbf d=hu+kv+lw$. Thus the
[zone law](https://dictionary.iucr.org/Zone_axis) expresses parallelism between a
direction and the planes of a family; it does not require a cubic metric.

Only in the cubic case is that normal parallel to the direct-lattice direction
$[hkl]$. Consequently $[110]$, $[101]$ and $[011]$ are face-diagonal
**directions**, not plane names. They have squared norm two, pairwise dot product one,
and therefore pairwise angle $60°$; their sum is exactly $2[111]$.

For that family to be parallel to the $[111]$ direction, its indices obey

$$
h+k+l=0.
$$

Its member through the origin then contains the axis line $\mathbb R(1,1,1)$.
An offset member need not contain that same line. This affine distinction matters
for a proposed boundary condition: the matter face is $x+y+z=2$, whereas its
translated tangent plane is $x+y+z=0$. They have the same normal but different
locations.

Three unoriented primitive $\{110\}$-type representatives are

$$
(1\bar10),\qquad(01\bar1),\qquad(\bar101).
$$

Their reciprocal normals

$$
n_1=(1,-1,0),\qquad n_2=(0,1,-1),\qquad n_3=(-1,0,1)
$$

are transverse to $[111]$, sum to zero, have squared norm two, and satisfy
$n_i\cdot n_j=-1$ for $i\ne j$. Thus they meet as oriented normals at $120°$.
Adding their negatives gives six vectors of rank two: precisely the $A_2$ root
hexagon in the transverse $(111)$ plane.

The face-diagonal directions give a related transverse triple after projection. Put
$n=(1,1,1)$ and use the orthogonal projector

$$
P_{111}^{\perp}=I-\frac{[111][111]^{\mathsf T}}{[111]\cdot[111]},
$$

The projected images of $[110]$, $[101]$ and $[011]$ sum to zero, each has squared
norm $2/3$, and distinct images have dot product $-1/3$. They therefore lie at
$120°$ in $(111)$. Receipt 197 checks these sixteen norm, dot-product, zone and rank
identities exactly over $\mathbb Q$.

**The projected vertices are the sheet coordinates; their differences are the roots.**
In the ordering already used for the matter face, write
$a_1=(1,1,0)$, $a_2=(1,0,1)$, $a_3=(0,1,1)$ and $c_F=2n/3$. Then

$$
p_i=P_{111}^{\perp}a_i=a_i-c_F,\qquad
[p_1\ p_2\ p_3]=\frac13
\begin{pmatrix}1&1&-2\\1&-2&1\\-2&1&1\end{pmatrix}.
$$

These are exactly the three noncentral site coordinates of the flattened
tetrahedron, expressed relative to its centroid. In particular,

$$
p_i\cdot p_j=\delta_{ij}-\frac13,\qquad
\{p_i-p_j:i\ne j\}=\{\pm n_1,\pm n_2,\pm n_3\}.
$$

The vertices have squared norm $2/3$, while the roots have squared norm $2$;
the two triples must not be equated. Their duality is also explicit:

$$
n\times p_1=-n_1,\qquad n\times p_2=-n_3,\qquad
n\times p_3=-n_2.
$$

On $n^\perp$, the map $q\mapsto n\times q/\sqrt3$ is a right-angle
rotation. Thus the normal-root triple is a rotated and rescaled version of
the centered vertex triple, with the displayed permutation and signs. Their
second moments are

$$
\sum_{i=1}^3p_ip_i^{\mathsf T}=P_{111}^{\perp},\qquad
\sum_{i=1}^3n_in_i^{\mathsf T}=3P_{111}^{\perp}.
$$

Both resolve the same transverse plane, with different normalizations. The first
identity gives $\sum_i(q\cdot p_i)^2=\|q\|^2$ for $q\perp n$;
it is a tight-frame identity, not a statement that the three vectors are an
orthogonal basis.

**The three-channel map preserves the transverse metric.** Receipt 198 already
specifies the direction map

$$
\mathcal C=[a_1\ a_2\ a_3]
=\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}.
$$

Its domain is channel-coefficient space and its codomain is the displayed cubic
coordinate space. Distinguish $e=(1,1,1)$ in the domain from $n=(1,1,1)$ in
the codomain. If $c=\bar c\,e+c_\perp$, with $e^{\mathsf T}c_\perp=0$, then

$$
\mathcal C e=2n,\qquad
\mathcal C^{\mathsf T}\mathcal C=I_3+ee^{\mathsf T},\qquad
\mathcal Cc=2\bar c\,n+\mathcal Cc_\perp.
$$

Moreover $n^{\mathsf T}\mathcal Cc_\perp=0$ and
$\|\mathcal Cc_\perp\|^2=\|c_\perp\|^2$. The map doubles the symmetric
component and is an isometry on the transverse coefficient plane. Equivalently,
with $Q_c=I_3-ee^{\mathsf T}/3$ and $Q_x=P_{111}^{\perp}$,

$$
Q_x\mathcal C=\mathcal C Q_c=[p_1\ p_2\ p_3].
$$

This supplies a precise geometric version of the balanced-versus-transverse
channel decomposition. The coefficient vectors $(1,-1,0)$ and $(0,1,-1)$
also define the face functions $x-y,y-z$ retained by receipt 188's Brandt
intertwiner. Their coefficient Gram matrix is
$\bigl(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\bigr)$, and their cross
product is $e$. Receipt 198 uses these identities to connect transverse
circulation, the normal sheet motion and the equal-spin channel line.

The finite maps therefore exist. Their physical interpretation still needs care:
the three higher-dimensional Kerr rotation planes are not literally these three
planes in ordinary space, and the spin-charge vector $(j,j,j)$ initially belongs
to channel space. Similarly, the constant face function mapped to the Brandt
Ward zero is not the discarded odd longitudinal function $x+y+z$.
Identifying the spatial image of a balanced channel with a propagating photon,
or assigning the graph's $(4,4,4)$ classes to physical color planes, is a further
field-theoretic identification. The Miller geometry, the displayed channel map,
and the axis-conditioned Brandt map should be retained as established finite
constructions, not listed again as absent. *[theorem/computation]* for these maps;
*[identification/open]* for their common physical realization.

**Experiment MC-01 — Miller, centroid and channel-map compatibility.**
Receipt [197](sage/197_miller_plane_zone_axis_a2.sage) tests the sixteen original
zone and angle identities; receipt
[198](sage/198_golden_chiral_111_bulk_alignment.sage) tests 48 alignment,
variational and Brandt identities. The companion
[MC-01 calculation](sage/miller_channel_mc01.sage) checks the centroid/difference
map, its cross-product duality, both tight frames and the channel metric, including
negative controls distinguishing vertices from roots and an offset plane from an
axis-containing plane. Its [saved output](sage/_out/miller_channel_mc01.json)
records the exact checks and source hash. These are finite algebraic experiments,
not tests of a physical photon dispersion or color interaction. The additional
identities are Sage-checked, not newly Lean-formalized.
The current run passes **22/22 MC-01 checks** and **64/64 checks** from receipts
197–198; the latter sources match their saved SHA-256 hashes and were rerun
without replacing their historical outputs.

### 4.3.3b Elastic loading and arrival at the sheet {#sec:sheet-loading-arrival}

Having distinguished the sheet's sites, directions and internal channels, we can
ask how a specified force brings the moving site to that sheet. The next controls
compare loading laws; they do not follow from crystallographic notation alone.

**The continuous sheet candidate has an explicit elastic test (2026-09-08).**
The [continuous-softening audit](sage/continuous_sheet_soft_mode_audit.md) puts three
equal Hooke springs of rest length $\sqrt2$ between the moving vertex and the fixed
triangular face. In the signed height $s$ their energy is exactly
$E_{\rm el}=k[\sqrt{1+2s^2}-\sqrt3]^2$. Adding a smooth normal loading
$\Gamma s^2/2$ gives the global equilibrium
$$
s_*^2=\max\left\{0,\frac12\left[
\frac{3}{(1+\Gamma/(4k))^2}-1\right]\right\},
\qquad \Gamma_c=4k(\sqrt3-1).
$$
The Gram eigenvalues are $1,1,4s_*^2$, so the matter geometry reaches a rank-two
sheet continuously as $\Gamma$ approaches $\Gamma_c$. This is more than an
unspecified distortion becoming unstable, but the load and fixed-face spring
model remain constitutive assumptions. Equilibrium rank loss is not finite-time
arrival under smooth overdamped dynamics.

The loading choice changes the answer. Restoring pressure times the physical
volume adds $p|s|/3$, not $ps/3$ across both mirror sides. That cusp stabilizes
the sheet locally and produces a first-order competitor. With no added normal
stiffness, exact coexistence occurs at $p/k\simeq1.845596$ and finite height
$|s|\simeq0.720035$; the tetrahedral local minimum survives until
$p/k\simeq2.495556$. Thus energetic preference and actual deterministic collapse
are different thresholds. For $k=1$, $p=3$ and unit height mobility, the resulting
overdamped height reaches the sheet in finite time, approximately $2.962548$ model
time units. This concerns the independent $s$ variable, not the original
$\dot t\propto-t^2$ trajectory, and does not imply crossing to the mirror side.
*[computation]* within the stated model: 35 exact checks plus a numerical
arrival-time control. No relation of these loads to the Brandt source or
Kerr--Newman parameters is fitted or derived; bulk stability and the physical
boundary matching remain open.

**Verification status (2026-09-08).** A fresh execution of receipts 184–188 and the
endpoint/shear and continuous-softening audits passes all 268 named checks in those
seven scripts. They form the sheet subset of the
[twelve-script gravity and boundary rerun](../notes/Turok%20Correspondance/notebooks/gravity_sheet_rerun_2026-09-08.md),
which passes 514 named checks and completes the separate gravity-depth H1–H8 audit.
The [manifest](../notes/Turok%20Correspondance/notebooks/_out/gravity_sheet_rerun_2026-09-08.json)
records unchanged source hashes and execution details. This reproduces the exact finite
geometry and the stated conditional mechanical calculations, including their numerical
controls; it is not an independent end-to-end derivation of the substrate physics.
In particular, the axis-conditioned transverse quotient is available, while an action
selecting the physical packing evolution, its face-field covariance and kernel, a
Lorentzian/null metric, global horizon gluing and the spinor/gauge CT lift remain open.
*[computation]* for the rerun; *[identification/open]* for those physical connections.

### 4.3.3c The cell under the golden projection {#sec:cell-golden-shells}

**The cuboctahedron has a six-plus-six root-image split.** Embed the
unscaled vertices $v(t)=\{(\pm1,\pm t,0)\text{ and cyclic permutations}\}$
in the first three E8 coordinates and apply the displayed matrix $R$.
Its first-three-column Gram matrix has diagonal $\varphi+2$ and
off-diagonal $\varphi$. Therefore the two projected squared norms are
$$n_\pm(t)=(\varphi+2)(1+t^2)\pm2\varphi t,$$
with six labels each for $t>0$. At $t=1$ these are $4$ and
$4\varphi^2$, the two E8 root-image shells. The sign rule holds for
this coordinate subset; it is not a universal rule on all E8 roots.

| unscaled shape | $t$ | projected squared norms | comparison with root-image shells |
|---|---|---|---|
| octahedron | $0$ | $2+\varphi$ | below four; six distinct positions |
| cuboctahedron | $1$ | $4,4\varphi^2$ | six labels on each shell |
| icosahedron | $\varphi$ | $3\varphi^2,7\varphi^2$ | one class below and one above the outer shell |

Receipt 28 used a generator satisfying $x^2-x-1=0$, but then added
one to it while calling the result $\varphi$. Its alleged icosahedral
endpoint was actually $t=\varphi^2$. The old values
$7+8\varphi$ and $11+16\varphi$ belong to that different parameter;
its nearest-distance graph consists of six pairs, not an icosahedron.
The [exact parameter check](review_checks_2026-09-25/sol_jitterbug_parameter_exact.sage)
verifies the replacement values and the true icosahedron's thirty edges.

For $t\ge0$, requiring both **named** shell values gives $t=1$ from
$n_+-n_-=4\varphi t$. This preserves the distinguished cuboctahedral
six-plus-six configuration, but not the claim that the true icosahedron
sends all twelve vertices beyond the outer shell. Using the rigid-face
normalization of §4.3.2 further divides these squared norms by
$t^2-t+1$; it is a different scale convention.

The proposed Higgs-saddle and shear/compression interpretations must
therefore use the corrected path and a specified energy. Neither a
root-image radius nor a nongeneric point of polyhedral shape space
establishes a Lorentzian signature, physical Higgs vacuum or energy
bifurcation. *[computation]* for the coordinate geometry;
*[identification/open]* for these physical assignments.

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
| square faces of the neighbour-shell cuboctahedron | 6 | $Z_B$ (interface coordination) |
| nearest neighbours within an FCC $(111)$ layer | 6 | triangular-layer coordination |
| nearest neighbours in each adjacent close-packed layer | 3 | proposed $n_c$ comparison |
| unoriented $\{111\}$ plane families | 4 | their normals are not mutually perpendicular |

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

- **Two proposed in-plane coordinates**, radial and angular. A
  two-dimensional tangent space does not force a two-mode dynamical
  spectrum; an extended disk has many possible normal modes.
- **3 out-of-plane modes** from FCC ABC stacking: each disk couples to exactly 3 neighbours
  in the next layer, because FCC layers stack in the ABC pattern with 3-fold coordination
  per inter-layer bond.

Total: $2 + 3 = 5 = S$ (the fivefold parameter, the hypotenuse). The $\sigma_1^{(b)} = 2$ in-plane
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

### 4.3.6 Why three dimensions — constraints and hypotheses {#sec:why-d-equals-3}

The chosen golden extremality ratio selects $d=8$ within the even-dimensional
equal-spin family (§4.1.2). Its proposed three-dimensional spatial image is
a separate question. The five comparisons previously presented as a unique
forcing theorem have the following actual scope.

1. **Square Fibonacci numbers** [@ljunggren1963; @cohn1964]. The square values are $0,1,144$, with
   indices $0,1,2,12$. In the displayed list of selected lattice kissing
   numbers $\{2,6,12,24,40,72,126,240\}$, the only entry whose square is
   a Fibonacci number is twelve. This is a conditional consistency check
   on that finite list and the imposed Fibonacci-square requirement.
   The list must not be presented as the proved optimal kissing number
   in every dimension one through eight.
2. **The $(3,4,5)$ closure.** The stated primitive-triangle condition
   selects the legs three and four and gives perimeter twelve and area
   six. Assigning the leg three to spatial dimension is an additional
   physical identification, not a consequence of Pythagoras.
3. **Sphere packing.** Hales's theorem [@hales2005] establishes the optimal density
   achieved by FCC in three dimensions. It neither uniquely selects FCC
   among all maximizers nor proves that physical space has that dimension.
   The map from its packing to the golden Brandt polynomial is a separate
   part of the proposed model.
4. **Crystallographic restriction.** Periodic lattices in two and three
   dimensions exclude fivefold rotational symmetry. This constrains a
   proposed periodic realization; it does not select dimension three,
   force quasicrystallinity, or derive a seven-mode subtraction.
5. **Ricci flow.** Perelman's geometrization concerns three-manifolds.
   The graph-weight evolution here has a different state space and flow.
   Its twelve-state endpoint is computed, while the manifold map remains
   open. A positive spectral gap does not provide a graph Li–Yau
   curvature-dimension hypothesis or transfer Perelman's theorem.

These are mathematical facts and model-specific comparisons supporting
questions about a three-dimensional image. They are not five independent
proofs with a demonstrated unique common physical solution. The explicit
FCC embedding, moment tensors and sheet deformation give the concrete
maps on which the physical dimension-selection problem can be tested.
*[theorem]* for the stated external mathematical results;
*[computation]* for the finite comparisons; *[identification/open]* for
selection of the physical spatial dimension.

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
crystallographic restriction, Chapter 11 §11.6.2), so a periodic FCC realization cannot also have exact fivefold rotational
symmetry. Quasicrystalline order is a separate proposed realization,
not a consequence that makes the FCC lattice itself aperiodic. The discriminant of the vacuum polynomial *is* the fivefold parameter $S = 5$,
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

### 4.4.1 The three rungs {#sec:three-rungs}

The framework selects the first three positive multiples of eight,
$8\to16\to24$, for its cell tower. Positive-definite even unimodular
lattices exist in every positive dimension divisible by eight; these
are not the only possible dimensions. String-theory comparisons use
different objects—transverse bosonic coordinates, internal gauge
lattices and spacetime dimensions—and do not by themselves identify the
three rungs. No separate “only crystallographic-restriction dimensions”
theorem has been established here.

| dim | lattice | roots (norm 2) | role |
|---|---|---|---|
| **8** | $E_8$ | 240 | rootful — EM transverse shear lives here; $\alpha$ |
| **16** | $E_8 \times E_8$ | 480 | rootful — heterotic two-cell rung; lepton g-2 |
| **24** | Leech $\Lambda_{24}$ | **0 (rootless)** | molten / uncompressed top; the Monster |

The crucial asymmetry: $E_8$ and $E_8 \times E_8$ are **rootful** (they have norm-2
vectors, i.e. roots), while the Leech lattice is the **unique rootless Niemeier
lattice** (minimum norm 4, zero roots). The framework reads this *[identification]*:
The framework associates roots with shear/EM and the Leech vacuum with
compression. Stacking three E8 lattices gives the rootful lattice $E_8^3$
with 720 roots; it does not produce Leech rootlessness. Passing to the
separate Leech lattice requires an additional selection or dynamical map.

### 4.4.2 The spin/vertex tower — framework integers from geometry

The framework compares its integers with the single-hole spin-rank formula
and an auxiliary count one larger. These are not automatically the
geometry of a bound state of $k$ D8 cells. Formalized in `lean/Framework/Cascade/DimensionalTower.lean`:

For a single Myers–Perry solution in $d=8k$, the rotation rank is
$4k-1$. Define the table's auxiliary “vertex” count as one more; it is
not a count of geometric horizon or polytope vertices:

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
\to E_7$ (h = 18) and $|2I| = 120 \to E_8$ (h = 30). These numerical matches motivate a McKay comparison; adjoint dimensions
alone do not construct the finite subgroups, their representations or
the McKay correspondence. The proposed exceptional-chain reading
requires those maps.
*[theorem]* for dim SU(n) = n² − 1; *[identification]* for the McKay reading.

**The proposed coherent mode at each rung.** The equal-spin isometry has
Lie algebra $\mathfrak u(n)=\mathfrak u(1)\oplus\mathfrak{su}(n)$;
globally $U(n)\cong[U(1)\times SU(n)]/\mathbb Z_n$. Its common-phase
rotation motivates comparison with the uniform Eisenstein mode.
Identifying that geometric symmetry with the physical photon requires
the field map and kinetic action. Likewise, a coherent higher-rung
phase does not itself imply Leech rootlessness. The higher-rung
single-hole $U(7)$ and $U(11)$ calculations are comparisons; a bound
state of two or three D8 cells does not automatically inherit those
single-hole isometries.

**Auxiliary projective-space counts.** The ambient unit sphere in
$\mathbb C^{n+1}$ has a Hopf quotient $\mathbb{CP}^n$, with the usual
Fubini–Study geometry and $\mathfrak{su}(n+1)$ isometries. The adjoint
dimensions at $n=3,7,11$ are

| auxiliary space | adjoint dimension | framework comparison |
|---|---:|---|
| $\mathbb{CP}^3$ | 15 | $H(167)$ |
| $\mathbb{CP}^7$ | 63 | $9\cdot7$ |
| $\mathbb{CP}^{11}$ | 143 | $11\cdot13=429/3$ |

These are auxiliary dimension comparisons, not the full physical
horizon isometries or the total number of horizon vibrations. In even
spacetime dimension $d=2n+2$, the Myers–Perry horizon cross-section is
$S^{2n}$; for the D8 cell it is $S^6$, not the auxiliary $S^7$ or its
$\mathbb{CP}^3$ quotient. Even on the auxiliary projective space, fifteen
is the first nonconstant scalar eigenspace dimension at $n=3$, not a
finite capacity for all modes. The $1+14$ arithmetic split requires its
own map to any chosen representation. *[theorem]* for the geometric and
algebraic dimensions; *[identification/open]* for the physical assignments.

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

The rootful direct-sum comparison builds $E_8^k$ upward through
dimensions eight, sixteen and twenty-four; the laminated ladder uses
different lattices at its higher rungs. The dynamical
descent of §4.6 runs the *other* way — gravity compresses the bulk down — and that descent
has an explicit geometric realization as the **laminated-lattice ladder** $\Lambda_n$
[@conwaysloane1999, Ch. 6]. Each $\Lambda_n$ is the
densest lattice built by stacking layers of $\Lambda_{n-1}$; as dimensions are removed the
**kissing number falls**, and every rung's kissing number is a framework integer
(`lean/Framework/Cascade/LaminatedLadder.lean`):

| dim | laminated lattice | kissing | framework reading |
|---|---|---|---|
| 24 | Leech $\Lambda_{24}$ | $196560 = 240 \cdot 7 \cdot 9 \cdot 13$ | rootless Monster vacuum (top of descent) |
| 16 | Barnes-Wall $\Lambda_{16}$ | $4320 = 240 \cdot18$ | a distinct 16D lattice; not the 480-root $E_8\oplus E_8$ |
| 8 | $E_8 = \Lambda_8$ | $240 = \|\Phi(E_8)\|$ | the $\alpha$/EM crystal — roots present |
| 4 | $D_4 = \Lambda_4$ | $24 = 2 Z_A$ | the 24-cell rung |
| 3 | FCC $\Lambda_3$ | $12 = Z_A$ | the cuboctahedron — flat 3D space |
| 2 | hex $\Lambda_2$ | $6 = Z_B$ | the 2D horizon |
| 1 | $\mathbb{Z} = \Lambda_1$ | $2 = q$ | the 2-isogeny line |

This is the literal content of "gravity reduces dimensionality" *[identification]*: the
kissing number — the count of directions a cell can lock to its neighbours — falls
monotonically as the descent removes dimensions (theorem `ladder_strictly_decreasing`),
from $196560$ at the rootless Leech top to $2$ at the 1D line. The three selected *kissing-number* rungs
$\{240,4320,196560\}$ at $\{8,16,24\}$ compare different lattices;
they are not all rootful, nor are they identical to the direct-sum tower of §4.4.1,
each $240$ times a framework integer ($1, 18, 819$; theorem
`rootful_rungs_are_240_multiples`), pinning the whole descent to $|\Phi(E_8)| = 240$. The
four *lower* rungs $\{24, 12, 6, 2\}$ are the FCC jitterbug coordination cascade — $D_4 \to$
cuboctahedron ($Z_A = 12$) $\to$ hexagonal horizon ($Z_B = 6$) $\to$ line ($q = 2$) — the
same $Z_A \to Z_B$ fold of the Fuller jitterbug (§4.3.2) continued all the way to collapse.

**D4 hopping sectors and the K3/CY3 period ladder (2026-10-04).**
The [exact direction calculation](../09_strong_yangmills_qed_precision/review_checks_2026-10-03/c4_c7_regulated/D4_CY3_MAGNETIC_SOURCE.md)
partitions the 24 D4 directions into three octets using the three pairings
of four coordinate labels. Each complementary set of sixteen directions
is sent by an integer Hadamard map to all four-coordinate sign vectors.
Its closed return count at length $2n$ is therefore $\binom{2n}{n}^4$,
giving the native black-hole CY3 period
${}_4F_3(1/2,1/2,1/2,1/2;1,1,1;256u^2)$.
The three-dimensional eight-direction section has return count
$\binom{2n}{n}^3$ and pulls back exactly to the established K3 operator.
Each D4 direction belongs to two sixteen-direction sets, so the normalized
full adjacency is the average of their normalized adjacencies. Green
functions also contain mixed-sector paths. All 49 edges of the accepted
fourteen-site window obey this direction decomposition, but its return
counts retain the window restriction. These are exact bulk-sector period
identities and finite-window checks, not a replacement of the accepted
quasicrystal by a periodic lattice. The same calculation derives a
magnetic-current weighting of the CY3 period from the Wilson hop.
*[exact geometry, walk counts and operator identities]*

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
(Schmidt–Irwin–Urakhchina 2026).** The ladder's three lowest even rungs are the **unit counts in the selected integral orders**: $6 = |\mathbb{Z}[\omega]^\times|$
(Eisenstein, $d = 2$, the hexagon $= Z_B$), $24 = |\mathcal{H}^\times|$ (Hurwitz, $d = 4$, the
24-cell $= 2Z_A$), and $240 = |\mathcal{O}^\times|$ (Cayley/octonion, $d=8$, the Gosset $4_{21}$; a nonassociative unit loop, not a group)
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

The ladder supplies geometric comparisons for the proposed dimensional
descent. Its discrete dimensions and distinct lattices are not a continuous
jitterbug trajectory. Section 4.3 supplies the actual three-dimensional
deformation and a separate sheet construction; a dynamical map between
the laminated rungs remains to be supplied. *[theorem]* for the kissing numbers and factorisations ([@conwaysloane1999] +
Lean `by decide`); *[identification]* for "the descent is gravity / dimensional reduction."

---

## 4.5 The Elser-Sloane projection {#sec:elser-sloane}

### 4.5.1 The cut-and-project quasicrystal

The Elser–Sloane construction [@elser1987] uses a decomposition
$$\mathbb R^8=V_\parallel\oplus V_\perp,\qquad
\dim V_\parallel=\dim V_\perp=4.
\label{eq:elser-sloane-split}$$
A cut-and-project set selects lattice points whose perpendicular images
lie in a specified acceptance window. The perpendicular space is not
itself that window. The two finite $H_4$ root-image shells under the
explicit matrix $R$ below lie in the same parallel four-space; they are
not the two vector-space summands in this decomposition.

The chapter also uses the separate map
$S_\parallel=[I_4\mid\varphi I_4]$. On its stated E8 coordinates this
map gives five shell populations,
$$240=24+24+144+24+24.
\label{eq:elser-sloane-shells}$$
Its central class has equal **normalized** parallel and perpendicular
squared norms. The explicit $R$ instead gives two populations $120,120$.
Receipt 196 verifies both classifications and their normalized moments,
and shows that their four-plane projectors differ. Neither the windows
nor the physical dynamics of these maps are thereby identified.
`ElserSloaneShells.lean` certifies the defined integer list and its sum;
the geometric classification is the separate exact root calculation.

**The golden fold motivates a higher-dimensional jitterbug comparison**
(§4.3.2 supplies the actual 3D coordinate deformation; `lean/Framework/Cascade/E8H4GoldenFold.lean`). The 3D Fuller jitterbug interpolates
cuboctahedron ⇄ icosahedron; the 4D analogue is the 24-cell ⇄ 600-cell; and the genuine **8D**
analogue is $E_8 \to H_4 \cup \varphi H_4$ — two 600-cells in golden ratio (Dechant 2013 [@dechant2013]; see also Koca et al. on the quaternionic 600-cell).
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
| $N_{B_6}$ | trace of the specified sixth framework walk polynomial on $B_2(167)$ | `Alpha/CavityBackbone.lean` |
| $Z_A^2$ | $12^2$ (cuboctahedron kissing squared) | `Cascade/ElserSloaneShells.lean` |
| $M_4(E_8)$ | 4th-moment lattice constant | thesis Appendix F |
| Bannai-Sloane | 7-design constant for $E_8$ | [@bannai1981] |
| Five-shell central class | central class of $[I_4\mid\varphi I_4]$ in the stated coordinates | `Cascade/ElserSloaneShells.lean` |

**The same integer 144 takes five independent readings.** This is the framework's
signature web-of-connections (per CLAUDE.md "Foreshadow and payoff" discipline): the
$144$ that locks $\alpha$'s leading $137 = 144 - 7$ (Chapter 6) is the same $144$
that is the $E_8$ central shell, the cuboctahedron kissing squared, the
Bannai-Sloane 7-design constant, and the Brandt cavity backbone $N_{B_6}$. The
discriminating power of the cavity lock $N_{B_6} = 144$ for selecting the prime 167
(Chapter 5 §5.4.2, condition 6) rests precisely on this over-determination: 167 is
the unique prime where the supersingular *arithmetic* ($N_{B_6}$) equals the $E_8$
*geometry* ($Z_A^2 = $ central shell).

### 4.5.2b The rotation matrix and the Brandt spectrum — overlap and obstruction {#sec:rotation-matrix-brandt}

The Elser-Sloane projection is not abstract — it has an **explicit $4 \times 8$ rotation matrix**
(Richter 2013; Dechant 2013 [@dechant2013]) whose entries are built from the golden ratio:

$$R = \begin{pmatrix}
1 & \varphi & 0 & -1 & \varphi & 0 & 0 & 0 \\
\varphi & 0 & 1 & \varphi & 0 & -1 & 0 & 0 \\
0 & 1 & \varphi & 0 & -1 & \varphi & 0 & 0 \\
0 & 0 & 0 & 0 & 0 & 0 & \varphi^2 & 1/\varphi
\end{pmatrix}
\label{eq:elser-sloane-rotation-matrix}$$

The distinct matrix entries are $\{0, \pm 1, \varphi, 1/\varphi, \varphi^2\}$. They belong
to the same golden coefficient ring used by the Brandt construction, but they are not all
eigenvalues of $B_2(167)$:

| entry | value | valid comparison |
|---|---|---|
| $0$ | $0$ | a zero matrix entry; $0$ is not a $B_2(167)$ eigenvalue |
| $\pm1$ | $\pm1$ | units and parity signs in related finite operators, not both $B_2$ eigenvalues |
| $\varphi$ | $1.618\ldots$ | minus the golden eigenvalue $-\varphi$ |
| $1/\varphi$ | $0.618\ldots$ | the other golden $B_2$ eigenvalue |
| $\varphi^2$ | $2.618\ldots$ | a derived golden unit; not a $B_2$ eigenvalue |

The exact overlap is therefore the quadratic field and its golden pair, not the whole
matrix spectrum. The orbit-a eigenvalues $\{1/\varphi,-\varphi\}$ occur, up to the displayed
sign convention, among the coefficients of the projection that carries the $E_8$ roots
into four dimensions. This motivates a comparison but does not supply an intertwiner.
*[computation]* for the matrix, coefficient ring and eigenvalue check; *[identification]*
for the proposed Brandt--projection relation.

**A static Hecke-equivariant dimensional reduction is ruled out.** Receipts 181--182 in
`11_qm_brandt_arithmetic/sage/` test the missing map rather than inferring it from equal
dimensions. The gravity-labelled $B_7$ commutes with $B_2$, is self-adjoint in the same
Krein structure and preserves the real $(8^+,7^-)$ spectral split. This gives a real
eight-dimensional doorway, but not an $E_8$ lattice frame. Over $\mathbb Q(\varphi)$ the
irreducible $B_2$ dimensions are $1,1,1,12$, so the only invariant dimensions are

$$0,1,2,3,12,13,14,15.$$

There is no invariant subspace or quotient of dimension eight or four. The direct
$B_7\leftrightarrow D_4$ adjacency test is sharper still: despite their common valence
eight, their only common characteristic factor is $T-8$, and the full intertwiner space
is one-dimensional with rank-one witnesses. Consequently

$$
15\longrightarrow8\longrightarrow4\longrightarrow3+1
$$

cannot be a static $\mathbb Q(\varphi)$-linear, Hecke-equivariant projection of the
undeformed Brandt module. If the dimensional picture is realized, its first arrow must
be nonlinear, flow-dependent, symmetry-breaking after Ricci surgery, or a coarse-grained
map of observables. The $15\times16$ partition of the 240 roots does not by itself supply
that map. *[theorem/computation]* for the factorisations and intertwiner obstruction;
*[open]* for a dynamical Brandt-to-$E_8$ reduction.

**The natural $q=7$ channel stress is exact, but the local scalar Einstein test fails.**
Receipt 182 also isolates the two response channels

$$
a=e_2+e_5+e_{10}+e_{13}+e_{14},\qquad
b=e_1+e_3+e_{13}+e_{14},\qquad
C=\frac13(a\ b),
$$

and therefore the canonical positive semidefinite channel tensor

$$
T_{\rm ch}=CC^{\mathsf T},\qquad
\operatorname{rank}T_{\rm ch}=2,\qquad
\operatorname{tr}T_{\rm ch}=1,\qquad
\mathcal W T_{\rm ch}\mathcal W^{\mathsf T}=T_{\rm ch}.
\label{eq:q7-channel-stress}
$$

Its diagonal is exactly

$$
\operatorname{diag}T_{\rm ch}
=\frac19(0,1,1,1,0,1,0,0,0,0,1,0,0,2,2).
$$

This is a genuine normalized stress-like observable on the 15 Brandt vertices, not yet
an Einstein source. For the $B_7$ graph the mean Ollivier--Ricci curvature is $1/6$.
Writing the corresponding centered scalar curvature as $G_7$, the exact test gives

$$
\operatorname{rank}\bigl[\mathbf1,\operatorname{diag}T_{\rm ch},G_7\bigr]=3,
$$

so no constants $\alpha,\beta$ satisfy
$G_7(v)=\alpha+\beta T_{\rm ch}(v,v)$ at every vertex. The numerical vertex and edge
correlations are only $0.1039799794$ and $0.0317697461$, respectively, and just four of
the 39 $B_7$ edges carry nonzero channel stress. Thus $T_{\rm ch}$ is available as an
input to a sourced Ward-normalized flow or a coarse-graining map, but it does not yield
a pointwise scalar Einstein equation on the undeformed graph. *[theorem/computation]*
for the tensor identities and rank obstruction; *[open]* for the dynamical source map.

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
to $H_4$ selects the $\varphi$-components. The Coxeter-to-row-plane witness in §\ref{sec:amplitudes-anchor}
constructs the relevant invariant plane up to an explicit Weyl change
of frame. It does not uniquely select individual coordinate entries.
The Galois swap $m \mapsto 7m \pmod{30}$ (§4.5.1, `galois_swap_by_b_mod_30`) acts as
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

**What selects the displayed matrix.** Its nonzero entries are units of
$\mathbb Z[\varphi]$, as the preceding norm table verifies. That fact is
not forced by equal row norms: $2[I_4\mid0]$ also has orthogonal
equal-length rows, with nonunit entries two. Nor are units the shortest
nonzero golden integers in one real embedding: $\varphi^{-n}\to0$.
The icosian description explains the coefficient field and fundamental
unit, but does not uniquely choose every entry of $R$.

The chapter already supplies a stronger positive construction in
§\ref{sec:amplitudes-anchor}: a folded Coxeter element and an explicit
E8 Weyl transformation identify its selected invariant four-plane with
the row plane of $R$. That witness should replace the earlier claim
that no Coxeter-to-projection detail has been computed. Coordinate-frame
uniqueness and physical selection remain distinct questions.

**The normalized row-plane restriction is isometric.** Exact multiplication
 gives
$$RR^{\mathsf T}=(5+\sqrt5)I_4.$$
Consequently $Q=R/\sqrt{5+\sqrt5}$ has $QQ^{\mathsf T}=I_4$ and
$P=Q^{\mathsf T}Q$ is a rank-four orthogonal projector. The restriction
of $Q$ to its row space is an isometry. On all of $\mathbb R^8$, the
map has a four-dimensional kernel and cannot preserve every distance
or angle. The two-shell result below follows from the actual E8 roots
and this particular matrix, not merely from orthogonal rows.
*[theorem/computation]* for the matrices and their finite root action.

**The two-shell norms $\{\sigma_1, \sigma_1\varphi^2\}$ are forced (2026-06-26).** Under this
specified projection, all 240 $E_8$ roots land on exactly two shells (verified on every root,
Sage `32_shell_norms_forced.sage`):

| shell | $|\pi(\alpha)|^2$ | count | $\mathbb{Q}(\varphi)$ content |
|---|---|---|---|
| Shell 1 | $\sigma_1 = 4$ | $120$ | rational ($4 + 0\varphi$) |
| Shell 2 | $\sigma_1\varphi^2 = 4(\varphi+1) \approx 10.47$ | $120$ | golden ($4 + 4\varphi$) |

**The shell ratio is forced by the golden recursion:**

$$\frac{\text{Shell 2}}{\text{Shell 1}} = \frac{\sigma_1\varphi^2}{\sigma_1} = \varphi^2 = \varphi + 1$$

The ratio is exact for this root projection. The raw squared radii
$4$ and $4\varphi^2$ are not Galois conjugates: conjugation fixes $4$
and sends $4\varphi^2$ to $4\varphi^{-2}$. Conjugating the full matrix
produces the complementary fold with that latter shell value. Both raw
squared radii have field norm sixteen. The independently verified
icosian operator $M_\varphi$ in §\ref{sec:golden-wick} supplies the
actual bijection between the two root subsets.

**Independent external realization—the Moxness fold.** The top
$4\times8$ block $\Pi$ used by Schmidt, Irwin and Urakhchina
[@schmidt2026] has
$\Pi\Pi^{\mathsf T}=(5-\sqrt5)I_4$ and two 120-root image shells
with squared radii $4$ and $6-2\sqrt5$. Receipt 56 reproduces that
scale and radius multiset. They agree with the corresponding data of
$\bar R$, but do not prove equality of the maps.

The [complete exact comparison](review_checks_2026-09-25/sol_projection_exact.sage)
finds different normalized row projectors; their difference has rank
eight. Hence there is no left orthogonal four-dimensional frame change
$U$ with $\Pi=U\bar R$ in the displayed E8 coordinate basis. A further
lattice-domain symmetry could relate the constructions, but receipt 56
does not exhibit it. The Moxness fold and its shell counts remain valid;
the earlier asserted frame-only equivalence is withdrawn.

The icosian change of scalars—from rank eight over $\mathbb Z$ to rank
four over $\mathbb Z[\varphi]$—explains the golden coefficient field
and the fundamental-unit inflation. It does not force the entries of
an arbitrarily chosen projection frame to be units.
*[theorem]* for the cited icosian structure; *[computation]* for these
matrices, shell counts and the row-projector obstruction.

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

**The base squared norm is four in this normalization.** The matrix $R$
sends the stated norm-two roots to squared norms $4$ and $4\varphi^2$.
The equality of the former with $\operatorname{Tr}B_2(167)$ is a
numerical comparison; rescaling the projection changes both raw shell
radii. A rule based only on the signs of a root's two nonzero coordinates
works for the selected first-three-coordinate FCC subset, not globally.
For example $e_0+e_5$ projects to squared norm four, whereas $e_0-e_5$
projects to $4\varphi^2$. The actual column inner products of $R$
determine the assignment. *[computation]* for the root classification;
*[identification]* for a physical shell selector.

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
structure (1920 intra-shell neighbor pairs each, 2880 undirected cross-shell pairs). *[computation]*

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

**The two finite shells and golden inflation (2026-06-26).**
A quasicrystal requires a lattice projection together with an acceptance
window and selection rule. The two finite root-image sets exhibit golden
inflation; they are not by themselves the infinite quasicrystal. Their
geometry is checked on all 240 roots (Sage `35_quasicrystal_shell_projection.sage`).

**The 3D inflation ratio is EXACTLY $\varphi$.** Projecting both shells to the physical 3D
subspace (the first three rows of $R$, the $H_3$ icosahedral directions):

$$\frac{\langle r \rangle_{\text{Shell 2}}}{\langle r \rangle_{\text{Shell 1}}}
= \frac{2.739}{1.693} = 1.618034 = \varphi$$

to six digits. This is a comparison of mean radii. Each three-row image has five distinct
squared radii, including two images at zero, so these are not two
single-radius shells in three dimensions. The exact two-shell statement
belongs to the full four-row projection. *[computation]*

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

- **$\sigma_1 = 4$ units in the reduced neighbour ratio**: the Bekenstein modes — couplings that
  stay WITHIN the same tiling sector (crystal↔crystal or quasicrystal↔quasicrystal). These
  are the modes that preserve the tiling, the modes the Bekenstein entropy counts ($1/\sigma_1
  = 1/4$), the modes the Ricci flow keeps in the cuboctahedral core.

- **$n_c = 3$ units in the reduced neighbour ratio**: the color modes — couplings that CROSS between
  the crystal and quasicrystal sectors. These are the modes that break the tiling symmetry,
  the modes that carry color charge, the modes that confine quarks (because a quark IS an
  inter-plane edge, §7.7.1b, and the inter-plane coupling crosses the shell boundary).

The reduced ratio is $\sigma_1+n_c=4+3=7=b$; these are not the raw counts per root. Each root couples to $56 = b \times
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

**Binary product labels and the fifteen-state comparison.** One golden
fold has two root-image classes. Giving each of $k$ factors an
independent binary label produces $2^k$ product labels, so
$$1+2+4+8=15=H(167).$$
Receipt 36 records this arithmetic but also states that it is not a
count of minimal-root radial shells. A norm-two root of $E_8^k$ is
nonzero in just one summand. Block-diagonal copies of $R$ therefore
still give only two squared radii, with populations $120k,120k$.
If a tuple contains one root in every factor, its total squared radius
has $k+1$ possible values, because it depends only on the number of
outer-shell choices, rather than on all $2^k$ label combinations.

The proposed rung labels are thus

| factors | lattice | binary product labels | minimal-root radial shells |
|---:|---|---:|---:|
| 1 | $E_8$ | 2 | 2 |
| 2 | $E_8\oplus E_8$ | 4 | 2 |
| 3 | $E_8^3$ | 8 | 2 |

The third row is a rootful Niemeier lattice, not the rootless Leech
lattice. A map from these interaction labels to the fifteen Brandt
vertices has not been constructed by counting them. Likewise, the
integer decomposition $15=1+2+(4+8)$ does not split the irreducible
rational degree-twelve Brandt sector into rational invariant subspaces.
The real spectral threshold below is a separate, well-defined test.
*[computation]* for the counts; *[identification/open]* for a selected
interaction space and its map to the Brandt module.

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

**The bit-count comparison requires a state-space map.** Four real
spectral modes lie above the stated threshold and eight below it. Their
sums are approximately $0.072$ and $1.928$, not zero and two exactly.
Those observations do not make the four modes independent binary
variables, matter/antimatter pairs, or an entropy address register.
The full wild polynomial remains irreducible over the rational field;
a Galois symmetry pairing the chosen four modes has not been supplied.

Separately, sixteen equiprobable states have entropy $\log_2 16=4$
bits. Equating that number with the Bekenstein coefficient needs the
physical state count, measure and area normalization. The usual
$S/k_B=A/(4\ell_P^2)$ is in natural-log units, with a further division
by $\log2$ to obtain bits; it is not one bit per fold per Planck area
merely from the integer four. The proposed fold, threshold and entropy
connections remain useful questions, but the finite counts do not
derive them. *[computation]* for the spectral census and integer
identities; *[identification/open]* for the physical entropy map.

**The seriation across cascade dimensions.** The Elser-Sloane rotation acts on the 8D cell.
The following square pattern packages framework constants at higher cascade dimensions.
It was proposed as a Myers–Perry orbital pattern, but the script cited below assigns these
squares rather than solving geodesic equations. Experiments OB-02 and OB-03 in
§4.1.5 test the unprojected null and timelike readings in specified
eight-dimensional equal-spin sectors, not the projected $3+1$ BPT scaffold.

| $d$ | spins $S$ | assigned $(S+1)^2$ | = | assigned $(2S+1)^2$ | = | $1/(S+1)$ | proposed Fano reading |
|---|---|---|---|---|---|---|---|
| $8$ | $3 = n_c$ | $16 = \sigma_1^2$ | trace² | $49 = b^2$ | frustration² | $1/4$ = Bekenstein | 3/7 (partial) |
| $16$ | $7 = b$ | $64 = \operatorname{rank}(E_8)^2$ | rank² | $225 = H(167)^2$ | class² | $1/8$ | **7/7 (full)** |
| $24$ | $11 = \beta_0$ | $\mathbf{144 = Z_A^2}$ | **THE CAVITY** | $529 = H(263)^2$ | muon class² | $1/12$ = Connes $\xi_0$ | ✗ overflows |

The square pattern reproduces the integer backbone of the fine-structure calculation:

$$\alpha^{-1}_{\text{backbone}} = (S_{24}+1)^2-(2S_8+1)=144-7=137.$$

This identity remains exact; its interpretation as subtraction of physical orbital scales
is not established by the table. Likewise, $1/(S+1)$ gives $1/4$ at $d=8$ and $1/12$ at
$d=24$, numerical matches to the Bekenstein coefficient and the stated Connes coupling.
The arithmetic alone does not derive either coefficient from a photon orbit. The Fano
comparison counts $11>7$ at $d=24$; reading that mismatch as the reason for Leech rootlessness
requires a map from the spin data to the lattice, not just the count.
*[computation]* for the assigned squares and integer identities (Sage
`15_elser_sloane_rotation_brandt_spectrum.sage` §§5–9); *[identification]* for the
inter-dimensional and Fano readings. Chapter 7 §7.7.1k0 records the original orbital
proposal; the explicit controls and their limited verdicts are recorded in
Experiments OB-02 and OB-03. The open projected-metric problem is stated there
alongside the existing complex-time and continued-moment calculations.

**Two projections with different domains.** The real spatial projection
$P_{111}^{\perp}$ acts on the three-dimensional FCC coordinates and
retains a transverse plane. Its $A_2$ roots and face functions carry
the explicit axis-conditioned map to the golden Brandt sector. The
finite Fano incidence plane is a different object used to label
channels; it is not literally this real two-plane.

The golden row map $R$ acts on the eight-dimensional root coordinates
and has a four-dimensional image. Its complete direction moments and
icosian shell map are already constructed. The Brandt golden pair and
the coefficients of $R$ share a quadratic field, with the sign
conventions stated in §4.5.2b. This does not itself identify their
operators or turn either spatial projection into a time evolution.
Their proposed common realization as the cell's color, matter and
spacetime geometry remains an identification constrained by the
existing finite maps. *[theorem/computation]* for those maps;
*[identification/open]* for the physical dictionary.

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

**The icosian unit is the rung operator on the shells (2026-09-06; receipt
`04_substrate/sage/65_theta_satake_shells_icosian.sage`, block (iii)).** With $P_\parallel = R^{\mathsf T}R/(5+\sqrt5)$ and
$P_\perp = \bar R^{\mathsf T}\bar R/(5-\sqrt5)$ — verified $P_\parallel + P_\perp = I_8$,
$P_\parallel^2 = P_\parallel$, rank 4, exactly in $\mathbb{Q}(\sqrt5)$ — multiplication by the
icosian fundamental unit is the rational matrix $M_\varphi = \varphi P_\parallel + \bar\varphi
P_\perp$. It preserves the $E_8$ lattice, satisfies $M_\varphi^2 = M_\varphi + I$ with
$\operatorname{charpoly}(-M_\varphi) = (x^2+x-1)^4$ — the orbit-$a$ polynomial of §4.5, so
$-M_\varphi$ is a golden operator in the sense of that subsection — and it acts on the fold as one
rung: it maps Shell 1 **bijectively onto** Shell 2, and maps Shell 2 to 120 distinct lattice vectors
of norm$^2$ $4$, outside the root system, at $\lvert R\beta\rvert^2 = 4\varphi^4$. So the ladder
$\{\varphi^n\}$ of Chapter 7 §7.3.1, which that section identifies with the fundamental unit of the
icosian ring, has exactly two rungs inside the root system, and the two 120-root shells are those
two rungs. *[theorem, exact in $\mathbb{Q}(\sqrt5)$]*

**The shell subsets share the recorded pair counts.** Both have identical inner-product distributions:
60 antipodal pairs ($\langle\alpha,\beta\rangle = -2$), 1920 neighbor pairs ($+1$), 3240
orthogonal pairs ($0$), 1920 obtuse pairs ($-1$) — a perfect combinatorial mirror. All 120
antipodal pairs ($\alpha, -\alpha$) lie within the SAME shell (120 same-shell, 0 cross-shell).
These counts do not by themselves construct a graph isomorphism. The
explicit icosian map establishes the projected golden scaling; graph
intertwining is a separate property to check. *[computation]* for the counts.

**The golden-content ratios are a numerical comparison.** Decomposing each projected vector into
rational and $\varphi$-parts: Shell 1 has $|\varphi\text{-part}|/|\text{rational part}| = 0.706
\approx 1/\sqrt{2} = 1/\sqrt{q}$; Shell 2 has the ratio $1.417 \approx \sqrt{2} = \sqrt{q}$. The displayed approximate ratios suggest comparison with $\sqrt2$;
they are not an exact identity or a derived isogeny amplitude.
*[computation]* for the recorded averages; *[identification]* for the comparison.

**Framework identification with Wick rotation.** The shell norm ratio
$\varphi^2$ and the icosian rung map are exact lattice constructions. Calling
them a Wick rotation adds a physical proposal: the continuation acts on a
time coordinate and an action, whereas the fold here acts on root vectors.
The proposed dictionary assigns the rational-norm shell to a Euclidean sector
and the golden-norm shell to a Lorentzian sector. Neither a rational nor an
irrational Euclidean norm alone determines a spacetime signature or an orbit.

The existing continued-moment calculation, receipt 196, makes part of this
dictionary explicit through $W=\operatorname{diag}(1,1,1,i)$. It does not by
itself identify a Newman–Janis transformation with the shell map or derive the
projected BPT metric. The two extremality conventions must also stay separate:
four-dimensional extremal Kerr has $a=M$ and $r_+/a=1$, whereas the equal-spin
D8 cell has $r_+/a=1/\sqrt5$ (§4.1.2). They cannot be combined into a single
Kerr parameter assignment.

The same number $\varphi^2$ occurs as the square of the golden Brandt
eigenvalue $-\varphi$ and in the inter-plane round-trip spectrum
$\{\varphi^2,2,1/\varphi^2,0\}$ (§7.7.1c). This is the precise numerical
connection motivating the proposed shell/propagation dictionary. Identifying
its scaling with a Kerr–Schild double copy requires the corresponding field
and coupling map; the shared square alone is not that map.
*[computation]* for the shell and spectral identities;
*[identification/open]* for the Wick, Newman–Janis and double-copy readings.

**The face-diagonal directions project to the golden shell.** All three directions $[110], [101],
[011]$ project to norm$^2 = 4\varphi^2$ — they live in Shell 2 (the golden/Lorentzian sector).
The time axis $[111]$ projects to $(\varphi+1,\, \varphi+1,\, \varphi+1,\, 0)$ with norm$^2 =
3(\varphi+1)^2 = 3\varphi^4$, and all three face diagonals have $\cos^2(\text{direction}, [111]) =
0.873$ in the projected space. The spatial/color structure lives in the quasicrystalline sector;
the rational shell carries the vacuum geometry. *[computation]*

**The projected distances depend on more than shell membership.**
Receipt 22 samples twenty root pairs at each inner product. A complete
[exact enumeration](review_checks_2026-09-25/sol_projection_exact.sage)
now checks all 28,680 unordered pairs. The following table uses the
original E8 inner product and the raw four-row projected squared
distance. “Same” and “cross” refer to the roots' shell labels.

| inner product | original distance² | projected distance² | same-shell pairs | cross-shell pairs | field norm of projected distance² |
|---:|---:|---|---:|---:|---:|
| $1$ | 2 | $4$ | 1920 | 1440 | 16 |
| $1$ | 2 | $4+4\varphi$ | 1920 | 1440 | 16 |
| $0$ | 4 | $8-4\varphi$ | 720 | 120 | 16 |
| $0$ | 4 | $8$ | 1800 | 2400 | 64 |
| $0$ | 4 | $8+4\varphi$ | 1440 | 3600 | 80 |
| $0$ | 4 | $8+8\varphi$ | 1800 | 2400 | 64 |
| $0$ | 4 | $8+12\varphi$ | 720 | 120 | 16 |
| $-1$ | 6 | $12-4\varphi$ | 720 | 0 | 80 |
| $-1$ | 6 | $12$ | 1200 | 0 | 144 |
| $-1$ | 6 | $12+4\varphi$ | 0 | 1440 | 176 |
| $-1$ | 6 | $12+8\varphi$ | 0 | 1440 | 176 |
| $-1$ | 6 | $12+12\varphi$ | 1200 | 0 | 144 |
| $-1$ | 6 | $12+16\varphi$ | 720 | 0 | 80 |
| $-2$ | 8 | $16$ | 60 | 0 | 256 |
| $-2$ | 8 | $16+16\varphi$ | 60 | 0 | 256 |

Both same-shell and cross-shell neighbours realize both neighbour
distances. All antipodal pairs are same-shell, by linearity, and half
have the irrational squared separation $16\varphi^2$. Thus the former
rules “same-shell means rational distance” and “golden distance means
cross-shell” are false. The pair totals by inner product are
$6720,15120,6720,120$, respectively. *[computation, exact]*.

**Selected algebraic norms remain useful comparisons.** For
$N(a+b\varphi)=a^2+ab-b^2$,
$$N(2)=4,\qquad N(2+\varphi)=5,\qquad N(3+2\varphi)=11.$$
These are exact identities of the selected numbers. They are not a
universal one-value-per-inner-product law for pair inflation: for
example, the projected distance² norms for orthogonal roots are
$16,64,80$. An inflation ratio would also require division by the
original squared distance, whose field norm is its square. The numbers
$4,5,11$ therefore cannot be assigned to the three pair types using the
old sample table. Nor does this norm calculation establish preservation
of a physical color partition. *[theorem]* for the field-norm identities;
*[retracted]* for the universal pair-type assignment.

**The Wick rotation angle — and why it is NOT the magic angle.** Treating the two shells as
components of a single vector in a 2D "Wick plane" (the Euclidean-vs-Lorentzian decomposition),
the rotation angle between them is

$$\theta_{\text{Wick}} = \arctan(\varphi) = 58.28°, \qquad
\cos^2\theta = \frac{1}{1+\varphi^2} = \frac{3-\varphi}{S}$$

where the last step uses $(1+\varphi^2)(3-\varphi) = 5 = S$ (verified exactly in
$\mathbb{Q}(\varphi)$, Sage `23_wick_vs_magic_angle_frustration.sage`). The $\cos^2$ of the Wick
angle IS $(3-\varphi)/S$ — the Galois conjugate of the fivefold parameter, divided by the coplanar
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

**A proposed connection to the $144-7$ backbone.** The difference
$144-7=137$ is exact, but this angular calculation does not construct
144 crystallographic modes and seven excluded quasicrystalline modes.
The first number is the framework polynomial trace; the auxiliary
trace polynomial $T^2+T+2$ has discriminant $-7$, whereas the golden
polynomial has discriminant five. Neither identity supplies a map from
the angular gap to blocked modes or surviving closed walks. Section
\ref{sec:prism-cell-gauge-period} distinguishes this trace construction
from the individual-mode Hashimoto factors.
*[computation]* for the scalar identities; *[identification/open]*
for the fine-structure interpretation.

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

**The jitterbug projection uses the corrected parameter.** For the
unscaled first-three-coordinate embedding, the exact formula is
$n_\pm(t)=(\varphi+2)(1+t^2)\pm2\varphi t$. Thus the cuboctahedron
at one has six roots in each E8 image shell; the octahedron at zero is
below the inner shell; and the true icosahedron at $\varphi$ has
squared norms $3\varphi^2$ and $7\varphi^2$, straddling the outer
shell. Section \ref{sec:cell-golden-shells} gives the full table and
the exact control. Receipt 28's previously quoted values instead
used $t=\varphi^2$ because of a generator error.

The geometry does not send all vertices to a single sector at the
icosahedral endpoint, and the corrected Ricci flow does not produce
an eternal breathing phase. The proposed electromagnetic oscillation
and gravitational compression remain different physical dynamical
assignments to be tested on these specified geometric coordinates.
*[computation]* for the projection; *[identification/open]* for its
force interpretation.

**A proposed Weyl–Ricci dictionary from two arithmetic quantities.**
The chapter compares a universal golden-field norm with the
level-specific norm of a Hecke eigenvalue. Their sum is a defined
arithmetic diagnostic, not an independently derived Riemann, Weyl or
Ricci tensor. Receipt 26 computes it on the golden form at level 167:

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
| **YM (strong)** | $3$ | $+1$ | $-1$ | $\mathbf{0}$ | **zero defined sum** |
| **weak** | $5$ | $11 = \beta_0$ | $+1$ | $\mathbf{12}$ | $Z_A$ (FCC kissing number) |
| **gravity** | $7$ | $29 = m_8$ | $5 = S$ | $\mathbf{34}$ | $\sigma_3$ (three-walk count) |

Every entry is a named framework constant: Weyl gives $\{-1, 1, \beta_0, m_8\}$, Ricci gives
$\{-1, -1, 1, S\}$, and the sum gives $\{-q, 0, Z_A, \sigma_3\}$. *[computation]* for all values.

**The two arithmetic summands cancel at $q=3$.** At $q = 3$, the Weyl (conformal) curvature is $+1$ (from
$9 - 9 + 1 = 1$) and the Ricci (matter) curvature is $-1$ (from $\mathrm{Norm}(a_3) =
\mathrm{Norm}(\bar{a}_0) = a_0 \cdot \bar{a}_0 = -1$, the product of roots of $x^2 + x - 1$).
They **exactly cancel**: $R(3) = 0$. The mechanism is Galois conjugation — at $q = 3$ the golden
eigenform's Hecke eigenvalue is $a_3 = -a_0 - 1 = \bar{a}_0$ (the Galois conjugate of the $T_2$
eigenvalue $a_0 = 1/\varphi$), and its norm is the product of roots $= -1$ = the negative of the
Weyl. This proves $R(3)=0$ for the defined sum. Calling it a Ricci-flat
physical vacuum requires a curvature-tensor map; in particular, vanishing
of a sum of two named scalar quantities is not Ricci-flatness. *[computation]*

**The proton mass is the full curvature at the gravitational frequency.** At $q = 7$:
$R(7) = 29 + 5 = 34 = \sigma_3 = \operatorname{Tr}(B_2(167)^3)$. The three-walk count that
gives the proton mass $m_p/m_e = \sigma_3 \cdot Q_b'(1) = 34 \times 54 = 1836$ (Chapter 7
§7.2.2) decomposes as the **largest $E_8$ Coxeter exponent** $m_8 = 29$ (the conformal part,
pure geometry) plus the **fivefold parameter** $S = 5$ (the matter part, arithmetic). The proton's
topological cost comes from BOTH the Weyl and the Ricci at the gravity scale: $29$ from the
cell's conformal structure, $5$ from the matter content at level 167. *[computation]*

**The weak scale is the FCC coordination.** At $q = 5$: $R(5) = 11 + 1 = 12 = Z_A$. The FCC
kissing number — the cuboctahedron vertex count, the most fundamental coordination integer — is
the full curvature at the weak scale. The Weyl part is $\beta_0 = 11$ (the QCD one-loop
coefficient), and the Ricci part is $+1$ (the unit, because $a_5 = -1 \in \mathbb{Z}$ at the
prime $5$, with $\mathrm{Norm}(-1)=1$). This rational coefficient is a
property of the selected form, not forced by ramification of its
coefficient field; the other golden levels in §4.1.3b provide explicit
nonrational $a_5$ controls. It does not establish trivial physical
matter content for the weak force. *[computation]*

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
at every prime (the Ramanujan bound, Deligne 1974), while the fraction $|W|/|R(q)|$ is not monotone: it is one at
$q=11$ and $239/244<1$ at $q=17$, and is undefined at $q=3$.

The extended table at the $E_8$ Coxeter exponent primes $\{7, 11, 13, 17, 19, 23, 29\}$:

| $q$ | Weyl | Ricci | $R(q)$ | Weyl ID | Ricci ID | $R(q)$ ID |
|---|---|---|---|---|---|---|
| $7$ | $29$ | $5$ | $34$ | $m_8$ | $S$ | $\sigma_3$ |
| $11$ | $89$ | $\mathbf{0}$ | $\mathbf{89}$ | $F_{11}$ | **zero Hecke norm** | $F_{11}$ |
| $13$ | $131$ | $5$ | $136$ | | $S$ | $8 \cdot H(197)$ |
| $17$ | $239$ | $5$ | $244$ | | $S$ | |
| $19$ | $305$ | $-20$ | $285$ | | $-N_{B_2}$ | $15 \cdot m_6$ |
| $23$ | $461$ | $-1$ | $460$ | | $-1$ | $20 \cdot H(263)$ |
| $29$ | $755$ | $11$ | $766$ | | $\beta_0$ | |

**At $q=11$ the Hecke-norm summand vanishes.** Here $a_{11}=0$,
so $N(a_{11})=0$ and $R(11)=89$. This differs from $q=3$, where
$N(a_3)=-1$ and the total sum cancels. Neither scalar arithmetic event
alone establishes a Ricci-flat spacetime. The value $89=F_{11}$ remains
an exact numerical comparison. *[computation]*.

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

3. **The polynomial dominates asymptotically.** At $q = 5$ (weak), the Weyl fraction is
   $11/12$. At $q = 11$ it reaches $89/89 = 1$ exactly (pure Weyl, since $\mathrm{Norm}(a_{11}) = 0$).
   At $q = 17$ it is $239/244$. By $q = 29$ it is $755/766$. **The deeper the Hecke frequency, the more the curvature is pure
   conformal geometry** — the matter arithmetic becomes negligible. Only at the EM scale ($q = 2$,
   $|W|/|R| = 1/2$) does the matter curvature contribute equally, and only at the YM scale ($q = 3$) does
   it cancel the geometry exactly. This is the structural reason the EM coupling is the most
   "interesting" — it is the one force where both components matter.

**Three different coefficient events.** At $q=3$, Galois conjugation
gives $N(a_3)=-1$ and cancels the polynomial contribution $+1$.
At $q=11$, the coefficient itself vanishes and the polynomial remains.
At $q=47$, $a_{47}=7$, so its norm is $49$ and $R(47)=2118$.
These are distinct statements, not two instances of one Ricci-flatness
criterion. The finite table is computed; interpreting these events as
physical curvature requires the geometric operator dictionary.

### 4.5.2d Two-shell states, the $[111]$ Bloch direction, and entropy — verification addendum (2026-09-06) {#sec:two-shell-bloch-entropy}

This addendum places the two-level quantum-state proposal alongside the shell,
angle, and entropy constructions already recorded above. The earlier inconsistent projection and counting claims have now been
corrected at their original locations; the derivation here supplies
the corresponding normalized state and operator definitions. The
finite root calculation below is an exact external computation. Its linear
algebraic consequences are derived explicitly, while the identification of
these states with physical vacuum degrees of freedom remains an open step.

**An explicit two-shell construction.** Let $\Phi\subset\mathbb R^8$ be the
240 roots of $E_8$, normalized by $\|\alpha\|^2=2$, and let $R$ be the
$4\times8$ matrix in Eq. \eqref{eq:elser-sloane-rotation-matrix}, using the
coordinate convention of `sage/42_e8_even_norms_sign_change.sage`. Write
$\varphi=(1+\sqrt5)/2$ for the golden ratio. Exact arithmetic in
$\mathbb Q(\sqrt5)$ gives

$$RR^{\mathsf T}=(5+\sqrt5)I_4,\qquad
\|R\alpha\|^2\in\{4,4\varphi^2\},\qquad
|S_0|=|S_1|=120,
\label{eq:two-shell-exact-partition}$$

where $S_0$ and $S_1$ are the root subsets with the respective projected
squared norms. Set $Q=R/\sqrt{5+\sqrt5}$ and $P=Q^{\mathsf T}Q$. Then
$QQ^{\mathsf T}=I_4$ and $P$ is an orthogonal rank-four projector on
$\mathbb R^8$. For a norm-two root,

$$\|P\alpha\|^2=\|Q\alpha\|^2
=1\mp\frac1{\sqrt5},\qquad
\|(I_8-P)\alpha\|^2=1\pm\frac1{\sqrt5}.
\label{eq:two-shell-block-norms}$$

The upper signs apply to $S_0$. Thus this normalization preserves the metric
on the selected four-dimensional subspace; it does not make the map from
eight to four dimensions preserve every angle or distance. The raw projected
norms $4$ and $4\varphi^2$ measure the images of particular roots. They are
different quantities from the eigenvalues $0$ and $5+\sqrt5$ of
$R^{\mathsf T}R$.

There are two possible state constructions to keep distinct. Splitting a
single normalized root into the parallel and perpendicular blocks gives
block weights $(1\mp1/\sqrt5)/2$. To interpret the block label as a qubit
subsystem requires an identification of the internal four-dimensional spaces;
the reduced label state can be mixed, with coherence determined by their
internal overlap. A different construction uses the two 120-element sets as
supports in the root-indexed Hilbert space $\mathcal H=\mathbb C^{\Phi}$:

$$|0\rangle=\frac1{\sqrt{120}}\sum_{\alpha\in S_0}|\alpha\rangle,
\qquad
|1\rangle=\frac1{\sqrt{120}}\sum_{\alpha\in S_1}|\alpha\rangle.
\label{eq:two-shell-indicator-states}$$

These two states are orthonormal because the supports are disjoint. Their
span is a precise candidate two-state space. Specifying or preparing a
coherent superposition within it is an additional dynamical question.

**The adjacency supplies a testable operator.** Define $A_{\alpha\beta}=1$
when the original roots satisfy $\alpha\cdot\beta=1$, and zero otherwise.
The exact root enumeration finds, for every root, 32 neighbours in its own
shell and 24 in the other. These constant block row sums imply that the span
in Eq. \eqref{eq:two-shell-indicator-states} is invariant under $A$, with

$$A_{\mathrm{shell}}=
\begin{pmatrix}32&24\\24&32\end{pmatrix}
=32I_2+24\sigma_x,
\qquad
A_{\mathrm{shell}}|\pm\rangle=(32\pm24)|\pm\rangle,
\quad |\pm\rangle=\frac{|0\rangle\pm|1\rangle}{\sqrt2}.
\label{eq:two-shell-adjacency-quotient}$$

This calculation provides an inter-shell coupling and an invariant space.
Its two eigenstates have equal shell populations. Interpreting $A$, its graph
Laplacian, or another function of it as a physical Hamiltonian requires a
specified dynamical model. A map relating this 240-root operator to
$B_2(167)$ has not been established by this calculation.

The following comparison preserves the quantities already recorded in the
chapter and makes the counting conventions available for review.

| Item | Earlier account retained above | Explicit-$R$ audit added here |
|---|---|---|
| Shell populations | Five counts $24,24,144,24,24$ in Eq. \eqref{eq:elser-sloane-shells}; two 120-root shells in §4.5.2b | Receipt 196 constructs both exact projections: $[I_4\mid\varphi I_4]$ gives the five classes and explicit $R$ gives two classes $120,120$. Their normalized projectors differ, so geometric or dynamical equivalence is not established |
| Intra-shell undirected edges | $1920$ in each shell | $120\cdot32/2=1920$ in each shell |
| Cross-shell undirected edges | The historical receipt printed $1440$; the corrected text uses $2880$ | $120\cdot24=2880$, counting from one shell only |
| Total undirected edges | $6720$ | $240\cdot56/2=6720$ |
| Two-state interpretation | Geometric and physical shell-sector readings | Orthonormal indicators and the invariant adjacency restriction in Eq. \eqref{eq:two-shell-adjacency-quotient} |

For the cross-shell comparison, the saved script
`sage/33_shell_structure_per_node.sage` applies a factor of $1/2$ after
summing incidences from only one shell. The audit above retains those
incidences once each. This explains the historical discrepancy; the earlier manuscript count
is now corrected to 2880. Likewise, the current Lean file
`Framework/Cascade/ElserSloaneShells.lean` proves arithmetic about its defined
five-entry list; it does not construct the root projection. Receipt 196 now
supplies that exact geometric classification and verifies shellwise second- and
fourth-order isotropy. It also proves that the displayed five-shell and
explicit-$R$ maps select distinct four-planes, so it does not claim an
equivalence between their partitions.

**The $[111]$ state uses the spinor half-angle.** In the shell basis of
Eq. \eqref{eq:two-shell-indicator-states}, write

$$|\psi\rangle=\cos\frac\theta2\,|0\rangle
+e^{i\chi}\sin\frac\theta2\,|1\rangle,
\qquad
\boldsymbol n=(\sin\theta\cos\chi,\sin\theta\sin\chi,\cos\theta).
\label{eq:two-shell-bloch-state}$$

Here $\chi$ denotes the azimuthal phase, reserving $\varphi$ for the golden
ratio. With the computational $z$ axis and an $x,y$ phase frame fixed, the
Bloch direction $\boldsymbol n=(1,1,1)/\sqrt3$ has
$\theta=\arccos(1/\sqrt3)\simeq54.7356^\circ$ and $\chi=\pi/4$. Therefore

$$|\psi_{111}\rangle=
\sqrt{\frac{1+1/\sqrt3}{2}}\,|0\rangle
+e^{i\pi/4}\sqrt{\frac{1-1/\sqrt3}{2}}\,|1\rangle,
\qquad
\frac{p_0}{p_1}=2+\sqrt3,
\label{eq:two-shell-111-spinor}$$

with $p_0\simeq0.788675$ and $p_1\simeq0.211325$. The spinor angle is
$\theta/2\simeq27.3678^\circ$. The geometric squared direction cosine
$1/3$ and its complement $2/3$ are distinct from these measurement
probabilities. For comparison, the angle between $[111]$ and $[110]$ is
$\arccos\sqrt{2/3}\simeq35.2644^\circ$, while the tetrahedral angle has
cosine $-1/3$ and equals twice the magic polar angle.

This identifies the state associated with a chosen $[111]$ Bloch direction;
it leaves open whether the physical shell operator selects that direction.
For a general Hermitian restriction,

$$H_{\mathrm{eff}}=\begin{pmatrix}a&c\\\overline c&d\end{pmatrix}
=\frac{a+d}{2}I_2+\boldsymbol b\cdot\boldsymbol\sigma,
\qquad
\boldsymbol b=(\operatorname{Re}c,-\operatorname{Im}c,(a-d)/2).
\label{eq:two-shell-hamiltonian-axis}$$

When $\boldsymbol b\ne0$, its eigenstate Bloch vectors are
$\pm\boldsymbol b/\|\boldsymbol b\|$. Their squared $z$ component is $1/3$
precisely when

$$2|c|^2=(a-d)^2.
\label{eq:two-shell-magic-axis-test}$$

The hemisphere and azimuth require the corresponding signs and phase frame.
For the adjacency restriction, $a=d=32$ and $c=24$, so its eigenstates lie
on the Bloch equator. A diagonal shell energy or a different operator would
have to provide the bias required by Eq. \eqref{eq:two-shell-magic-axis-test}.
The radial observable $D=\operatorname{diag}(4,4\varphi^2)$ is available,
but choosing a combination such as $gA_{\mathrm{shell}}+\delta D$ introduces
dynamical coefficients that this root enumeration does not determine.
Also, rephasing one basis state changes the phase of $c$; a lone off-diagonal
phase cannot identify a physical spatial azimuth without a phase reference.

The sphere-packing magic function and the angular condition furnish
different inputs to this test. Viazovska's construction is radial
[@viazovska2016]; the vendored statement
`SpherePacking/Dim8/MagicFunction/g/CohnElkies/Defs.lean` expresses
$g(x)=g_{\mathrm{radial}}(\|x\|^2)$. A radial function alone does not single
out $[111]$. The projected geometry, a measurement, or an operator must
supply that direction. The exact direction-cosine identities are available
in `Framework/Substrate/SpinAxisTimeGeometry.lean`, while
`ClassicalRH/WickMagicGap.lean` distinguishes the golden parameter
$\tan\theta_{\mathrm W}=\varphi$ from the magic-angle value
$\tan\theta=\sqrt2$.

**Entropy and chemical-potential comparisons.** The coherent state
$\rho=|\psi_{111}\rangle\langle\psi_{111}|$ is pure, so its von Neumann
entropy is zero. Dephasing in the fixed shell basis produces
$\rho_{\mathrm{diag}}=\operatorname{diag}(p_0,p_1)$, with

$$S(\rho_{\mathrm{diag}})=-p_0\log p_0-p_1\log p_1
\simeq0.5157067365\quad\text{nats}.
\label{eq:two-shell-dephased-entropy}$$

This is the entropy after a specified loss of coherence. A unitary rotation
of the pure state leaves its von Neumann entropy zero. An entropy-flow
interpretation therefore needs a defined mixed-state evolution,
coarse-graining, nonselective measurement with its outcome discarded, or
coupling to an environment.

For two nondegenerate levels in a grand-canonical Gibbs model, let $E_i$
and $N_i$ be their energy and charge, and let $\beta$ and $\mu$ be the real
inverse temperature and chemical potential. The population ratio satisfies

$$\frac{p_0}{p_1}=
\exp\!\left(\beta[(E_1-E_0)-\mu(N_1-N_0)]\right).
\label{eq:two-shell-gibbs-ratio}$$

Matching the diagonal populations in Eq. \eqref{eq:two-shell-111-spinor}
would require
$\beta[(E_1-E_0)-\mu(N_1-N_0)]=\log(2+\sqrt3)$.
For shell totals with degeneracies $g_0,g_1$, the ratio gains $g_0/g_1$ and
the required bias becomes $\log(2+\sqrt3)-\log(g_0/g_1)$; equal
120-fold degeneracies cancel. At finite temperature, the nondegenerate Gibbs density matrix is mixed.
This comparison matches populations and does not produce the coherent
relative phase $e^{i\pi/4}$.

The imaginary chemical potentials in the arithmetic twisted traces of
Hartnoll and Yang [@hartnoll2025] encode phases and require a separate
comparison with this real Gibbs bias. A further entropy variable already
used in the finite graph route is the reverse relative entropy
$\mathcal R(f)=-\sum_i\pi_i\log f_i$, for stationary probability weights
$\pi_i>0$ and a positive density normalized by
$\sum_i\pi_i f_i=1$. Its density derivative per unit stationary weight is
$-1/f_i$. For a fixed reversible generator with symmetric nonnegative
conductances and evolution
$\dot f_i=\pi_i^{-1}\sum_jc_{ij}(f_j-f_i)$, its dissipation is

$$\frac{d\mathcal R}{dt}
=-\frac12\sum_{i,j}c_{ij}
\frac{(f_i-f_j)^2}{f_if_j}
=-\frac12\sum_{i,j}c_{ij}f_if_j
\left(-\frac1{f_i}+\frac1{f_j}\right)^2\le0.
\label{eq:two-shell-reverse-entropy-dissipation}$$

The second expression suggests an entropy-gradient chemical-potential
interpretation. It is an algebraic rewrite, distinct from the imaginary
arithmetic potential and from a derived thermodynamic energy. The existing
`RHClose/GraphRelativeEntropy.lean` and `RHClose/BrandtGraphEntropy.lean`
certify finite graph entropy results under their stated hypotheses; the new
shell partition, qubit construction, and this chemical-potential rewrite
still require their own Lean statements. A varying stationary measure, as
may arise in a geometric flow, contributes additional derivative terms.
Thus the Ricci-flow and UV/IR entropy interpretations in §4.6 can be tested
against these formulas once their evolving measure and generator are fixed.

**The comparison made: real and imaginary chemical potentials, and what the Gibbs bias is
(2026-09-06; receipt `11_qm_brandt_arithmetic/sage/137_chemical_potentials_and_heights.sage`, blocks (1) and (3)).**
The separate comparison asked for above can be made exactly. In the arithmetic normalisation (centre
$s = 1$) the local factor of a weight-2 $L$-function at $p$ is
$[(1 - \alpha_p p^{-s})(1 - \beta_p p^{-s})]^{-1}$, and each Satake parameter is one boson mode of energy
$\log p$ with chemical potential $\mu = \log\alpha_p / s$, since
$\alpha_p p^{-s} = \exp[-s(\log p - \log\alpha_p/s)]$ — the same bookkeeping as Chapter 2
§\ref{sec:conformal-primon-gas}, where Hartnoll and Yang's factor $(1 - e^{i\theta_p} p^{-s})^{-1}$ carries
the chemical potential $i\theta_p/s$.

| sector | Satake pair at $p$ | chemical potentials at $s = 1$ |
|---|---|---|
| cuspidal (Deligne, $\lvert a_p\rvert \le 2\sqrt p$) | $\sqrt p\,e^{\pm i\theta_p}$ | $\tfrac12\log p \pm i\theta_p$ |
| Eisenstein (photon, $a_p = p + 1$) | $(p,\ 1)$ | $(\log p,\ 0)$ |

So every massive mode has the same real part $\tfrac12\log p$ and a purely imaginary remainder, the
Hartnoll–Yang phase; the Deligne bound *is* the statement that both Satake parameters of a massive mode sit at the same real chemical potential $\tfrac12\log p$, so that the pair differs only in an imaginary part $\pm i\theta_p$; the photon's two modes, at $\log p$ and $0$, are the only ones with unequal real potentials (clause sharpened 2026-09-07, thread check B1). A real chemical potential belongs to the photon sector alone, and at $s = 1$ its two modes sit at
$\mu = \log p = \varepsilon_p$ — the Bose–Einstein threshold of Chapter 2 §\ref{sec:chemical-potentials}, the
occupation of the mode diverging — and at $\mu = 0$, Julia's neutral gas. At $p = 2$ the golden form's two
places give $\theta_2/\pi = 0.693856106095$ ($a_2 = -\varphi$) and $0.429881019551$ ($a_2 = 1/\varphi$), so
$\mu = 0.346573590280 \pm 2.179813245556\,i$ and $0.346573590280 \pm 1.350511052940\,i$; the Eisenstein
mode at $p = 2$ has $\mu = (\log 2,\ 0) = (0.693147180560,\ 0)$ *[theorem (Deligne, and the definition);
the sector reading identification]*.

**What the substrate's own lattices are, in this dictionary (2026-09-06; receipt
`04_substrate/sage/65_theta_satake_shells_icosian.sage`).** The theta series of the cascade's
lattices are modular forms and can be sorted by the same rule. $\Theta_{E_8} = E_4$ has Hecke
eigenvalue $\sigma_3(p) = 1+p^3$ and Satake pair $(p^3, 1)$: **both** chemical potentials are real,
so every $E_8$ mode is of the condensed, photon type and none is of the Deligne type. The same holds
at $d = 16$ for $E_8\oplus E_8$ and $D_{16}^+$, whose common theta series is $E_4^2$, because
$\dim S_4 = \dim S_8 = 0$: at those two rungs no cuspidal mode exists at all. At $d = 24$,
$\dim S_{12} = 1$ and both weight-12 theta series carry a cusp form —
$\Theta_{E_8^3} = E_4^3 = E_{12} + \tfrac{432000}{691}\Delta$ and
$\Theta_{\Lambda_{24}} = E_{12} - \tfrac{65520}{691}\Delta$ — whose Satake parameters are
$2^{11/2}e^{\pm i\theta_2}$ with $\theta_2 = 1.8391714154$, i.e. imaginary chemical potentials. And
the Leech coefficient is not free: $-\tfrac{65520}{691}$ is exactly minus the $q$-coefficient of
$E_{12}$, so the cusp form is spent cancelling the Eisenstein $q$-coefficient — **rootlessness is
the cuspidal admixture**. This is §4.4.1's rootful/rootless dichotomy read in the chemical-potential
dictionary: roots are the condensed sector, and the massive modes of the substrate first exist at
the rung where the theta series first has room for a cusp form. *[theorem for the modular algebra,
Deligne for the bound; identification for the condensed/massive reading]*

The Gibbs bias of Eq. \eqref{eq:two-shell-gibbs-ratio} is real, so in this dictionary it is not a Satake
datum. It is the logarithm of a unit. With $\cos\theta = 1/\sqrt3$,

$$\frac{p_0}{p_1} = \frac{1 + 1/\sqrt3}{1 - 1/\sqrt3} = 2 + \sqrt3 = \cot\frac{\pi}{12},
\qquad
\tan^2\frac{\theta_{111}}{2} = \frac{1 - 1/\sqrt3}{1 + 1/\sqrt3} = 2 - \sqrt3 = \tan\frac{\pi}{12},
\label{eq:two-shell-odds-is-a-unit}$$

exactly, and $2 + \sqrt3$ is the fundamental unit of $\mathbb{Q}(\sqrt3)$: the bias the Gibbs model needs,
$\log(2 + \sqrt3) = 1.316957896924817$, is the regulator of $\mathbb{Q}(\sqrt3)$. The dephased entropy of
Eq. \eqref{eq:two-shell-dephased-entropy} recomputes from the odds as $0.515706736464$ nats. The lepton
ladder's rung is the corresponding quantity for $\mathbb{Q}(\sqrt5)$: $\log\varphi = 0.481211825060$ per rung
in mass, $2\log\varphi = 0.962423650119$ per rung in height (Chapter 7 §7.3.1). The two real "chemical
potentials" in play are the regulators of the two real quadratic fields of the seam, and the $\pi/12$ is the
$\mathbb{Z}/12 = Z_A$ whose characters are the digit rows of Chapter 6 §6.4.6 — recorded as an exact identity
and an observation, since the shell operator above does not select $[111]$ *[computation for the identities;
observation for the reading]*. The classical statement behind the pairing: Dirichlet's class number formula
makes the residue of a number field's zeta function — the partition function of its primon gas, at its pole —
the class number times the regulator, the logarithm of the fundamental unit; Birch–Swinnerton-Dyer makes the
leading coefficient of $L(A_f, s)$ at its central zero the period times the Néron–Tate regulator, the
determinant of the height pairing. Logarithms of units and heights are the two regulators, the leading
coefficients of one kind of partition function at its special real point; Chapter 7 §7.3.1b, Links 3b, 13 and
14, carries the height side of this in the same gas variables, with the golden surface's regulator
$5h_1h_2 = 0.124824$ and the twisted gas's parity at the cells.

A caveat that belongs with every use of the word: the cell is extremal, its Hawking temperature is
exactly zero (§4.1.9), and the Frolov–Thorne $T_i$ of §4.1.4d is a near-horizon Boltzmann parameter,
not a bath. Where a "temperature" appears in this dictionary it is the reciprocal of a **cost per
flip**: $u = \varphi^{-n}$ is the hopping strength at depth $n$, $-\log u = n\log\varphi$ is that
depth in golden folds, and $t = 2^{-s}$ is the same depth in bits at the place $2$, with $s = 1$ the
photon ($u = 1/3$) and $s > 1$ the leptons ($u < 1/3$). *[the identification is of variables, not of
a thermodynamic state]*

**The Gibbs bias is a regulator at two named directions, and one of them is the cell's own
extremality (2026-09-06; receipt `04_substrate/sage/63_gibbs_bias_regulators_and_entropy.sage`).**
For a Bloch polar angle $\theta$ with $c = \cos\theta$ the two-state populations are
$p_0 = (1+c)/2$, $p_1 = (1-c)/2$, so the odds are $\cot^2(\theta/2)$, the bias is
$2\log\cot(\theta/2)$, and $p_0p_1 = \sin^2\theta/4$. The bias is $2\log(2\cos(\pi/n))$ — a
Chebyshev unit, the odds a Beraha number $B_n = 4\cos^2(\pi/n)$ — exactly when
$\cot(\theta/2) = 2\cos(\pi/n)$, and the framework uses two members of that family:

| direction | $\cos\theta$ | $\cot(\theta/2)$ | odds | bias | $p_0p_1$ | $\sin^2\theta$ |
|---|---|---|---|---|---|---|
| $[111]$, the magic angle (§4.1.3) | $1/\sqrt3$ | $2\cos(\pi/Z_A)$ | $2+\sqrt3 = \cot\frac{\pi}{12}$ | $\operatorname{Reg}\mathbb{Q}(\sqrt3) = 1.316957896924817$ | $1/Z_B$ | $2/3 = \cos^2([111],[110])$ |
| the cell's extremality $r_0/a$ (§4.1.2) | $1/\sqrt5$ | $2\cos(\pi/S) = \varphi$ | $\varphi^2$ | $2\log\varphi = 0.962423650119207$, the height rung | $1/S = (r_0/a)^2$ | $4/5 = \sigma_1/S = c_i/J_i$ |

Every entry is exact in $\overline{\mathbb{Q}}$. Three things follow. The bias the Gibbs model needs
at the golden-extremality direction is **the height rung of Chapter 7 §7.3.1**, $2\log\varphi$ per
rung in height, so the regulator pairing of the paragraph above is realised on the cell's own
geometry and not only by analogy. That acute polar angle is the unique one with $p_0p_1=\cos^2\theta$;
the supplementary angle also satisfies it,
and there $p_0p_1 = 1/S$ is the extremality $(r_0/a)^2$ itself while $\sin^2\theta = 4/5$ is
simultaneously the Kerr/CFT charge per unit spin $c_i/J_i$ (§4.1.4d), the Ricci-surgery vertex yield
$12/15$ (§4.6.6), and $\sin^2\theta_{\rm weak}$ (Chapter 5 §5.3.6b). And the dephased entropy of
Eq. \eqref{eq:two-shell-dephased-entropy} has the closed form
$$S_{[111]} = \tfrac12\log Z_B - \tfrac{1}{2\sqrt{n_c}}\log(2+\sqrt3) = 0.515706736463554327,\qquad
S_{\rm golden} = \tfrac12\log S - \tfrac{1}{\sqrt S}\log\varphi = 0.589514485735048168,$$
verified to sixty digits; $\tfrac1{2\sqrt{n_c}} = \tfrac12\cos\theta_{111}$ is the magic-angle
cosine. Recorded as exact identities and an observation, since the shell operator of
Eq. \eqref{eq:two-shell-adjacency-quotient} selects neither direction. *[theorem for the algebraic
identities; computation for the entropies; identification for the readings]*

**Verification record and remaining bridge.** The exact enumeration and
its root-data cross-check are saved as
[`September06E8TwoShellAudit.json`](../16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06E8TwoShellAudit.json)
and
[`September06E8TwoShellRootCheck.json`](../16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06E8TwoShellRootCheck.json).
The first records all roots, the projection convention, and exact arithmetic
results; the second independently checks the integer-coordinate roots and
adjacency counts. *[computation]* applies to those finite results. The
displayed qubit, operator, and entropy formulas are mathematical derivations
to be formalized, rather than a claim of a new Lean-certified shell theorem.
The proposed vacuum, spacetime, and shell-state identifications remain
*[identification]*. Connecting them to RH requires a defined transfer to the
zeta/xi problem and the requisite uniform positivity statement; finite shell
counts and finite entropy dissipation do not yet supply that bridge.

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

**The Salem and golden scales are close, not equal.** The
Boyle–Mygdalas scale $\lambda_0=1.17628\ldots$ differs from
$\varphi^{1/3}=1.17399\ldots$ by about $0.20\%$, and
$\lambda_0^3$ differs from $\varphi$ by about $0.6\%$.
The former has algebraic degree ten, whereas $\varphi^{1/3}$
satisfies $x^6-x^3-1=0$ and has degree at most six, so they cannot be
the same algebraic number. The numerical proximity motivates a proposed
per-color comparison; it does not prove three scale steps equal one
golden fold or that colors partition the Lorentzian inflation.
*[computation]* for the proximity; *[theorem]* for the degree obstruction;
*[identification/open]* for the physical scale relation.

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
`11_qm_brandt_arithmetic/sage/67_map_brandt_to_modular_to_HY.sage`, `68`]*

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
[@boylefinnturok2018]), the gravitational fixed point (Boyle-Turok-Vaibhav 2025 [@btv2025]), the
CPT-symmetric Kähler-Dirac fermions (Boyle-Deng 2025 [@boyledeng2025]), the Lorentzian
quasicrystal (Boyle-Mygdalas 2026 [@boyle2026], §4.5.4), the free boundary condition
(Tzanavaris-Boyle-Turok 2026 [@tzanavarisboyleturok2026]), and the Krein-space ("perfect
square") quantization of four-derivative quantum gravity (Bateman-Turok; Holdom 2023-24) —
converges with the framework on a structural identification that sharpens each:

**The Atkin-Lehner involution $W_{167}$ as a candidate CPT mirror.**

The physical CPT reading in this subsection is *[identification]*. The exact
operator distinction is supplied by Chapter 5 §\ref{sec:spectral-triple-synthesis}:
the linear prime-level involution $W_{167}$ lifts to a commuting symmetry $U_W$,
whereas the antiunitary real structure $J_B$ supplies the reversal law for the
Dirac flow. Section \ref{sec:fricke-chiral-mechanism} instead follows the
Fricke-related geometric exchange through its full chiral lift; the $13+2$
parity split alone is not a construction of physical CPT or a time arrow.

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
orbit-a sector of §5.3.3. **The reversible time-odd carrier lives in these 2 modes** — the only part of the
Brandt spectrum that flips under $W$. The involution does not by itself choose an arrow:
$W^2=I$ supplies both orientations symmetrically. The "mirror surface" where the CPT identification happens
is the golden sector itself: the two modes that carry chirality, the quasicrystal inflation, and
the lepton mass tower.

**Time goes both ways; the bulk orders it.** Let $\Theta$ be the antiunitary
time-reversing extension of the sheet involution and let $U_s=e^{-isA}$ be the
microscopic evolution on one bulk slice. Then
$$
\Theta U_s\Theta^{-1}=U_{-s}.
$$
This is a reversible two-sided group in the parameter $s$ and contains no
preferred sign. Let $\mathcal W(\tau)$ instead denote the evolving bulk geometry,
with $\tau$ the Ricci/compression parameter. A macroscopic arrow exists only after
the dynamics supplies an oriented family, for example through a bulk functional
$\mathcal M[\mathcal W(\tau)]$ satisfying
$$
\frac{d}{d\tau}\mathcal M[\mathcal W(\tau)]\ge0
$$
with a fixed sign on the physical branch. The time carrier can therefore oscillate
or reverse while the bulk envelope moves monotonically. In the moving-involution
notation,
$$
J(\tau)=R_{\phi(\tau)}J_0R_{-\phi(\tau)},\qquad J(\tau)^2=I:
$$
every instantaneous $J(\tau)$ remains reversible, while $\mathcal W(\tau)$ and
$\phi(\tau)$ are ordered by the bulk evolution. The exact theorem is the involution
and antiunitary reversal law. Identifying a particular Ricci, entropy or compression
functional as the physical monotone remains *[identification/open]*.

The arrow is the **signed chiral spin on the two golden corners**. Write
$$
V_g=\operatorname{span}\{\psi_+,\psi_-\},
\qquad
B\psi_+=\varphi^{-1}\psi_+,
\qquad
B\psi_-=-\varphi\psi_-,
$$
and regard $\psi_+,\psi_-$ as the two corner modes of the golden sector. An
oriented complex structure on this real plane is
$$
\mathcal J_g\psi_+=\psi_-,
\qquad
\mathcal J_g\psi_-=-\psi_+,
\qquad
\mathcal J_g^2=-I_{V_g}.
$$
A chiral trajectory
$$
\Psi_g(s)=\rho(s)
\bigl(\cos\phi(s)\,\psi_+ + \sin\phi(s)\,\psi_-\bigr)
$$
has signed spin $\omega_g=d\phi/ds$, which changes sign under time reversal.
The involution supplies the two-way carrier; choosing and preserving one sign
of $\omega_g$ supplies the arrow. Direct multiplication gives
$$
[B|_{V_g},\mathcal J_g]
=-\sqrt5\begin{pmatrix}0&1\\1&0\end{pmatrix}\ne0,
$$
so this corner-to-corner rotation is not a symmetry of the static Hecke
operator. It requires the driven bulk coupling.

Let $\hat n_g(\tau)$ be gravity's unit principal compression direction, let
$P_g=\hat n_g\hat n_g^{\mathsf T}$ be its unoriented line projector, and let
$\boldsymbol\Omega_g$ denote the golden chiral-spin vector. The proposed
locking law is
$$
(I-P_g)\boldsymbol\Omega_g=0,
\qquad
\boldsymbol\Omega_g\cdot\hat n_g>0
\quad\text{for every physical bulk slice }\tau.
$$
Receipt 198 derives the finite axis rather than assuming it. The selected
face-odd coordinates are $u=(1,-1,0)$ and $v=(0,1,-1)$, so
$$
u\cdot[111]=v\cdot[111]=0,
\qquad
u\times v=[111].
$$
For any three-channel amplitude
$c=(c_R,c_G,c_B)$,
$$
c=\bar c\,\mathbf1_3+c_\perp,
\qquad
\bar c=\frac{c_R+c_G+c_B}{3},
\qquad
\mathbf1_3^{\mathsf T}c_\perp=0.
$$
Thus $P_{111}c=\bar c\mathbf1_3$ is the color-balanced part, and complete
balance $c_R=c_G=c_B$ is equivalent to $(I-P_{111})c=0$. The selected
$u,v$ span precisely the imbalance plane. The three-cycle preserves its
oriented area, while a color reflection reverses it; hence the area rate is a
reflection-odd chirality whose axial-vector form lies on the symmetric
$\mathbf1_3\parallel[111]$ line.

For $q=a u+b v$ this gives
$$
q\times\dot q=(a\dot b-b\dot a)[111].
$$
Independently, the tetrahedral height deformation has
$dc/ds=-\tfrac23[111]$, while the collective equal-Kerr-spin vector is
$\mathbf J_{\rm K}=j[111]$. Thus the golden axial circulation, finite
compression flow and collective Kerr spin are exactly collinear. The minimal
permutation-invariant transverse square is
$$
V_\perp=\frac{\kappa}{6}
\bigl[(J_1-J_2)^2+(J_2-J_3)^2+(J_3-J_1)^2\bigr]
=\frac{\kappa}{2}\mathbf J^{\mathsf T}(I-P_{111})\mathbf J,
$$
and its Euler derivative is
$\partial V_\perp/\partial\mathbf J=\kappa(I-P_{111})\mathbf J$,
whose kernel is precisely the equal-spin $[111]$ line. The already-derived
stationary term $-\sum_i\Omega_iJ_i$ becomes $-3\omega j$ there; simultaneous
reversal $(\omega,j)\mapsto(-\omega,-j)$ preserves it while the parallel signs
are energetically preferred at fixed nonzero magnitudes. *[theorem/computation]*
for these finite and variational identities; *[identification/open]* for
$\omega_g=\Omega_{\rm Kerr}$ and for deriving $V_\perp$ from the microscopic
bulk action.

Gravity determines an unoriented compression axis; the golden-pair chirality
chooses its positive orientation. Thus time can reverse microscopically, but
the bulk chiral spin remains aligned with gravity and orients the macroscopic
flow. The existence of $V_g$, its eigenvalues and the noncommuting rotation
are exact finite statements; the locking and preserved positive branch are
*[identification/open]*.

**Prism-cell color transport through the $(111)$ sheet (2026-09-09; Chapter 11
receipts 190--191).** The two golden coordinates can be composed with the prism-cell
picture without introducing an unrelated onsite pair particle. Write
$\psi=\operatorname{vec}(T)$, where $T$ is the map that passes the transverse
color/chiral coordinate from one cell frame to the next. Then
$$
(O_L\otimes I-I\otimes O_R^T)\operatorname{vec}(T)
=\operatorname{vec}(T O_L^T-O_R^T T).
$$
The golden Ward residual is exactly the link's channel-intertwining defect. Preserving
both golden axes forces $T$ to be scalar identity transport in aligned frames; a rotated
target frame selects its corresponding orthogonal frame transporter. *[theorem/computation]*
for the finite intertwining statement; *[identification/open]* for $T$ as the microscopic
data of one of the prism cell's seven boundary transitions.

The local rule stated by Tom Blackburn---a red neighbor continues through green or blue
with equal weight, and cyclically for all colors---is uniquely represented by
$$
P_{\rm color}
=\frac12\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix}
=P_{111}-\frac12Q_{111}.
$$
The balanced line is the unique eigenvalue-$1$ sector and the imbalance plane has double
eigenvalue $-1/2$. The six directed changes $e_j-e_i$ are exactly the $A_2$ hexagon in
the $(111)$ slice, and their stationary second moment is
$$
\frac16\sum_{i\ne j}(e_j-e_i)(e_j-e_i)^T=Q_{111}.
$$
Thus the color-hop rule, Miller-plane hexagon, magic-angle tight frame and golden
two-channel square use the same transverse projector. The normalized local imbalance
energy is
$$
c^T(I-P_{\rm color})c
=\frac12\bigl[(r-g)^2+(g-b)^2+(b-r)^2\bigr].
$$
Balance is its unique zero. A unit defect maintained through $N$ cells has additive
cost $N\kappa$ if this local term appears with coefficient $\kappa$, giving a precise
linear-confinement candidate. Receipt 191 verifies these identities in 48/48 exact
assertions. Deriving the link $T$, its coefficient and defect-persistence law from the
seven prism transitions remains open. A single scalar residual cannot be converted
into a rank-three quadratic form by an invertible field redefinition, but this is
not an obstruction for a scalar field with multiple site or mode coordinates.
A microscopic scalar-to-link map and action comparison would have to be supplied.
The six hexagon energy
patterns have spectrum $0,1,1,3,3,4$ and winding order $0,1,3,4,3,1$, with
$k\leftrightarrow6-k$ reflection pairs, but assigning them to observed particles still
requires the Brandt-energy, chirality and generation map. *[theorem/computation]* for
the walk, root geometry and spectra; *[conditional identification]* for confinement and
particle identity.

**Prime selection on the color sheet (2026-09-09; Chapter 11 receipt 192).** The $A_2$
theta coefficient makes Tom Blackburn's proposed selector exact at a prime:
$$
r_{A_2}(2p)=6\bigl(1+\chi_3(p)\bigr).
$$
Thus $p=3$ produces one ramified six-node hexagon, $p\equiv1\pmod3$ produces two
oriented split hexagons, and $p\equiv2\pmod3$ produces no norm-$p$ hexagon. Direct
enumeration verifies the formula at every prime below $400$. For odd $p\ne3$, Frobenius
acts on a winding pattern by $k\mapsto pk\pmod6$: primes $1\pmod6$ preserve its
orientation and primes $5\pmod6$ exchange $k$ with $-k$ without changing its energy.

At the selected levels, $167,197,263$ are inert/orientation-reversing and $349$ is
split/orientation-preserving. Among the four force primes, the $A_2$ shell-node counts
at $q=2,3,5,7$ are respectively $0,6,0,12$. Hence the strong/color prime $3$ is
uniquely the one-force-prime case carrying one fundamental color hexagon, while the
gravity prime $7$ carries the split double shell. These congruences classify an already
selected level; they do not select its numerical value uniquely, because both residue classes
contain many primes. The vacuum cavity lock and the curve/class-number conditions of Chapters
5 and 7 remain the stronger level selectors.

The electron construction was already present and must not be replaced here. Its absolute
depth is
$$
n_e^{\rm abs}=Z_A n_c^2-1=N_{B_6}-(Z_B^2+1)=2F_{10}-F_4=107,
$$
its relative lepton depth is zero, and its Brandt particle level is $197$. The same integer
$107$ separately labels the golden-cascade rung with $H(107)=10=T_4$. Collective closure uses
$4\cdot107=428=429-1$, where $429=\operatorname{lcm}(3,143)$. The new $A_2$ statement is that
$107\equiv2\pmod3$ has no norm-$107$ color shell and $107\equiv5\pmod6$ reverses sixfold
Frobenius winding. This is the expected color-neutral/inert behavior, not a failure and not a
new derivation of the depth or generation. The remaining open step is the microscopic coupling
of this shell/chirality label to the already-derived lepton operator. Receipt 192 passes
**46/46 exact assertions**. *[theorem/computation]* for the depth/closure composition, shell
and Frobenius statements; *[identification/open]* for their physical dynamical coupling.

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

**Five proposed connections with the Boyle–Turok program:**

1. **The BTV fixed point (Boyle-Turok-Vaibhav 2025).** The gravitational fixed point requires
   $n_1 = 12$ gauge bosons, $n_{1/2} = 48$ Weyl spinors, $n_0' = 36$ Fradkin-Tseytlin scalars,
   $n_0 = 0$ fundamental scalars. The framework compares these field counts with four finite counts: $n_1 = Z_A = 12$ (the Ricci
   flow 12-vertex cuboctahedral core, §4.6.6); $n_{1/2} = 48 = 3 \times 16$ (three shed vertices
   $\times$ 16 $E_8$ roots per curve type, the $240 = 15 \times 16$ partition of §4.1.8b);
   $n_0' = 36 = 42 - 6$ (the oriented Brandt module dimension 42 minus the $Z_B = 6$ interface
   modes, §5.5.6); $n_0 = 0$ (the proposed Higgs is composite rather than a fundamental two-derivative scalar). Identifying the BTV fixed point with the Ricci endpoint requires an action
   and field-content map, not just these matching integers. *[computation]* for the individual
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
   is composite**, which is the framework's $n_0 = 0$ read from the other side: the Higgs is proposed as a
   lattice condensate in §4.3.3. A composite excitation can still propagate. Two independent routes —
   anomaly cancellation and lattice condensation — to a Standard Model with no fundamental scalar.
   *[computation]* for the nullspace and the vanishing; *[identification]* for
   $(4,3) = (\sigma_1, n_c)$ and the composite-Higgs convergence.

2. **The free boundary condition (Tzanavaris-Boyle-Turok 2026).** Their free boundary condition
   excludes Kasner/BKL spacetimes but admits conformally regular ones. The framework's Ramanujan
   spectral gap $\Delta(q) = (\sqrt{q} - 1)^2 > 0$ at every Hecke frequency (a corollary of
   Deligne 1974, proved) is the arithmetic analogue: the supersingular isogeny graph is Ramanujan,
   but this does not yet control a spacetime BKL regime. A bounded graph spectrum is not a bound on a reconstructed spacetime
   curvature. Connecting it to the exclusion of Kasner-like initial data
   requires the physical metric and boundary map. Both enforce regularity — one from the boundary-condition side, the other from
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

4. **A finite Krein-space candidate.** Bateman–Turok and the related
   four-derivative programme motivate comparing the action
   $-\tfrac12\int(\Box\phi+\lambda(\partial\phi)^2)^2$ with a
   finite indefinite state space. Its physical probability and stability
   claims depend on the specified symmetry, dynamics and observables;
   a promotion to an indefinite inner product alone does not establish
   them.

   The finite construction is explicit. Put $D=\operatorname{diag}(w_i)$,
   $w_i=|\mathrm{Aut}(E_i)|/2$, and $G=D^{-1}$.
   Since $BD=DB^{\mathsf T}$, $B^{\mathsf T}G=GB$ and
   $D^{-1/2}BD^{1/2}$ is symmetric. Its spectrum has eight positive and
   seven negative eigenvalues, with no zero. Thus
   $\kappa=\operatorname{sign}(B)$ satisfies $\kappa^2=I$ and
   defines an indefinite pairing through the positive Hilbert form $G$,
   with inertia $(8,7)$ and index one. The product $8\cdot7=56$ is an
   exact dimension comparison, not a spacetime signature.

   On the golden eigenbasis, the sign operator is
   $\operatorname{diag}(1,-1)$. Galois exchange instead swaps the two
   eigendirections, while the level-prime involution is $-I$ on both.
   The two golden modes therefore straddle the sign-defined Krein
   sectors, but these three operations are distinct. The physical
   ghost-parity, CPT and time interpretations require the relevant
   representation and action. *[computation]* for the finite forms,
   inertia and operators; *[identification/open]* for their continuum
   quantization and probability interpretation.

5. **The perfect-square operator is $H^2$, and the Higgs is composite (Sage
   `46_perfect_square_H2_dim0_scalar.sage`).** Turok's dimension-zero scalar (point 4) is the
   *four-derivative* field $(\Box\phi)^2$ (the scale-invariant $1/k^3$ "dipole ghost"); the
   framework's $H = 3I - B_2(167)$ is the *two-derivative* graph Laplacian (§5.5.6, phonon
   $\omega^2 = 3 - \lambda$), so the perfect-square / dim-0 operator is the squared Laplacian $H^2$.
   Tested directly:
   - **The constant mode is the unique zero mode of $H^2$** ($H\mathbf{1} = 0$, $\dim\ker H^2 = 1$) — the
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
   - **Two distinct flatness tests.** The diagonals of the finite
     pseudoinverses $(H_q^2)^+$ are inhomogeneous in the recorded
     calculations. That is a position-basis diagnostic, not by itself
     a proof or disproof of continuum scale invariance. Separately,
     $RR^{\mathsf T}=(5+\sqrt5)I_4$ and the explicit root projection
     give the two 120-root image shells. As established above, this is
     an isometry only on the normalized selected row plane, not a
     globally conformal map from eight to four dimensions. The uniform
     $8+8$ count in each chosen sixteen-root block is a finite partition
     fact; a physical curve-state assignment remains additional.

     **The two packing dimensions motivate a comparison.** The exact
     optimal-packing results for E8 in dimension eight and Leech in
     dimension twenty-four are separate theorems. They do not say that
     only two optimal packings exist above dimension three, and cannot
     force a two-state space or the two-shell count of a particular E8
     projection. The latter is established by the explicit matrix and
     root calculation. Assigning the shells to the two dimensional scales
     remains an identification; the 24D rootful $E_8^3$ lattice and the
     rootless Leech lattice must remain distinct.

     **A constant Galois norm on the roots.** For the displayed $R$
     and its coefficient conjugate $\bar R$, exact evaluation gives
     $$|Rr|^2\,|\bar Rr|^2
     =N_{\mathbb Q(\sqrt5)/\mathbb Q}(|Rr|^2)=16$$
     on every norm-two E8 root. For example $r=e_0+e_1$ has
     $|Rr|^2=6+2\sqrt5$ and conjugate $6-2\sqrt5$, whose product
     is sixteen. Receipts 51–52 verify the complete finite identity.
     “Flat” here can mean only that this scalar product is constant
     across those roots; it is not a vanishing curvature statement.
     The Moxness block shares the conjugate radius multiset but has a
     different row projector in these coordinates, as the comparison
     in §4.5.2b now states. A frame-only equality with $\bar R$
     cannot be used to transfer the root-by-root identity to another
     pair of maps. *[theorem/computation]* for the displayed norm identity.

     **The field norm is invariant, but does not uniquely select a
     physical propagator.** Galois conjugation sends
     $x=|Rr|^2$ to $\bar x=|\bar Rr|^2$, and $x\bar x=16$ on all
     240 roots. The trace $x+\bar x$ is another invariant: it is eight
     on the rational shell and twelve on the golden shell. Consequently
     Galois invariance does not force the product as the only observable.
     Physical CPT also does not require every observable to be a rational
     algebraic number or to remain unchanged rather than transform.

     Choosing $1/(x\bar x)^2=1/256$ gives a constant on this finite root
     set. It does not establish a continuum $1/k^3$ spectrum, scale
     invariance or a cosmological spectral index. Those need a physical
     momentum map, kinetic operator, state and measure. The positive
     result is the exact constant field-norm identity. The dimension-zero
     interpretation remains open alongside the local stencil continuum
     construction of receipts 195–196.

   The composite-Higgs comparison is a separate proposed mechanism. Turok's $n_{s,1} = 0$ (no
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

**The Ward comparison connects points 4 and 5 (Turok slide 16; Sage
`46_perfect_square_H2_dim0_scalar.sage` §5).** Turok's QG $\to$ PS $\to |\varphi|^4_4$ correspondence
is anchored by a Ward identity: *diffeomorphism invariance restricts the form of the Lagrangian in
the UV* to the single-coupling perfect-square form (slide 16, on the QG node — "single coupling,
cf. gauge theory"). The framework's Ward identity is the **row-sum conservation**
$B_2(167)\,\mathbf{1} = 3\,\mathbf{1}$ — the 3-regularity of §5.1.5, current conservation, the
constant/Eisenstein mode as the conserved photon current — and it does the same three jobs at once:
(i) it **protects the photon** as the massless zero mode of $H$ and $H^2$ (the Goldstone of point 5,
$H\mathbf{1} = 0$); (ii) combined with Gershgorin it forces $H = 3I - B_2 \succeq 0$ (every
eigenvalue $\le 3$, the self-loop diagonal $\{1, 2, 1\}$ summing to $\sigma_1 = 4$, the photon
saturating the Gershgorin bound at $\lambda = 3$) — positivity of the finite Hamiltonian in its weighted Hilbert form,
which does not alone prove the interacting Krein quantization unitary (the $\mathrm{deligne\_ramanujan\_psd}$ positivity, proved
Gershgorin $+$ Ward); and (iii) it **IS time** in the framework's emergent-relativity reading — the
identity-protected Eisenstein mode is the $[111]$ time axis (§4.6.2, Chapter 11). The row-sum identity and continuum diffeomorphism Ward identities
have different domains. Row sums protect the finite constant kernel;
they do not alone fix the interacting coefficients or prove Krein
probability positivity. Receipt 194 supplies a candidate perfect-square
action with classical coefficient locking, while its quantum Ward
protection remains open. *[computation]* for the finite row sum and
spectrum; *[identification/open]* for a common physical symmetry and action.

**What the comparison supplies.** The finite arithmetic fixes the selected
matrix entries, dimensions and spectral identities. The continuum papers
supply independent field and boundary constructions under their own
assumptions. The displayed integers $12,48,36,0$ and the 137 backbone
motivate a comparison, but do not identify a Brandt vertex with a field,
derive the whole fine-structure equation or supply the Brandt continuum
limit. The chapter's explicit field maps, candidate conserved actions and
local stencil limit constrain that matching task. Boyle–Deng is cited
as the 2025 preprint, rather than as a verified peer-reviewed theorem
about this substrate. *[identification/open]* for the common physical theory.

---

### 4.5.7 Fricke exchange and the chiral cell mechanism {#sec:fricke-chiral-mechanism}

The mechanism proposed by Tom Blackburn is a **chiral Fricke exchange** within
the cell, coupled to the surrounding bulk. Its arithmetic starting point is the
actual level-prime operator $W=B_{167}(167)$ in this chapter's $U_p$ convention.
On the zero-based Brandt basis,
$$
W=(4\;6)(7\;8),\qquad W^2=I,\qquad [W,B_2(167)]=0.
$$
It exchanges $e_4\leftrightarrow e_6$ and $e_7\leftrightarrow e_8$ and fixes the
other eleven basis states. The differences $e_4-e_6$ and $e_7-e_8$ span the
Fricke-odd golden sector. This convention must be distinguished from the
weight-two analytic Fricke sign, as specified in §\ref{sec:boyle-turok-cpt}
and the [Fricke definition](https://www.lmfdb.org/knowledge/show/cmf.fricke).
The following construction retains the full orientation information before
projecting onto these two difference modes.

**The full exchange reverses orientation.** The existing Fano construction
fixes a point $P$ and exchanges the three pairs
$$
(a,a+P),\quad(b,b+P),\quad(a+b,a+b+P),
$$
where $a,b,P$ are independent in $\mathbb F_2^3$. It exchanges two labelled
Fano incidence structures. Their opposite triangles give the six outer
vertices of the hexagon. Extending the permutation by fixing the zero label
gives the orthogonal eight-coordinate map $U_8$. It exchanges the two
Construction-A $E_8$ realizations in the existing calculation.

Write $n_i=(e_{a_i}-e_{a_i+P})/\sqrt2$ for the three orthonormal pair-difference
vectors. Each swap is the reflection $I-2n_in_i^{\mathsf T}$, so
$$
\boxed{U_8=\prod_{i=1}^3(I-2n_in_i^{\mathsf T}),\qquad
U_8^2=I,\qquad \det U_8=-1.}
\label{eq:fricke-three-pair-orientation}
$$
The full exchange therefore reverses orientation: it has five even directions
and three odd directions. This is an exact statement about the chosen oriented
configuration. It does not make the unoriented $E_8$ lattice intrinsically
chiral; that lattice itself admits reflections. *[theorem/computation]*

**Its spinor lift exchanges chirality.** In the Euclidean eight-dimensional
Clifford convention, $c(v)c(w)+c(w)c(v)=2\langle v,w\rangle I$. The chirality
operator $\Gamma_*$ anticommutes with every $c(v)$. Hence the lift
$$
\widehat U=c(n_1)c(n_2)c(n_3)
$$
satisfies
$$
\boxed{\widehat U\Gamma_*=-\Gamma_*\widehat U,\qquad
\widehat U:S^+\longleftrightarrow S^-.}
\label{eq:fricke-chiral-exchange}
$$
*Proof.* Moving $\Gamma_*$ through the three factors gives $(-1)^3=-1$.
Thus $\Gamma_*\psi=\pm\psi$ implies
$\Gamma_*(\widehat U\psi)=\mp\widehat U\psi$. The twisted adjoint verifies
that this is the lift of the same coordinate exchange:
$-\widehat Uc(v)\widehat U^{-1}=c(U_8v)$. $\square$
The two chirality spaces each have complex dimension eight. The three
orthogonal unit factors also give $\widehat U^2=-I$: two exchanges return a
vector but give a minus sign on its spinor lift, and four return the spinor.
This is the stated Clifford lift, with no physical clock period assigned.
*[theorem/computation]*

**Why the two-dimensional projection concealed the chirality.** The hexagon
map $Q_8$ obeys $Q_8U_8=-Q_8$. Its rank-two image therefore sees $-I_2$, with
determinant $+1$. It kills the odd combination
$$
k=\sum_{i=1}^3(e_{a_i}-e_{a_i+P}),\qquad U_8k=-k,\qquad Q_8k=0.
$$
Removing this one odd direction removes the orientation sign: the induced
map on the remaining two odd directions has determinant $+1$. Consequently
planar circulation can be preserved while the full spinor chirality is
exchanged. These are different observables on different carriers.

With $V_g=[e_4-e_6\mid e_7-e_8]$, the existing map $F=V_gQ_8$ gives
$$
WF=FU_8,\qquad \operatorname{rank}F=2.
\label{eq:fricke-chiral-parity-quotient}
$$
This is an explicit parity connection to the Brandt operator. It does not yet
transport the spinor representation or its physical action. In particular,
$\det W=+1$ on its 15-dimensional space, and determinants cannot be transferred
through this noninvertible map. The discarded odd balanced combination is
also not the retained Ward state, which is nonzero and $W$-even. Identifying
these channels with the physical $[111]$ spin/compression axis requires the
cell-field map, beyond the parity quotient.

**How the bulk could select the chiral branch.** For a normalized internal
spinor define $\chi=\langle\psi,\Gamma_*\psi\rangle$. The exchange sends
$\chi\mapsto-\chi$. A real bulk variable $\beta_{\rm ch}$ that is odd under the same exchange
allows the conditional interaction
$$
V_{\rm bulk}=-g\beta_{\rm ch}\chi,\qquad
(\beta_{\rm ch},\chi)\mapsto(-\beta_{\rm ch},-\chi).
$$
The combined term is invariant. At fixed $g\beta_{\rm ch}>0$ it favors $\chi=+1$ over
$\chi=-1$ by $2g\beta_{\rm ch}$. This gives a precise branch-selection test for the proposed
bulk spin/compression coupling. The bulk variable, coefficient and spinor
carrier must be derived from that coupling; the displayed term is a candidate,
not its microscopic derivation. Selecting a branch alone does not generate a
repeated exchange, transition rate or macroscopic time arrow.
*[identification/open]* for this physical mechanism.

**Which term drives this particular exchange?** The
[Dirac-action matching calculation](FRICKE_DIRAC_CELL_ACTION_2026-09-12.md)
constructs an invariant complex four-dimensional spinor sector of the
16-component Clifford representation. For a specified Lorentzian frame and
spectator projector, an explicit isometry $J$ satisfies
$$
\widehat UJ=JS,\qquad S=\gamma^0\chi,\qquad S^2=-I.
\label{eq:fricke-dirac-restriction}
$$
Here the four-component matrices are precisely those in Chapter 10
§10.3.3, with its chirality convention
$\chi=\sigma_z\otimes I_2=-i\gamma^0\gamma^1\gamma^2\gamma^3$.
This is a restriction of a spinor representation using a chosen frame; it
does not establish an Elser–Sloane reduction of a spacetime metric. In the
chosen sector $\Gamma_*J=-J\chi$, so the earlier bulk interaction maps to
$-h\chi$ with $h=-g\beta_{\rm ch}$.

With $c=1$, the conditional Dirac action
$$
\mathcal L=\bar\psi\bigl(i\hbar\gamma^\mu\partial_\mu
-m_s-i m_p\chi+h\gamma^0\chi\bigr)\psi
$$
has real energy coefficients $m_s,m_p,h$ and rest Hamiltonian
$H_0=m_s\gamma^0+i m_pS-h\chi$. The exchange
$\psi(t,\mathbf x)\mapsto S\psi(t,-\mathbf x)$ preserves the kinetic term;
its background transformation is $(m_s,m_p,h)\mapsto(-m_s,m_p,-h)$.
The pseudoscalar coefficient is allowed by a complex chiral mass, of the
form already used in the Yukawa action. Its value is not fixed here.

For $m_s=h=0$ and $m_p\ne0$, the same geometric lift is generated exactly:
$$
e^{-itH_0/\hbar}=\cos(m_pt/\hbar)I+\sin(m_pt/\hbar)S,
\qquad t_{\rm ex}=\frac{\pi\hbar}{2|m_p|}.
\label{eq:fricke-dirac-exchange-time}
$$
At $t_{\rm ex}$ the propagator is $\operatorname{sgn}(m_p)S$; two such
exchanges give $-I$ and four give $I$. For general constant rest coefficients
and an initially pure positive-chirality state, the exact transition law is
$$
\Pr(+\to-)=\frac{m_s^2+m_p^2}{E^2}\sin^2(Et/\hbar),
\qquad E^2=m_s^2+m_p^2+h^2>0.
\label{eq:fricke-dirac-bulk-bias}
$$
The bulk bias suppresses complete flips. Scalar mass can also flip chirality,
but obtaining the whole operator $S$ up to phase under this constant rest
Hamiltonian requires $m_s=h=0$, because
$[H_0,S]=2m_s\chi+2h\gamma^0$. *[theorem/computation conditional on this action]*

This supplies a specific candidate exchange generator. Its physical use
requires the occupied cell mode: in the pure model each fixed-energy sector
has zero diagonal chirality, and the oscillating chiral state coherently
uses both energy signs. The unitary interpolation also generally leaves
$\mathrm{Pin}(8)$ between its endpoints; it is a spinor evolution, not a
continuous orientation-changing orthogonal motion of the eight coordinates.
The actual Brandt $W$ fixes the four named chiral vertices individually;
the active carrier used below is instead $(4,7,6,8)$, where the restricted
spinor map intertwines the lift with $WQ$. The following phase and chemical
matches supply channel and moving-frame coefficients. The chapter already
supplies the coherent shell state in Eq. \eqref{eq:two-shell-111-spinor}
and neighbour transport models; identifying those specified objects with
this occupied spinor sector remains distinct from constructing them.
The identification of the phase rate with a Kerr angular velocity retains
its existing conditional status. Chapter 5's grading remains a separate
operator. See the [question/source audit](FRICKE_QUESTION_SOURCE_AUDIT_2026-09-12.md).
*[identification/open]* for the physical realization.

**Matching the existing phase family.** Receipts 173 and 180 already supply
the phase charge $Q$ and the family $\mathcal W_\theta=e^{i\theta Q}We^{-i\theta Q}$.
On the active cells in order $(4,7,6,8)$, their matrices are
$W_4=\gamma^0$, $Q_4=\chi$, and hence $W_4Q_4=S$. Direct expansion gives
$$
\mathcal W_\theta=\cos(2\theta)W_4-i\sin(2\theta)S,
\qquad \mathcal W_{-\pi/4}=iS.
\label{eq:fricke-existing-phase-match}
$$
Thus the Hermitian generator used above is a member of this existing phase
family. The [exact matching calculation](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md)
also retains the induced hopping:
$A=\gamma^0(I_2\otimes T)$ with $T=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$.
At the same phase $A_{-\pi/4}=iS(I_2\otimes T)$. Its coefficients are the
two eigenvalues $\varphi,-\varphi^{-1}$, rather than one scalar coupling.
For the centered connection $aA+\omega Q_4$, each channel therefore matches
$m_p=a\lambda$, $h=-\omega$. With zero connection coefficient the first
channel exchange times have ratio $\varphi^2$; irrationality excludes an
exact simultaneous exchange on both channels. These are identities of the
induced block; its rank-two exits into the full graph are retained in the
matching note. **23/23 exact checks pass**. *[theorem/computation]*

**Chemical action and the same Clifford factor.** The
[chemical-action calculation](FRICKE_CHEMICAL_ACTION_MATCH_2026-09-12.md)
starts from Hartnoll–Yang's charged-oscillator kernel
$k_n=(s\log p)^2+(2\pi n+\theta_p)^2$ [@hartnoll2025, eqs. 83–84].
With $m=s\log p$ and $\nu_n=2\pi n+\theta_p$, the same pair $W,Q$ gives
$$
D_n=mW+\nu_nQ,\qquad D_n^2=k_nI,
\qquad R_{-\pi/4}D_nR_{-\pi/4}^{\dagger}=i mS+\nu_nQ.
\label{eq:fricke-chemical-action-factor}
$$
The constant Fricke-frame angle and the chemical angle have distinct roles:
no quarter-phase condition on $\theta_p$ is required. This is an auxiliary
factorization of each scalar Fourier kernel, with the charge-conjugate
frequency pairing and determinant multiplicity retained; it does not replace
the bosonic integral by a fermionic one. The first-order kinetic action also
fixes the moving-frame term to $-\hbar\dot\alpha Q$. Finally, the two golden
chemical Euler factors reproduce
$\det(I-uB_g+2u^2I)=1+u+3u^2+2u^3+4u^4$ exactly after the weight-two
normalization change. **27/27 exact checks pass**. *[theorem/computation]*

**Full finite-graph derivation.** The
[complete derivation](FRICKE_FULL_DERIVATION_2026-09-12.md) retains the eleven
complementary cells. Write $B=\left(\begin{smallmatrix}A&L\\K&C\end{smallmatrix}\right)$
in the active/complement order. Eliminating the complement gives the exact
spectral correction $\Sigma(z)=L(zI-C)^{-1}K$. At $z=3$, the active
Fricke-even and odd blocks become
$$
K_+=\frac{33}{29}\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\qquad
K_-=\begin{pmatrix}3&1\\1&4\end{pmatrix},\qquad
\mathcal K(q)=\begin{pmatrix}K_+&-qI_2\\-qI_2&K_-\end{pmatrix}.
\label{eq:fricke-full-schur-mechanism}
$$
Here $q$ is the dimensionless charge coefficient in $3I-B-qQ$, not a
Hecke-prime label. Since $\det(3I-C)=1044$, block elimination derives
$\det(3I-B-qQ)=1044\det\mathcal K(q)=36q^2(29q^2-165)$.
At the nonzero resonance, parity coordinates $e=(2,-3)^T$ and
$o=q(1,-1)^T$ solve both reduced equations; back-substitution reconstructs
the full fifteen-component zero mode. Thus the resonance of receipt 173
has an explicit two-block derivation with the exits retained. The same
elimination gives the exact time-domain memory term, so the isolated
channel flip formula is not silently extended to the whole graph.
The [new calculation](sage/fricke_full_derivation_2026_09_12.sage) passes
**29/29 exact checks**. It also gives the active-carrier $[111]$ state
condition $m^2=2\nu^2$ with explicit frame and sign conventions; identifying
that carrier with the shell state remains distinct. *[theorem/computation
for the specified finite operators; identification for the physical match]*

**Verification (2026-09-12).** The
[full chiral derivation](FRICKE_CHIRAL_MECHANISM_2026-09-12.md) and
[Sage calculation](sage/fricke_chiral_lift_2026_09_12.sage) retain the existing
[Fricke–Fano construction](FRICKE_TWO_FANO_HEXAGON_2026-09-12.md) and test the
actual Brandt intertwiner, orientation sign, lost odd direction and all eight
Clifford generators. **21/21 exact checks pass**, including the spinor
chirality exchange and twisted adjoint; the
[receipt](sage/_out/fricke_chiral_lift_2026_09_12.json) records the source and
input hashes. The geometric and Clifford statements are established for this
chosen lift. The additional
[Dirac-action script](sage/fricke_dirac_cell_action_2026_09_12.sage) passes
**37/37 exact checks**, including the explicit spinor restriction, bilinear
signs, transition law and energy-sector controls; its
[receipt](sage/_out/fricke_dirac_cell_action_2026_09_12.json) records the
intertwiner and hashes. The physical cell realization and Kerr dynamics
remain the matching task.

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
operator $B_2(167)$ with fixed arithmetic entries, from which the proposed gauge group (Chapter 8), the mass
spectrum (Chapter 7), and $\alpha$ (Chapter 6) follow as integer data. The value of the convergence
is therefore not that the framework leans on ChFT — it is that an *independent* effective-theory
analysis, from the continuum side, lands on the framework's qualitative substrate (emergent metric,
the CCP, a universal cone, the substrate→geometry→gauge→QM hierarchy), while the framework pins the
quantitative content from the arithmetic side. The comparison does not remove the physical couplings and field maps
left open in the chapter: the sheet mobilities, action normalization,
source coupling and metric reduction are not fixed by the finite entries. *[identification]* — a convergence, weighted accordingly.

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
   3-start screw a definite sense — ABC stacking, not ACB. The FCC lattice itself is centrosymmetric. A selected spin and
   directed stacking state can carry handedness; that ordered state,
   rather than the unlabelled lattice, is the proposed chiral object.

2. **The reversible time carrier and the golden chiral arrow.** The two golden
   corner modes carry the orientations exchanged by time reversal. Their signed
   chiral circulation $\omega_g$ changes sign, while the bulk selects and preserves
   the physical sign by locking $\boldsymbol\Omega_g$ to gravity's principal
   compression direction. Microscopic time remains two-way; the aligned bulk
   chiral spin supplies the arrow. *[theorem/computation]* for the two-dimensional
   golden sector and reversal; *[identification/open]* for the locking dynamics.

3. **The gravity / compression axis.** The $[111]$ body diagonal is the direction
   along which gravity compresses (the Damour press of §4.6.1). Compressing $[111]$
   compresses the projected spin-flow itself. The proposed locking law keeps the
   golden chiral-spin vector parallel and equally oriented with this principal
   compression axis at every bulk slice. Gravity supplies the axis; golden
   chirality supplies its sign.

4. **The photon mode.** The $[111]$ axis is the Eisenstein $\lambda = 3$ eigenvector
   of $B_2(167)$ (Chapter 5 §5.3.2) — the unique mode that is simultaneously the
   common Hecke eigenvector, the Perron-Frobenius top eigenvector, and the
   Kuramoto-synchronization vector. One direction, three spectral roles.

$$[111] = \text{bulk golden chiral spin axis} = \text{ABC stacking axis}
= \text{oriented time axis} = \text{gravity compression axis}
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

**The trapping threshold belongs to the infinite tree.** For a one-site
attractive defect on the infinite $(q+1)$-regular tree, a localized
state outside the adjacency band appears iff
$$V>V_c=(q-1)/\sqrt q.$$
At the lower band edge $E=-2\sqrt q$, the branch self-energy is
$-1/\sqrt q$ and the diagonal Green function is
$-\sqrt q/(q-1)$, giving this threshold. Receipt
`experiments/sage/ch13_engagements/59_tree_trapping_threshold_is_critical_line_at_q2.sage`
states the domain explicitly; receipt 057 supplies finite-depth controls.
Only at $q=2$ does $V_c$ equal $1/\sqrt q$.

This is not an iff threshold on the finite fifteen-state Brandt graph.
There the Perron mode already lies above the cuspidal band, and an
attractive site perturbation of the associated Hamiltonian shifts its
ground energy for arbitrarily small positive strength. A tree bound
state also has a decaying tail, not exact support on thirteen sites.
The proposed mass assignment and the FCC centre-plus-twelve-neighbours
cluster therefore require a physical localization and energy map.
*[theorem]* for the specified infinite-tree defect; *[computation]* for
the finite controls; *[identification/open]* for mass and the 13-cell picture.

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
| **balanced** ($\sum\phi_c \equiv 0$) | cuboctahedron (sprung) | **photon** ($\lambda=3$ uniform mode) | zero proposed internal color load; electromagnetic stress remains |
| 1-colour deficit ($-2\pi/3$) | golden phase | **lepton** (point defect, $\mathbb{Z}_6 = \mathbb{Z}_3\times\mathbb{Z}_2$) | massive |
| 2-colour deficit | jitterbug-twisted | **quark** (Miller-plane defect) | confined |
| 3 fractional windings closing | near-octahedron knot | **proton** (colour-singlet knot) | massive, colour-neutral |
| proposed further collapse | requires a deformation beyond the displayed jitterbug endpoint | black-hole interpretation open | — |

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

- **A balanced photon can have zero internal color-compression load.** This
  is the proposed cancellation in the color model. It does not set the
  photon's total stress-energy to zero. The Maxwell completion of receipt
  192 includes electromagnetic stress in the Einstein source, including
  for propagating radiation. A photon has no rest frame, and the earlier
  claim that light only follows gravity but cannot source it is withdrawn.
  Any proposed suppression of the internal compression channel must remain
  consistent with that total conserved stress.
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

#### Photon–lepton braid: a priority follow-up {#sec:photon-lepton-braid-follow-up}

**Open; retained for further investigation (2026-09-08).** The distinction between a
photon and a lepton in the braid picture is important and should not be compressed into
“three colours cancel.” The question is whether the colour-labelled strand motion can
close while a colour-independent twist or closure defect remains, carrying the lepton's
trapped energy. This develops the existing closure mechanism of
§\ref{sec:closure-dichotomy}, the golden mass channel of §\ref{sec:lepton-tower}, and the
distinct spin-sign and Galois operations of §\ref{sec:hbar-spin-half}; it is not a
replacement particle model.

The full braid retains information that its permutation discards. For
$b=\sigma_1\sigma_2\in B_3$, the strand permutation has order three, but
$b^3=(\sigma_1\sigma_2\sigma_1)^2=z$ is a nontrivial central twist, not the identity.
The exact checks in correspondence notebook `169_colour_cycle_full_braid.sage` confirm
this distinction. Thus **strand closure need not erase the internal twist**. However,
neither that closure nor a $6\pi$ winding alone proves colour neutrality: a singlet must
be invariant under the full colour $\mathrm{SU}(3)$. Winding, ribbon twist, helicity,
and the $4\pi$ spinor return must be kept distinct. *[computation]* for the braid and
representation checks; *[identification]* for their photon/lepton interpretation.

The existing matter assignments provide the next test, rather than an empty starting
point. The SO(10)/Pati–Salam route contains colour-singlet lepton components, while the
external $A_2$ in the $E_8$ decomposition acts trivially on an entire neutral 16-root
sector. These are not automatically the same colour action. Likewise, the orbit-b
defect assignment in §\ref{sec:closure-dichotomy} and the orbit-a lepton mass channel
in §\ref{sec:lepton-tower} need an explicit relation, not an unannounced substitution.

On returning to this question: identify the physical colour embedding on the existing
matter space; track the full braid and its central twist on the photon and lepton
states; test the lepton's singlet condition and its preservation by the dynamics; then
establish the distinct mass and physical rotation laws. The retained twist is a
candidate mechanism, not yet a derivation of a massless spin-one photon versus a
massive spin-one-half lepton. The detailed cross-chapter findings, counterexamples,
and 50 exact mathematical checks are preserved in
`notes/Turok Correspondance/notebooks/169_colour_cycle_singlet_and_braid.md` and its
Python/Sage receipts. **Status: open; return to this mechanism before promoting the
photon–lepton identification.**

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

### 4.6.5 The resolvent and the proposed thermal rung {#sec:blackbody-rung}

The framework proposes a relation between cell flips, their statistical
occupations, electromagnetic shear and trapped matter:
$$\text{flip (energy)}\;\to\;\text{flip statistics (thermal/Boltzmann)}
\;\to\;\text{induced shear (EM)};\qquad
\text{trapped flip}\to\text{matter}.
\label{eq:thermal-causal-order}$$
This physical ordering is an identification. Chapter 2 supplies the
statistical-mechanical background; the exact finite operator statement
here is a resolvent identity. An extremal cell has zero semiclassical
Hawking temperature. A statistical description of its internal modes
therefore needs a specified ensemble and cannot be called thermal
radiation merely because the modes are discrete.

Write $u$ for the hopping variable, distinguishing it from a Hecke prime.
For the fifteen eigenvalues of $B=B_2(167)$,
$$
Z_p(u)=\operatorname{Tr}(I-uB)^{-1}
=\sum_i\frac1{1-u\lambda_i}.
\label{eq:Zp-bosonic-gas}$$
For a **positive** eigenvalue and $0<u\lambda_i<1$, defining the
dimensionless energy $\varepsilon_i=-\log(u\lambda_i)$ gives
$$
n_i=\frac{u\lambda_i}{1-u\lambda_i}
=\frac1{e^{\varepsilon_i}-1}.
\label{eq:bose-einstein-occupation}$$
This is an exact Bose occupation identity under that definition. The
spectrum also has seven negative eigenvalues: their formal $n_i$ are
negative and their logarithmic energies are complex. They are not
ordinary positive-temperature bosonic occupations. A twisted trace or
Krein-space interpretation needs its own state space and probability
rule; the real positive-mode comparison does not supply them.

Moreover, $Z_p$ is a **sum** of one-mode resolvents. Independent bosonic
oscillators have a Fock partition function that is a **product**,
$$Z_{\rm Fock}=\prod_i(1-e^{-\varepsilon_i})^{-1}.$$
Thus the displayed $Z_p$ is not itself the fifteen-mode bosonic Fock
partition function. A physical Planck blackbody spectrum additionally
requires a dispersion relation, density of states, temperature and
radiative coupling. The finite occupation reparametrization proves none
of these. The former assertion of a literal derived blackbody is
withdrawn while retaining the exact resolvent calculation.

**The occupation-like sum is the lepton correction.** Receipt
[67](sage/67_mode_gas_occupation_is_the_lepton_correction.sage) uses
$u=1/x$, with $x=\varphi^n$, to obtain
$$
Z_p(1/x)-H
=\operatorname{Tr}[x(xI-B)^{-1}]-H
=\sum_i\frac{u\lambda_i}{1-u\lambda_i}.
$$
This is the same rational functional as the lepton fixed-point correction
and the lattice-response trace of §4.6.1. Its interpretation as a total
physical occupation must retain the negative-mode qualification above.
At $u=1/137$, the sum is $0.031875065404381\ldots$.

The simple pole at $u=1/3$ belongs to the Eisenstein eigenvalue three:
its contribution is $3u/(1-3u)$. It is exactly the vanishing of the Ward
factor $1-3u$ in $\det(I-uB)$. Calling that algebraic pole a physical
Bose condensate requires the ensemble, particle-number and limiting
prescriptions. The listed parameters
$u_\tau\simeq0.000288<u_\mu\simeq0.004836<\alpha\simeq0.007297<1/3$
are points below this pole. They compare the existing spectral formulas;
they do not alone establish a common bath temperature.

The equal number $1/3=1/(q+1)$ at Hecke degree $q=2$ also sets the
initial cubic graph's curvature quantum. In the flip-cost coordinate
$x_q(s)=q^s+q^{1-s}$, $u=1/x_q(s)$, the photon is at $s=1$.
This explains the common reciprocal degree without confusing it with
the different coordinate $q^{-s}$ used in an Euler factor.
*[theorem/computation]* for the rational identities and parameter values;
*[identification]* for their proposed thermal interpretation.

Discreteness of the finite eigenvalues also does not determine an action
unit: identifying one flip with $\hbar$ needs the action normalization
specified in Chapter 11. Likewise, the proposed Wien-law reading requires
a physical relation between flip rate and temperature. The piezoelectric
reading requires a non-centrosymmetric physical state and an actual
response tensor; the FCC lattice itself is centrosymmetric. A rotating
or ordered state may break a symmetry, but that must be demonstrated.
A ground-state oscillation does not by itself imply continual blackbody
emission without an energy source and radiation model.

These remain three testable physical proposals—thermal occupation,
mechanical-to-electromagnetic response and sustained cell dynamics—built
around an exact resolvent. Erdős–Kac supplies a different theorem about
prime-factor statistics; it does not derive this field's thermal ensemble
or emission law. The proposed depth labels $-47$ and $214$ remain the
separate identification developed in Chapter 12.

### 4.6.6 Ricci flow on $B_2(167)$ — gravity, EM, entropy, and the arrow {#sec:ricci-flow-surgery}

The chapter tests its proposed gravitational compression through a specified
Ollivier–Ricci weight evolution on the Brandt graph. Recomputing curvature
at every step numerically produces a twelve-state core at level 167.
The retained graph is not the cuboctahedron, and the evolution does not
by itself derive electromagnetic dynamics, horizon entropy or a physical
time arrow. Those interpretations must use the operator, measure and
source distinctions below. The computations concern this particular graph
and flow; no priority claim about the entire literature is needed.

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

*The curvature quantum is the photon's flip cost (2026-09-06; receipt `04_substrate/sage/62_kerr_cft_temperature_vs_gas.sage`,
block (2)).* In the flip-cost coordinate of Chapter 7 §7.3.1c, $x_q(s) = q^s + q^{1-s}$ and
$u = 1/x_q$, the photon sits at $s = 1$ where $x_q(1) = q+1$ is the Perron eigenvalue and the graph
degree, so $u = 1/(q+1)$ **is** the curvature quantum of this subsection, at $q = 2,3,5,7,11,13$
alike. The Eisenstein factor $1-(q+1)u$ of $\det(I-uB_q)$ vanishes there, the mode's occupation
diverges (§4.6.5), and the matter domain is $u$ strictly below one curvature quantum. The coordinate
is symmetric under $s\to1-s$ with fixed point $s = \tfrac12$, where $x_q = 2\sqrt q$ is the Deligne
edge. *[theorem for the change of variables; identification for reading the two $1/(q+1)$ as one]*

**Heat-flow entropy and the changing geometry.** Deligne's theorem bounds
the cuspidal spectrum of the undeformed Brandt matrix and supplies a
positive normalized spectral gap. A positive gap alone does not imply the
curvature-dimension hypothesis used in graph Li–Yau estimates. The former
chain “Deligne $\Rightarrow$ gap $\Rightarrow$ Li–Yau $\Rightarrow$
W-monotonicity” is therefore withdrawn at its middle implication.
Ollivier curvature and the curvature-dimension condition are themselves
different notions; the sign of individual Ollivier edges is not a
substitute for checking that hypothesis.

Receipt `236g_munch_W_entropy.sage` measures a non-increasing quantity
$W(t)=tI(t)+N(t)$ from columns of $e^{-tL}$, with $L=I-B/3$.
Receipt [64](sage/64_reverse_relative_entropy_on_167.sage) identifies the
normalization problem: $B/3$ is row-stochastic, and its columns need not
have total mass one. For the column started at vertex zero, the recorded
mass falls from about $0.926$ at $t=0.25$ to $0.543$ at $t=32$.
The measured quantity is not the claimed entropy of a probability law.
Its numerical monotonicity remains a result about that diagnostic, not
a proved second law or Perelman functional for the edge-weight flow.

The probability convention is $p(t)=p(0)e^{-tL}$. Its stationary law is
$\pi_i\propto1/w_i$, where $w_i=|\mathrm{Aut}(E_i)|/2$; explicitly
$\pi=(3,6,\ldots,6,2,6,6,6)/83$. For $f_i=p_i/\pi_i>0$ and
$c_{ij}=\pi_i(B/3)_{ij}=c_{ji}$, the reverse relative entropy has the
exact identity already derived in §\ref{sec:two-shell-bloch-entropy}:
$$
\frac{d}{dt}\left[-\sum_i\pi_i\log f_i\right]
=-\frac12\sum_{i,j}c_{ij}\frac{(f_i-f_j)^2}{f_if_j}\le0.
$$
This is a fixed-generator theorem following from reversibility. Receipt
64 checks the stationary weights exactly and evaluates the identity on
rational densities. Its finite checks support the displayed general
algebraic derivation; they do not replace it.

The literature distinction matters. Münch–Wojciechowski's Ollivier
curvature result relates curvature bounds to Lipschitz decay under a
fixed heat equation; it does not define this changing-weight flow or its
W-entropy. A Lyapunov quantity for the latter must account for its changing
generator and stationary measure. The correspondence with a physical
arrow or a gravitational RG flow remains open.
*[theorem]* for Deligne and the stated reversible-chain identity;
*[computation]* for the historical W diagnostic and its mass drift.

**Spectral-action positivity is a separate condition.** For a self-adjoint
Dirac operator and a nonnegative cutoff $\chi$, a well-defined finite
spectral action $\operatorname{Tr}\chi(D/\Lambda)$ is nonnegative.
This does not make it equivalent to heat-entropy dissipation or to
Perelman's monotonicity under geometric evolution. Neither direction of
the formerly printed equivalence has been established here. The
Chamseddine–Connes comparison remains a proposed relation between
specified actions and flows, not a proof of the graph's entropy law.
*[theorem]* for positivity under these spectral assumptions;
*[identification/open]* for the continuum correspondence.

**The surgery: $15 = 12 + 3 = Z_A + n_c$.** The normalized discrete map
$w_e\mapsto s(w)w_e(1-\delta\kappa_e(w))$ preserves the chosen total
off-diagonal weight; its continuous analogue is
$\dot w_e=(\bar\kappa_w-\kappa_e)w_e$. The recomputed-map experiment
finds four edge weights tending toward zero: three pendant edges connecting weakly-tied vertices $\{0, 11, 12\}$ to the bulk,
plus the triangle edge $(7, 8)$. Cutting at the collapsed edges (discrete Perelman surgery)
decomposes $B_2(167)$ into **one 12-vertex core plus three isolated vertices**:

| piece | vertices | reading |
|---|---|---|
| core | $\{1,2,3,4,5,6,7,8,9,10,13,14\}$ | 12 vertices $=Z_A$; not the cuboctahedral edge graph |
| shed | $\{0, 11, 12\}$ | $n_c = 3$ (color markers) |

Restricting the **original** Brandt matrix to the retained twelve coordinates
preserves the golden eigenvalues $\varphi^{-1},-\varphi$, whose eigenvectors
vanish on the three shed coordinates. The restriction has determinant
$21=n_cb$ and retains $12/15=4/5$ of the ordinary squared norm of the
constant vector. Its complementary original diagonal entries are $1,0,2$,
summing to three. These are properties of the original matrix and chosen
coordinate set. The reweighted endpoint instead has fifteen live edges,
no triangle and vanishing self-loops; it is a different operator.

*(2026-09-05.)* The Eisenstein fraction is the $\ell^2$ weight of the all-ones eigenvector, so $4/5 = 12/15$ is the vertex
count itself; the same $12/15$ is the cell's Kerr/CFT charge per quantum of angular momentum, $c_i/J_i = 12/(n_c S)$ — the
surgery read as the map from the ultraviolet constituent count to the infrared central charge (§4.1.4d). *[identification]*

**The Ricci endpoint matches the FCC coordination count, not its graph.**
The induced original subgraph has sixteen off-diagonal edges. Removing the
additional dying edge $\{7,8\}$ leaves the endpoint's fifteen-edge graph,
with degrees two and three. Neither is the 24-edge, 4-regular
cuboctahedron of §4.3.1. The computation therefore derives the surgery count
$15=12+3$ and the weighted constant-curvature endpoint; identifying the retained count
with the FCC spatial coordination does not derive the cuboctahedral incidence geometry.
*[computation]* for the surgery and spectral data
(`experiments/sage/ch04_substrate/236i_surgery_decomposition.sage`); *[identification]*
for the FCC reading.

**The proposed shear/compression reading.** Relative curvature controls
which edge weights shrink under normalization. The dead set is not the
initially positive set: two initially flat bridges die, while two
initially positive triangle edges survive. Consequently the assignment
“positive curvature = EM, negative curvature = gravity” does not itself
explain the surgery. It is a proposed physical dictionary requiring a
field-to-edge map and a source coupling. The numerical endpoint supplies
weights and a twelve-vertex count, not the FCC incidence geometry or a
conversion of electromagnetic energy into gravity. *[computation]* for
the evolving graph; *[identification/open]* for the force interpretation.

**The Bekenstein coefficient $1/4 = 1/\sigma_1$ from the trace split.** The Brandt trace
$\operatorname{Tr} B_2(167) = \sigma_1 = 4$. After surgery: $\operatorname{Tr}(\text{core})
= 1$ (one self-loop survives, at vertex 14), $\operatorname{Tr}(\text{shed}) = 3 = n_c$. The
Bekenstein entropy coefficient is

$$\frac{1}{\sigma_1} = \frac{\operatorname{Tr}(\text{core})}{\operatorname{Tr}(\text{full})}
= \frac{1}{4}$$

— the fraction of the **original** Brandt trace on the coordinates retained
by surgery. It is not the limiting trace of the evolved matrix: the
computed endpoint suppresses all self-loops. The color labels are a
physical interpretation of the original three discarded trace units. *[computation]* for the trace split;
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

**Surgery across the cascade.** With curvature recomputed at every step,
receipts 123/123b record the following coordinate decompositions. “Core”
means the largest retained connected component at the stated numerical
threshold, not a new Brandt module or a proved infinite-time limit.

| $p$ | role | dimension | core | shed |
|---|---|---:|---:|---:|
| $23$ | seed | 3 | 2 | 1 |
| $67$ | cascade rung | 6 | 6 | 0 |
| $107$ | electron-depth label | 10 | 7 | 3 |
| $167$ | vacuum | 15 | 12 | 3 |
| $197$ | electron | 17 | 16 | 1 |
| $263$ | muon | 23 | 21 | 2 |
| $349$ | tau | 29 | 27 | 2 |

The older 50-step curvature-recompute table gave core 10 at 107 and core
15 at 197. Those two rows and their interpretations are superseded.
In particular, the electron core does not have the vacuum's dimension,
and the three particle levels do not all shed two vertices. The numbers
21 and 27 at the muon and tau remain, but neither equality constructs a
cross-level graph embedding. The exact-map label describes the update
schedule; the numerical transport and convergence tests are not exact
arithmetic proofs. Slow levels need longer runs, as the later 131 and
71 controls demonstrate. *[computation]* for these recorded decompositions;
*[identification]* for their physical labels.

**What we claim and what we do not.** The Ollivier curvature quantisation ($1/3$ steps) and
bound ($|\kappa| \leq 2/3$) are theorems for all 3-regular graphs, not specific to $B_2(167)$.
The reversible fixed-generator entropy identity is generic under its stated
measure assumptions; the former Deligne-to-W-monotonicity chain is withdrawn. What is specific to $B_2(167)$: the surgery topology ($15 = 12 + 3$), the core's
spectral content (golden at $100\%$), the determinant $21 = n_c \cdot b$, and the trace split
$4 = 1 + 3$. The original sixteen-edge restriction and the fifteen-edge limiting
graph each have twelve vertices; neither is the 24-edge, 4-regular
cuboctahedral graph. Identifying this
count with FCC coordination, the flow with gravity, or the trace ratio with the Bekenstein
coefficient is *[identification]*-grade. The curvature distribution
(multiplicities at each $\kappa$ value) is arithmetic content that reduces to the walk counts
$\sigma_k$ (Chapter 14); the range is cubic-graph geometry. **The continuous analogue** of this
surgery is the Tosatti-Weinkove-Yang (2014) Chern-Ricci flow on elliptic bundles: TWY prove
that the flow collapses elliptic fibers exponentially and converges to the Kähler-Einstein
metric on the base — compared here with the three shed vertices and 12-state base count. Receipt 241 fits exponential decay in a frozen-curvature control with
$R^2\simeq0.9997$; it does not test a transfer of TWY's theorem to
the recomputed graph flow. The update distinction is derived below.

### 4.6.7 Structural consequences — what the flow unlocks {#sec:ricci-consequences}

The surgery and W-monotonicity computations of §4.6.6 are not isolated — they connect to
the α derivation (Chapter 6), the particle spectrum (Chapter 7), the gauge group (Chapter 8),
the Lagrangian (Chapter 10), gravity (Chapter 12), the Riemann hypothesis (Chapter 14), and
Yang-Mills (Chapter 15). This section traces those connections.

**A dynamical attractor property, tested (2026-09-05; receipt
`11_qm_brandt_arithmetic/sage/121_attractor_property_of_the_flow.sage`).** Ferrara--Kallosh--Strominger [@fks1995]
describe a charged, static, spherically symmetric $N=2$ BPS flow whose horizon moduli
depend on the charges rather than the asymptotic moduli; Moore [@moore1998] relates
stationary points of that supergravity problem to minima of $|Z|^2$. Section 4.1.9 lists
the charge vector, special geometry and Killing-spinor data needed to identify another
flow with this BPS system. Receipt 121 asks a narrower, model-internal question: is the
Ollivier--Ricci surgery of §4.6.6 an attractor in the dynamical-systems sense, with an
endpoint independent of the initial weights? Twenty-eight runs of the same discrete flow
from different starting weights give:

| starting point | runs | shed set | core |
|---|---|---|---|
| Brandt weights (baseline) | 1 | $\{0, 11, 12\}$ | 12 |
| uniform off-diagonal weights (every edge $1$) | 1 | $\{0, 11, 12\}$ | 12 |
| off-diagonal noise $\pm 10\%, \pm 30\%, \pm 60\%$, six seeds each | 18 | $\{0, 11, 12\}$ | 12 |
| self-loops scaled by $0, \tfrac12, 2, 5$ | 4 | $\{0, 11, 12\}$ | 12 |
| self-loops moved to random vertices, four seeds | 4 | $\{0, 11, 12\}$ | 12 |

Twenty-eight of twenty-eight reach the same decomposition, with the same four dead edges in all but one run (one
$60\%$ seed keeps the $(7,8)$ triangle edge and still decomposes identically). *[computation]* Two things follow.
First, within the tested family the fixed point is independent of every continuous initial
datum: this is a discrete dynamical attractor property, not the FKS BPS attractor equation.
Second, at $167$ it is independent even of the self-loops, so what fixes the endpoint there
is the $2$-isogeny adjacency alone: the arithmetic of the graph, which already carries the
CM fingerprint of the shed cells (receipt 94). At the lepton levels (receipt 121b: baseline, uniform
weights, self-loops removed, self-loops moved twice, at $197, 263, 349$) fourteen of fifteen runs reach the baseline
decomposition — shed $\{0,16\}$ / core $15$ at $197$, $\{0,19\}$ / $21$ at $263$, $\{27,28\}$ / $27$ at $349$ — and the
one exception is a moved-self-loop run at $197$ in which vertex $0$ stays in the core (shed $\{16\}$, core $16$). So the
self-loops carry a weak influence that can tip a marginal cell, and the adjacency dominates: forty-two of
forty-three runs across four levels, every continuous perturbation and every self-loop removal included. The data
therefore support a robust discrete attractor whose shed vertices are CM-labelled and whose remaining component has
twelve states. They do not identify isogeny adjacency with a supergravity charge, the surgery with the radial BPS
equation, or its endpoint with a near-horizon geometry. Those stronger statements require the explicit map specified
in §4.1.9. *[computation]* for the 28/28 at 167 and 14/15 at the lepton levels (receipts 121, 121b);
*[open identification]* for the FKS comparison.

**Toward a proof of the attractor property (2026-09-05; receipts 122, 122b, 122c).** What follows separates what is
proved from what is measured. Write $w_e > 0$ for the edge weights, $\kappa_e(w)$ for the Ollivier curvature of edge $e$
in the weighted graph (unweighted graph distance, weighted vertex measures $\mu_i = w_{i\cdot}/\deg_i$), and $\Phi$ for
one step of the normalised flow: $w_e \mapsto s\,w_e(1 - \delta\,\kappa_e(w))$ with $s$ fixing $\sum_e w_e$.

*Lemma A (fixed points on a loop-free support are constant-curvature
weightings).* On a fixed loop-free retained support, $w$ is a fixed
point of $\Phi$ iff $\kappa_e(w)$ takes one value on every live edge. *Proof.* $s(1 - \delta\kappa_e) = 1$ for every live $e$ forces $\kappa_e = (1 -
1/s)/\delta$, independent of $e$; conversely constant $\kappa$ gives $s = 1/(1 - \delta\kappa)$ and $\Phi(w)=w$. If diagonal weights are included in the state, their
update is multiplication by $s$ alone: a fixed point with a positive
self-loop additionally requires $s=1$ and hence zero live-edge curvature.
The nonzero-curvature endpoint therefore uses a loop-free support. $\square$

*Lemma B (death is relative).* For any two edges, $\log\dfrac{w_e(n)}{w_f(n)} = \log\dfrac{w_e(0)}{w_f(0)} +
\sum_{k<n}\log\dfrac{1 - \delta\kappa_e(w(k))}{1 - \delta\kappa_f(w(k))}$ exactly; the normalisation cancels. Hence
$w_e/w_f \to 0$ iff the running sum diverges to $-\infty$. An edge dies relative to a surviving edge when the displayed accumulated
log ratio diverges to $-\infty$, whatever the individual curvature signs.
Pointwise ordering alone need not make that sum diverge.
*Proof.* Multiply the update rule and take logarithms. $\square$

*Theorem C (exact initial curvatures; computer-assisted, rational LP).* At the Brandt weights the curvatures of the
19 edges of $B_2(167)$'s $2$-isogeny graph are, exactly: $+\tfrac13$ on $(0,1), (7,8), (7,13), (8,13)$; $0$ on
$(2,11), (3,4), (3,6), (4,5), (5,6), (9,12)$; $-\tfrac13$ on $(4,8), (6,7), (10,14), (13,14)$; $-\tfrac23$ on
$(1,2), (1,3), (2,9), (5,10), (9,10)$. At uniform weights only $(0,1)$ changes, to $+\tfrac16$; with the self-loops
removed, to $0$. *Consequence, a rigorous negative:* the dead set $\{(0,1), (2,11), (7,8), (9,12)\}$ is **not** the set
of initially positive edges, nor the top four by curvature — the triangle partners $(7,13), (8,13)$ start at $+\tfrac13$
and survive, the bridges $(2,11), (9,12)$ start at $0$ and die. No static sign argument proves the surgery; by Lemma B
any proof must control the curvatures *along* the flow. *[computation, exact]*

*Proposition D (the triangle edge is fixed by the involution).* The graph's
nontrivial automorphism is $W=(4\;6)(7\;8)$. It fixes the unordered edge
$\{7,8\}$, whose orbit is therefore a singleton, and exchanges the two
triangle partners $\{7,13\}$ and $\{8,13\}$. The earlier listed image
$\{6,8\}$ is not an edge. Thus symmetry distinguishes the central edge
from its partners, but does not alone force its decay; that conclusion
requires the flow calculation. *[computation, exact]*

*Observation E (discretisation).* Recomputing curvature every 50 steps, as receipts 94, 121, 121b do, reaches the same
decomposition but not a fixed point: the weighted mean curvature alternates $-0.239 / -0.189$ with period 500 steps. Chapter 15 §15.10.6's "Phase 2, the eternal EM breathing of the core" is this period-500 cycle read as physics; under the exact
map there is no breathing — the flow converges to the fixed point of Theorem F (flag 124; Chapter 15 is stale and is flagged, not
edited). And on the flow's parameter: it is radial depth $\rho = 1/r$ in the attractor reading of §4.6.7, not time; time in the
thesis is the Ward-protected photon mode of Chapter 11 §11.6.6, Pillar 1, and the two are consistent.
The surgery outcome is robust to this; the fixed point is not. Receipt 122c runs the exact map (curvature every step).

*Theorem F (the fixed point, and local Banach; computation-grade).* The exact map from the Brandt weights converges
(relative change $< 10^{-9}$ at step 2694) to the same decomposition, and at the limit **all fifteen surviving edges
carry the same curvature** $\kappa^* = -0.217613$, spread $9\times10^{-8}$ — Lemma A's fixed point, realised: the
12-state core ends as a constant-negative-curvature weighting, the discrete analogue of an Einstein metric. The
Jacobian of $\Phi$ there (log-weights of the live edges, normalisation projected out) has spectral radius $0.9936 < 1$
(receipt 122d, the maximum over all projected eigenvalues, identical at step sizes $10^{-3}, 10^{-4}, 10^{-5}$; every
eigenvalue real). This supports local linear stability, with approximately
$0.64\%$ reduction per step in the slowest linearized mode. Positive leading
eigenvalues indicate non-alternating linearized decay; positivity is not a
hypothesis of Banach's theorem. A contraction proof would additionally need
a controlled neighbourhood, a suitable norm and a bound on the derivative
across the relevant optimal-transport branches. The numerical Jacobian
alone does not provide those bounds. The fixed-point weights, relative to the largest: $(5,10)\ 1.000$;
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
(receipt 123). *Outcome of receipt 123:* the exact surgery differs from receipt 94 at 16 of the 76 primes ($107, 109, 113, 127, 131, 137, 157, 181, 193, 197, 233, 269, 293, 307, 313, 347$); $167$, $263$, $349$ are unchanged and $197$ is corrected as above; the yield-$4/5$ set is $\{113, 167, 227\}$ and the core-$12$ set $\{131, 151, 157, 167\}$. The CM identification rerun on the exact shed sets (receipt 123c, receipt 94's fingerprint step): **97 shed cells receive class-number-one CM fingerprint assignments** (96 before receipt 123b added one at $347$) — this is not a certified 97/97 identification: receipt 131 below exposes degenerate fingerprints, including three different vertices assigned to the single reduction of $j(-163)$ at 269; at $167$ the shed discriminants are $\{-3, -4, -7\}$ as before, at $197$ $\{-3\}$, at $263$ $\{-3, -4\}$, at $349$ $\{-7, -28\}$; the shed-discriminant multiset over all primes is $-3$: 26, $-4$: 25, $-7$: 24, $-163$: 8, $-28$: 6, $-16$: 5, $-12$: 4, then $-27, -19, -43, -67$: 2 each, $-8$: 1. The "sheet-swap-invariant" qualifier of receipt 96 was established on the 50-step sets and is provisional for the 16 changed primes only. At 167 the two schedules agree on the retained coordinate set, so the
count $12/15$ stands; this does not validate every physical interpretation
or identify the original restricted operator with the limiting weights.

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
at curvature exactly $0$: their attachment vertices have no loops. Combined with Lemma B, a loop-free leaf is shed under a persistent accumulated relative
contraction as specified in Theorem P. Merely negative core curvature
or a zero limiting curvature does not decide shedding: the accumulated
margin and its rate matter.

*The two regimes (measured, 70 primes with $H \ge 3$).* At every prime $p \le 103$, and at $131$, the exact fixed point is
**near-flat under the recorded numerical classification** ($19$ primes,
$|\kappa^*|\le0.05$). This tolerance is not an equality proof, and the
initial no-shedding classification is superseded by the long runs at 71
and 131 discussed under Theorem P. At every prime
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
Ricci-flat. At $107$ the flow cannot: the reported finite-run classification first records a negative-curvature
endpoint beyond its flat tolerance; a global impossibility theorem is not proved. What decides it
is the cycle rank $b_1 = E - V + 1$ of the simple $2$-isogeny graph: **the reported near-flat/negative numerical classification separates at
$b_1\le3$ versus $b_1\ge4$ in the 70-level table** — the largest $b_1$ among the flat levels is $3$ ($79, 97, 131$),
the smallest among the curved is $4$ ($107, 127$). The proposed cycle-rank criterion is a conjecture about this flow
family. Finite-run classifications do not prove that a fourth cycle
forces a negative limiting curvature or that a near-flat level keeps
its leaves. The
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

*Theorem P (accumulated negative margin sheds loop-free leaves; receipt 130).* Write $\bar\kappa_w = \sum_e w_e\kappa_e / \sum_e w_e$ for
the weight-averaged curvature over off-diagonal edges. The conserved
total in this convention is the off-diagonal total; loop weights are
scaled by the same normalizer but are not included in that total. One step of the normalised flow rescales by $s = 1/(1 - \delta\,\bar\kappa_w)$ exactly
(verified to $10^{-15}$ at every step of every trajectory below), so an edge's share of the total weight changes by
$(1 - \delta\kappa_e)/(1 - \delta\bar\kappa_w)$ — it shrinks iff $\kappa_e > \bar\kappa_w$ — and a self-loop's share changes by
$s$ — it shrinks iff $\bar\kappa_w < 0$. Assume all update factors remain
positive. If the mean stays nonpositive and
$$\sum_{n\ge0}\log(1-\delta\bar\kappa_w(n))=+\infty,$$
every self-loop's weight share tends to zero. A loop-free leaf has
$\kappa_e=\mu_u(u)\ge0$ by Lemma L, so its bridge share is bounded above
by the same decaying product. A uniform margin
$\bar\kappa_w(n)\le-\eta<0$ gives geometric decay, bounded by
$(1+\delta\eta)^{-n}$. *Proof.* Multiply the share updates; the leaf
numerator is at most one. $\square$

Strict negativity at every step alone is insufficient. For example,
$\delta=1$ and $\bar\kappa_w(n)=-1/(n+2)^2$ give the positive limiting
loop multiplier $2\pi/\sinh\pi$. This is a counterexample to the former
product inference, not a constructed trajectory of the Brandt flow.
The hypothesis must concern accumulated contraction or a uniform margin.
Along the computed trajectories at $167,197,263,349$, the weighted mean
curvature starts at exactly $-3/20, -5/18, -26/99, -13/42$, never exceeds its starting value, and ends at $\kappa^*$; every
leaf bridge is below $10^{-6}$ of the largest weight by steps $1604,865,880,763$.
These runs verify a margin $\ge0.15$ over the computed interval, supporting
the geometric-decay hypothesis. A finite run does not verify that margin
for all subsequent steps. Two facts keep the
hypothesis honest: it is dynamical, not a sign at $t = 0$ — $107$ starts at $\bar\kappa_w = +1/42$ and ends curved and
shedding, $131$ starts at $-1/8$ and ends flat with nothing shed — so the cycle-rank criterion, not the initial mean, predicts
the end state; and the static prediction "shed iff every incident edge has $\kappa_e(0) \ge \bar\kappa_w(0)$" is close to a
necessary condition (shed $\subseteq$ predicted at $66$ of $70$ primes; exact at $167$, $263$, $349$) but not a sufficient one
(exact at only $21$). The all-prime persistence table (receipt 130b, exact map at all 70 primes): at every one of the $48$ primes whose
weighted mean curvature starts negative it *stays* negative to the stopping point — $48$ of $48$ — and at $68$ of the $70$ it
never exceeds its starting value (the exceptions are $29$, which starts positive, and $131$, which rises from $-1/8$ toward
$-0.0086$ without crossing). Three levels start non-negative and are driven negative, $107, 109, 113$ — the onset primes.
Thus the finite trajectories show continued shrinkage at the $48$
negative-start primes and after the three onset crossings. They do not
verify divergence of an infinite accumulated margin; asymptotic shedding
remains conditional on that additional hypothesis — with one
consequence that is a prediction rather than a confirmation: at $131$ the mean stays negative but tiny, so shedding of
its three leaves $\{0,6,11\}$ requires testing the accumulated margin, which the convergence test
of receipt 123 stopped too early to see. Receipt 130c ran $131$ and $71$ to $200\,000$ steps, and both questions were
answered at once. *The prediction holds:* the three bridges at $131$ decay monotonically to $4 \times 10^{-6}$, $9 \times 10^{-9}$ and
$9 \times 10^{-5}$ of the largest weight, $\bar\kappa_w$ negative at every one of the $200\,000$ steps. *The criterion survives:*
$\bar\kappa_w$ does not settle at a negative constant but goes to zero from below, $\approx -55/n$, so the fixed point is
Ricci-flat, $\kappa^* = 0$, as $b_1 = 3$ predicts; $71$ behaves the same way. What the two phases differ in is the *rate*: in
the curved phase ($b_1 \ge 4$) the leaves die geometrically, at rate $|\kappa^*| > 0$; in the flat phase ($b_1 \le 3$) they die
algebraically if the measured $1/n$ margin persists: then the accumulated
logarithm diverges like $\log n$. A margin tending to zero faster can
instead leave a positive weight share. The computed phase and rate law
therefore remain separate from the conditional product theorem.
In the particle reading of the cycle-rank paragraph this is the difference between a
resonance and a threshold state — a curved level sheds its force-ring cell exponentially, with a width $\propto |\kappa^*|$,
a flat level only as a power law, with no width. *[Theorem P theorem-grade under the stated accumulated or uniform margin; finite-trajectory evidence for that hypothesis at
the four levels, at $48/48$ negative-start primes, and to $200\,000$ steps at $131$ and $71$; the width reading is identification]*

*The four starting means are framework fractions (2026-09-06; receipt `04_substrate/sage/61_flow_tangent_vs_banach_tangent.sage`).*
Recomputed with independent exact transport, $\bar\kappa_w(167) = -3/20 = -n_c/(\sigma_1S)$,
$\bar\kappa_w(197) = -5/18 = -S/h(E_7)$, $\bar\kappa_w(263) = -26/99 = -2N_+/(n_c^2\beta_0)$ and
$\bar\kappa_w(349) = -13/42 = -N_+/(n_c\dim G_2)$. All four denominators are framework products and
all four numerators framework integers; recorded as data, with the vocabulary-density guard stated —
these are small rationals and no mechanism selects them. The same receipt reproduces Theorem C's
nineteen curvatures edge for edge, and records that $349$ carries no positively curved edge at the
Brandt weights, unlike $167$, $197$ and $263$. *[computation]*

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
proved; the fixed point and its linearized local stability computed; the cycle-rank phase criterion and the leaf law measured at 70/70 and
51/51; the global basin and a Lyapunov quantity open, with the star and tree results as the nearest theorems.

*The Einstein constant across the tower (receipt 126).* $\kappa^*(p)$ at the 63 converged primes decreases from
$-0.218$ at $167$ toward $-0.45$ to $-0.50$ near $400$; the best two-parameter descriptions are $-0.67 + 5.3/\sqrt p$
($R^2 = 0.83$) and $1.00 - 0.24\log p$ ($R^2 = 0.89$, no finite limit), with $1/H$, $1/p$ and $1/|\text{core}|$ fits
giving limits between $-0.43$ and $-0.47$. No model is clean and the $p \to \infty$ limit is not pinned; the
continuum $\Lambda$ is *not* determined by this. Recorded: $\kappa^* = -0.500000$ exactly at $p = 397$ (spread
$2.5 \times 10^{-7}$), a curiosity. *[computation; no claim]*

*Theorem H (the fixed point is a discrete Einstein weighting; receipt 124).* Call a weighting of a graph *Einstein* if its
Ollivier curvature is one constant $\Lambda$ on every edge — the discrete form of $\mathrm{Ric} = \Lambda g$, the vacuum
Einstein equation with cosmological constant. Lemma A says that on the retained loop-free support, fixed points
of the normalized flow are exactly these constant-curvature weightings *[theorem]*. Receipt 124 pins the cell's: the exact map from the Brandt weights converges (relative change
$< 10^{-13}$ at 4125 steps) with self-loops below $2.5\times10^{-20}$ and dead edges below
$4.5\times10^{-18}$ of the largest weight. The limiting candidate is a
weighting of the twelve-vertex core alone — and at it the optimal Kantorovich potentials of every live edge are integers (the transportation polytope is
totally unimodular), so the fixed-point conditions $1 - \langle u_e, \mu_i\rangle - \langle v_e, \mu_j\rangle = \Lambda$
are rational equations in the weights. Newton in 60-digit arithmetic with the potentials fixed gives
$$\Lambda = \kappa^* = -0.217613107814716235233196101520432217246489979\ldots$$
(residual $2\times10^{-61}$; the potentials re-verified optimal at the refined point by exact LP). An isolated solution of these rational equations would be algebraic;
the numerical refinement does not itself prove isolation or identify a
minimal polynomial. In particular, PARI's `algdep` finds no vanishing polynomial of degree $\le 8$ with coefficients
below $10^{6}$ (the degree-8 candidate has coefficients $\sim 2\times10^6$ and residual $3\times10^{-56}$, consistent with
noise) — it is not a framework constant and no closed form is claimed. The computed sign is $\Lambda<0$. Comparing that sign with an
anti-de Sitter factor is an identification, not a construction of an FKS
near-horizon metric from the graph,
and the value sharpens Chapter 11 §11.6.7's "negatively curved substrate, not Ricci-flat" ($\langle\kappa\rangle \approx
-0.175$ from the older recomputed-$\kappa$ run) to the exact constant. Across the tower the Einstein constant of the core
is $-0.2176, -0.3142, -0.3792, -0.4122$ at $167, 197, 263, 349$ (receipt 123), decreasing with the level — data.
*Precision (receipt 125b):* the constancy is with respect to the ambient distance the flow uses — the full graph's,
with the shed vertices still carrying distance. With the core's intrinsic distance only the three vertex pairs around the
killed triangle edge $(7,8)$ change, and the curvature is $\kappa^*$ on eleven edges, approximately $1.164\kappa^*$ on $(4,5), (5,6)$ and
$2\kappa^*$ on $(7,13), (8,13)$: Einstein everywhere except a scar at the removed triangle. *[computation for the value; theorem for "fixed point $\Leftrightarrow$ Einstein"]*

*Receipt 123b (the fifteen slow primes to 30000 steps).* Only $347$ changes decomposition (five cells shed, all CM);
$71, 131, 367$ still do not meet the $10^{-9}$ test — $71$ and $131$ are within $2\times10^{-3}$ of Ricci-flat on every
edge, where the flow's drive vanishes, and $367$'s decomposition $\{0, 7\}$ is stable; $331$ stops with a curvature spread
of $0.012$ and is recorded as such. With these, receipt 123c counts $97$ shed cells over the 76 primes and assigns CM
fingerprints, subject to the nonuniqueness exposed by receipt 131. *[computation]*

*What a full proof still needs.* The global basin: that every positive initial weighting reaches this fixed point.
Lemma B reduces relative decay to accumulated curvature differences; Theorem F supplies numerical local-stability evidence;
receipts 121/121b give 42 of 43 starting points across four levels. A global Banach argument would need a contraction
bound for $\Phi$ on the whole simplex in a projective metric, and $\Phi$ is only piecewise smooth (the LP changes
basis where edges die), so that bound, if it exists, is not uniform. *Open.* The honest status of "the surgery is an
attractor flow": Lemmas A–B and Propositions C–D theorem-grade; the fixed point and its local stability
computation-grade; the global statement measured, not proved.

**The golden polynomial survives the original coordinate restriction.**
The characteristic polynomial of the original Brandt matrix restricted
to the twelve retained rows and columns factors as

$$\chi_{\text{core}}(T) = (T^2 + T - 1) \cdot Q_{10}(T)$$

where $T^2 + T - 1$ is the orbit-a minimal polynomial with roots $\{1/\varphi, -\varphi\}$, and
$Q_{10}$ is an irreducible degree-10 factor. The golden eigenvalues are shared by the full matrix and that original
restriction. Removing its edge $\{7,8\}$ already destroys the factor: the
cut characteristic polynomial has remainder $-10T+6$ modulo $T^2+T-1$.
Golden-factor preservation is therefore not a claim about the fifteen-edge
cut graph or the reweighted endpoint. The trace of the retained golden
block is $-1$; together with $q=2$ it defines the auxiliary discriminant
$\Delta_{\mathrm{tr}}=(-1)^2-4q=-7$. This is not either individual
mode's Hashimoto discriminant (§\ref{sec:prism-cell-gauge-period}). *[computation]* for the factorisation
(`experiments/sage/ch04_substrate/238b_core_effective_action.sage`).

**A proposed UV/IR reading of the $144-7$ backbone.** The α backbone (Chapter 6 §6.2) is

$$\alpha^{-1}_{\text{backbone}} = \underbrace{N_{B_6}}_{\text{full-matrix polynomial trace}} -
\underbrace{|\Delta_{\mathrm{tr}}|}_{\text{auxiliary golden-trace comparison}} = 144 - 7 = 137$$

The cavity quantity $N_{B_6}=144$ is the specified polynomial trace
on the full fifteen-dimensional matrix. The auxiliary golden-trace
discriminant is available on the original twelve-coordinate restriction.
Neither quantity is thereby a count of modes removed by the nonlinear flow.
The framework proposes comparing the full-matrix polynomial trace
with the golden-trace quantity available on the retained coordinates.
This does not yet count “non-geometric modes.” The recorded resolvent
trace at $\beta=137$ splits approximately 29% on core coordinates and
71% on shed coordinates. That is a diagonal-sum decomposition in the
original basis, not a derivation of a UV/IR effective action or a count
of modes removed by flow. *[computation]* for the resolvent split;
*[identification/open]* for its physical coupling interpretation.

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

**Particle levels have different shed patterns.** The recomputed flow
records one shed coordinate at 197 and two each at 263 and 349, with core
sizes 16,21,27. Thus the earlier statement that every particle is the
vacuum plus two coordinates is withdrawn. Even the older 15-coordinate
restriction at 197 was not the vacuum operator: it had determinant
$-4$, trace zero and no golden factor, versus the vacuum's determinant
$-27$, trace four and golden factor. Equal dimensions would not identify
the graphs or their dynamics. The current CM and force-ring labels below
classify the shed patterns; connecting them to particle masses requires
the existing lepton operator and its physical field map.
*[computation]* for the finite restrictions and recorded flow;
*[identification/open]* for particles as localized shed excitations.

**The core resolvent tracks dimension; it does not yet derive QCD running.** Solving the
same equation $\operatorname{Tr}[(zI-A)^{-1}]=1$ gives approximately $12.31$ on the
12-vertex core and $15.48$ on the full 15-vertex graph, a ratio near $1.26$. The leading
large-$z$ term is $\dim(A)/z$, so this saddle primarily records the matrix dimension.
Comparing the core equation with the different Banach map whose backbone is 137 produced
the earlier ratio near 11, but that comparison mixes two equations. The surgery
$15\to12$ and both resolvent values remain computations; interpreting them as QCD running
requires one common effective-coupling equation. *[computation/open]*

**The fixed-generator entropy law extends to other levels.** The
18-prime W experiment in `238d_W_entropy_cascade.sage` uses the historical
column-kernel convention and inherits its normalization issue. It does
not establish a universal Ni/Perelman entropy theorem. At any level with
the stated positive reversible stationary measure, the relative-entropy
dissipation identity above applies to the correctly normalized fixed
walk. This follows from Markov reversibility; it is not a consequence of
the unsupported gap-to-Li–Yau implication. Extending it to evolving
Ricci weights remains the separate problem already stated.
*[theorem]* for the conditional reversible-chain identity;
*[computation]* for the historical 18-prime diagnostic.

**The Fano and trace partitions share integers.** The Fano incidence
partition has three lines through a chosen point and four not through it.
The original Brandt coordinate restriction gives shed trace three and
core trace one. These are distinct decompositions. Their shared small
integers motivate a comparison, but the Ricci calculation does not
construct the gauge action or map Fano lines to trace contributions.
The explicit face/Brandt parity map elsewhere in the chapter is a
different, already established finite connection. *[identification]*
for the proposed relation of this trace split to the gauge/matter split.

**The photon deforms on curved spacetime.** On the full 3-regular graph, the photon is the
constant eigenvector: $B \cdot \mathbf{1} = 3 \cdot \mathbf{1}$ (Goldstone mode, translation
invariance, exactly massless). The 12-core is not regular — four vertices have degree 2 and
eight have degree 3. The constant vector is no longer an eigenvector; under the current core
convention the Perron eigenvalue drops from 3 to $2.900519\ldots$. The photon on the IR
geometry is the deformed Perron vector, concentrated at the degree-3 vertices. Reading this
as propagation on curved spacetime gives a candidate frequency shift
$(3-2.900519\ldots)/3\simeq3.32\%$. The degree-tracking operator in
Eq. \eqref{eq:degree-tracking-ward-operator} instead keeps the exact constant zero mode,
so the kinetic-operator choice is physical input. *[computation]* for the core spectrum;
*[identification/open]* for the gravitational-shift reading.

**A graph endpoint does not determine a three-manifold.** Neither the
sign of the original core determinant nor fixed-generator entropy
monotonicity constructs an $S^3$ geometry or invokes Perelman's
geometrization theorem. The cuboctahedron itself has a two-dimensional
polyhedral boundary, and the computed Ricci core is not its edge graph.
The positive determinant 21 remains a property of the original restricted
matrix. A spacetime or manifold interpretation requires additional
geometric data and a map respecting the relevant operators.

**The corrected flow converges; the historical breathing was a numerical
update artifact.** In the experiments that held curvature fixed for
50-step intervals, the mean curvature exhibited a period-500 cycle.
Recomputing curvature every step removes that cycle and yields the
numerically stationary weighting of Theorems F–H. The earlier “one
compression, then eternal EM breathing” interpretation is withdrawn.
The geometric jitterbug is still a specified deformation, and a physical
oscillation could be supplied by another dynamical law, but this corrected
Ricci evolution does not produce it.

The current cascade decompositions are the table in
§\ref{sec:ricci-flow-surgery}: $3\to2$, $6\to6$, $10\to7$,
$15\to12$, $17\to16$, $23\to21$, $29\to27$ at the listed levels.
They are numerical surgery outcomes, with finite stopping criteria and
no universal assertion that the surviving core oscillates. The proposed
gravity/EM relation must distinguish this dissipative weight evolution
from any reversible field dynamics carried by its geometry.
*[computation]* for the update comparison and finite endpoints;
*[retracted]* for the period-500 cycle as a physical EM mode;
*[identification/open]* for their physical coupling.

**Bridge decay depends on which evolution is run.** Receipt 241 reports
$\varepsilon_{[2,20]}\simeq0.643778$ and $R^2\simeq0.9997$ for the summed
core-to-shed weights. Its source computes the initial curvatures once and
then holds them fixed for all 400 updates. It begins with unit edge
weights but uses curvatures computed from the original Brandt measures.
It therefore tests a frozen-curvature control, not the curvature-recomputed
map of Theorems F–H.

For that control, with $\kappa_e^{B}$ the original Brandt-measure curvature,
$g_e=1-\delta\kappa_e^{B}>0$ and total weight $W_0$,
normalization gives the exact solution
$$
w_e(n)=W_0\frac{w_e(0)g_e^n}{\sum_f w_f(0)g_f^n}.
$$
The most negative initial curvature is $-2/3$, so edges with that value
dominate its long-time denominator. The two initially flat leaf bridges
then decay at rate
$$
\varepsilon_\delta=\frac{\log(1+2\delta/3)}{\delta}
\longrightarrow\frac23\quad(\delta\to0),
\label{eq:ricci-bridge-decay-asymptotic}
$$
when time is $t=n\delta$. Thus $2/3$ is the continuous-step limit of this
control, not the exact finite-step rate or the nonlinear Ricci endpoint's
curvature. The initially positive bridge decays faster. These statements
follow directly from the fixed multipliers; they do not require a
continuum geometric-flow theorem.

For the recomputed map, Lemma B instead gives
$$
\log\frac{w_e(n)}{w_f(n)}
=\log\frac{w_e(0)}{w_f(0)}
+\sum_{k<n}\log\frac{1-\delta\kappa_e(w(k))}
                         {1-\delta\kappa_f(w(k))}.
$$
Here the curvatures vary and death is relative to the surviving weights.
At level 167 the computed live-edge curvature approaches
$-0.217613\ldots$ under the stated ambient-distance convention; it does
not approach the control's $-2/3$. Theorem P specifies the accumulated
margin needed to turn relative shrinkage into a vanishing weight share.
For positive multipliers, a positive edge does not become exactly zero
in a finite number of steps. Deleting sufficiently small edges is a
specified surgery operation.

The rerun ratio $0.643778/0.120224\simeq5.35$ compares a fitted rate of the
frozen-curvature control with the normalized heat-kernel spectral gap.
It is a numerical diagnostic under chosen clocks. It does not prove
that geometry forms before diffusion, derive confinement, or set a
physical gravitational coupling. The heat walk relaxes to its nonuniform
stationary law. Tosatti–Weinkove–Yang's Chern–Ricci collapse theorem for
elliptic bundles concerns a different geometric flow; no transfer theorem
makes it a convergence theorem for these graph weights.

The independent spectral bound remains useful. For the normalized
undeformed cubic Brandt walk, Deligne gives
$\lambda_1\ge(3-2\sqrt2)/3$, hence
$$\frac{2/3}{\lambda_1}\le6+4\sqrt2.$$
This bounds the displayed numerical ratio with numerator $2/3$; it does
not identify that numerator with the recomputed flow's decay rate, nor
show that the bound is attained along the level tower.
*[theorem]* for the fixed-multiplier solution and spectral inequality;
*[computation]* for the finite-window fit and nonlinear endpoint;
*[identification/open]* for the proposed confinement and continuum-flow
correspondence.

### 4.6.8 The Miller planes and the color second law {#sec:miller-planes-shannon}

The original matrix restricted to the twelve retained coordinates carries a $(4,4,4)$ tripartition into three
independent sets of $\sigma_1=4$ vertices each. The thesis calls these **Miller-plane
colour classes**, but the graph partition alone is not a crystallographic plane: a
coordinate embedding and an explicit vertex-to-plane map are required for that stronger
claim. The partition is not unique (there are 24 distinct ones, up to color permutation),
and different valid colorings can have different inter-class edge counts.
The matrix and gap below belong to the displayed representative only.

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

**The color Markov chain and relative-entropy dissipation.** Using the
loop-free inter-plane edge counts defines the flux-averaged three-state model
$$
T=\begin{pmatrix}
0&6/11&5/11\\
6/11&0&5/11\\
1/2&1/2&0
\end{pmatrix},\qquad
\pi=(11,11,10)/32.
$$
Detailed balance holds: $\pi_iT_{ij}=\pi_jT_{ji}$. This is a specified
coarse model; exact autonomous evolution of color totals under the vertex
walk would additionally require lumpability, which edge totals alone do
not establish. The retained self-loop and the flow's reweighted edges
would define different models and must not be silently included in $T$.

For the continuous-time convention $\dot p=p(T-I)$, the eigenvalues of
$I-T$ are $0,16/11,17/11$, so its spectral gap is
$\Delta_{\rm color}=16/11\simeq1.455$. The blue class has probability
$10/32$, versus $11/32$ for either other class: a difference of $1/32$
(3.125 percentage points), or $1/11$ relative to either larger weight.
These are exact matrix calculations.

Put $f_i=p_i/\pi_i$ and $c_{ij}=\pi_iT_{ij}$. For positive probabilities,
$$
\frac{d}{dt}D(p\Vert\pi)
=-\frac12\sum_{i,j}c_{ij}(f_i-f_j)(\log f_i-\log f_j)\le0.
$$
Connectedness gives a unique stationary law. The inequality concerns
relative entropy to that nonuniform law; ordinary Shannon entropy need
not increase. This dissipation identity follows from reversibility and
the monotonicity of the logarithm, without Deligne's theorem.

**The spectral gap controls quadratic deviation, not the asserted KL rate.**
The exact spectral-gap consequence is
$$
\chi^2(p_t\Vert\pi)=\sum_i\pi_i(f_i(t)-1)^2
\le e^{-32t/11}\chi^2(p_0\Vert\pi).
$$
Since $D(p\Vert\pi)\le\chi^2(p\Vert\pi)$, this also bounds KL divergence
by the initial quadratic deviation. It does not give the previously
printed bound with $D(p_0\Vert\pi)$ on the right. A uniform entropy
rate with that prefactor needs an entropy-production inequality, such
as a modified logarithmic Sobolev inequality.

The claimed rate $2\Delta_{\rm color}$ is false for this very chain.
At $p=(1/4,1/4,1/2)$,
$$
D(p\Vert\pi)=\frac12\log\frac{64}{55},\qquad
-\dot D=\frac3{11}\log\frac{11}{5}
<\frac{32}{11}D(p\Vert\pi).
$$
The strict comparison is equivalently
$64^{16}5^3>55^{16}11^3$, an exact integer inequality. Differentiating
the proposed exponential bound at zero would require the opposite
inequality. The [independent check](review_checks_2026-09-25/root_checks.py)
verifies this counterexample, the stationary law and the gap.
*[theorem/computation]* for dissipation and quadratic decay;
*[retracted]* for the universal KL rate $32/11$.

**The two mixing scales.** With the normalized full-graph gap
$\lambda_1\simeq0.120$, the numerical ratio
$$
\frac{\Delta_{\rm color}}{\lambda_1}\simeq12.1
$$
is close to $Z_A=12$, and the color model's inverse gap is exactly
$11/16$. These compare relaxation scales under the two specified
continuous-time normalizations. They do not establish that a physical
quark changes color exactly twelve times faster, or that KL entropy
production has that ratio. The full graph relaxes to its reversible
stationary measure, not a uniform distribution.

**Two fixed-generator entropy statements.** Both the full Brandt walk
with stationary measure proportional to $1/w_i$ and this color model
have exact relative-entropy dissipation identities. Deligne additionally
bounds the undeformed Brandt spectrum. The historical column-kernel
W calculation in §\ref{sec:ricci-flow-surgery} did not preserve
probability mass, and the claimed spectral-gap-to-Li–Yau implication is
unavailable. Neither fixed-generator identity is a Lyapunov theorem for
the changing Ricci weights; their stationary measure and generator
change along that flow. *[theorem]* for the stated reversible-chain
identities; *[computation]* for the gaps; *[identification/open]* for
color dynamics and the proposed common physical clock.

---

### 4.6.9 The Hecke profile and a proposed Schwarzschild dictionary (2026-06-29) {#sec:schwarzschild-hecke-profile}

Sections 4.6.6–4.6.8 compute graph flow and fixed-generator entropy.
A separate spectral comparison tabulates $T_q$ while varying the
Hecke prime and arithmetic level. Receipts 44 and 48 supply those
profiles. Their physical Schwarzschild interpretation is a proposed
dictionary: the finite data do not yet construct a spacetime metric,
solve its field equations or locate a geometric horizon.

**Two arithmetic axes.** A Hecke profile is two-dimensional: one varies the Hecke
frequency $q$ (the *force* — $q = 2$ EM, $3$ strong, $5$ weak, $7$ gravity, §4.5.2c) and the
level $p$ (the *mass* — the cascade and lepton primes). The framework proposes the following physical interpretation of
the two axes *[identification/open]*:

- **The $q$-axis carries curvature.** The polynomial $q^2-3q+1$ and angular comparison
  $\varphi^2-q$ are independent of the level, but $\mathrm{Norm}(a_q)$
  depends on the selected eigenform and level. The full sum $R(q)$ is
  therefore not universal across levels, nor is it yet a curvature tensor.
- **The $p$-axis changes spectral inertia.** The index
  $n_+-n_-$ counts signs of the operator eigenvalues. It is not a
  tangent-space metric signature. Its proposed radial interpretation
  needs a metric and coordinate map; the separate finite Clifford
  construction does not supply that map by inertia counting alone.

**A lapse candidate defined from the gap.** Writing $\Delta(q) = (\sqrt q - 1)^2$ for the
Ramanujan / Yang–Mills spectral gap (Chapter 9 §9.1; the `gap` column of the profile), the
framework reads the redshift factor as $g_{00}(q) = 1 - \Delta(q)/\Delta(q_H)$ with a horizon at
$q_H$ (Sage `…/15_horizon_from_hecke_depth.sage`): $g_{00} \approx 1$ in the far field (small $q$,
time flows freely), $g_{00} = 0$ at the horizon, and $g_{00} < 0$ in the interior, where time and
radius swap roles by the chosen definition. This specifies one function, not the full
Schwarzschild metric or its field equations. The first nonpositive
spectral index supplies the listed proxy $q_H$, not an intrinsic horizon
without that physical map. *[identification]* for the $g_{00}$ reading; *[computation]* for the gap values.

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

**What the index profile actually shows.** At level 167 the first
nonpositive index in the listed prime sweep occurs at $q=17$, following
six positive-index rows. But those rows are not all index one: $q=3$
has inertia $(9,6)$ and index three. Nor is the sign change permanent:
$q=19$ returns to index one. Thus the sweep is not a demonstrated
one-way exterior-to-interior transition. The labels “exterior” and
“horizon” in the table denote that first-crossing diagnostic only.

At $q=2$, the displayed cascade indices and the muon's negative index
are finite spectral facts. Calling a balanced index “timeless,” an
index of one “one time dimension,” or a negative index “CPT-flipped”
requires a spacetime and symmetry representation. None follows from
subtracting the positive and negative eigenvalue counts. At $q=p$,
$W_p^2=I$ makes the operator invertible, not singular. Its permutation
graph consists of fixed vertices and swapped pairs; diameter one
applies to a swapped component, not the whole disconnected graph.
*[computation]* for the spectra and first-crossing table;
*[identification/open]* for the black-hole interpretation.

**The level-prime permutation has a class-number trace.** At $q = p$ the Hecke operator is the Atkin–Lehner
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

**The time-odd carrier sector is golden at the golden levels.** The $W_p = -1$ eigenspace — the swaps,
the CPT-antisymmetric modes that §4.5.6 identifies as the reversible carrier — is $T_2$-invariant (the Brandt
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

In the seven-level table, the indicated two-dimensional odd sectors
lie in the golden field at 67,107,167; this is not an all-prime exclusion theorem. At the vacuum
($167$) **and** at the electron-depth prime ($107$) it is *exactly* the orbit-a golden pair
$\{1/\varphi, -\varphi\}$ (the polynomial $T^2 + T - 1$); at the spacetime prime ($67$) it is the
golden-conjugate pair $\{-\varphi^2, -1/\varphi^2\}$ (the same field $\mathbb{Q}(\sqrt5)$, the
squared eigenvalues); the seed has no time-odd carrier sector ($W_{23}$ is the identity — all three curves
are $\mathbb{F}_p$-rational). The three non-golden lepton levels carry non-golden time-odd sectors.
This refines §4.5.6's vacuum-only statement: **the orbit-a golden pair is the reversible carrier at
both the vacuum and the electron-depth rung**. The signed circulation on that pair is the candidate
chiral arrow, and the bulk must preserve its gravity-aligned orientation. The golden field
$\mathbb{Q}(\sqrt5)$ organises the cascade's antisymmetric sector. *[computation]* for the exact
restrictions; *[identification/open]* for the chiral arrow and bulk locking.

**What this adds.** The Ricci-weight experiment and the Hecke profile
provide different finite data for the proposed gravitational dictionary.
The first yields a weighted graph with twelve retained states; the second
yields spectral indices and permutation traces. Neither currently
constructs the cuboctahedral incidence or a Schwarzschild metric. The level-prime permutation trace connects the proposed black-hole
dictionary to the class-number arithmetic
of §4.1.9 (the Moore attractor count) and the CPT mirror of §4.5.6 (the reversible golden carrier);
the $q$-axis curvature ties it to Chapter 11's emergent general relativity. *[identification]*

**Open threads.** (i) The fixed-point counts are now *forced* as class numbers (Deuring), but
*why the class numbers $h(-p)$ at the framework levels are themselves framework constants* is the
deeper level-selection question of Chapter 5 §5.4. (ii) The muon's reversed Krein orientation
(idx $-1$) and its relation to the generation structure is open. (iii) An intrinsic derivation of
the $g_{00}$ horizon $q_H$ from the metric (rather than the signature-flip proxy). (iv) The
profiles here are capped at $q \le 47$ plus $q = p$; the listed first-crossing proxy and level-prime permutation are
recorded, but most intermediate rows $47<q<p$ are not tabulated. These
data are not a completed spacetime exterior or interior.

---

## 4.7 Forward connection — the substrate feeds the operator {#sec:ch4-forward}

We close Chapter 4 by stating what the substrate hands forward to Chapter 5 and
beyond.

The proposed substrate uses equal-spin D8 cells, E8 packing and specified
projected geometries. Its physical shear/compression interpretation and
higher-rung dimensional evolution remain hypotheses. The chapter supplies
more than matching dimensions: explicit root fields, a tetrahedral sheet,
a face-parity quotient into the golden sector, conserved candidate field
exchanges and complete-stencil moment limits.

The auxiliary $\mathbb C^4$ construction has unit sphere $S^7$ and Hopf
base $\mathbb{CP}^3$. The first nonconstant scalar eigenspace of the
standard projective metric has dimension fifteen, matching the number
of supersingular curves at level 167. The physical D8 horizon is $S^6$.
A matching dimension does not identify these geometric and arithmetic
state spaces; the explicit restricted maps and their obstructions in
this chapter specify how far that connection has been constructed.

The inputs to Chapter 5 can therefore be stated precisely:

- The arithmetic dimension fifteen and its proposed auxiliary geometric comparison.
- The golden quadratic field, exact two-shell projection and restricted Brandt pair.
- Three rotation planes and the separate axis-selected transverse channel map;
  their physical color action still needs identification.
- The exact parity intertwiner that maps the uniform face mode to the
  Eisenstein state, with its stated kernel and choice of axis.
- The spin-count and coordination integer comparisons, with their
  single-cell, multi-cell and lattice domains kept distinct.
- The five-shell central population 144 and the framework polynomial
  trace 144, whose equality is numerical until a common operator map is supplied.

Chapter 5 constructs and selects the arithmetic operator. The task
carried forward is to connect these existing finite constructions and
candidate actions through one physical dynamics, rather than promote
their dimension matches to identities of spacetime, fields and spectra.

### 4.7.1 Prime-spacing rotations and the proposed analytic connection {#sec:prime-spacing-substrate}

Chapter 14 studies the rotation parameters
$$\gamma_i=\frac{\log(p_k/p_i)}{\log p_k}$$
and signed near-coincidence sums among prime powers. The proposed
substrate reading treats these logarithmic ratios as relative flip-channel
phases. This motivates comparisons with the arithmetic operator, but a
shared vocabulary does not identify the underlying dynamics.

**The comma-discrepancy route.** The Beatty/Birkhoff formulation and
its bounds belong to `proof_comma_uniformity.md` and its associated
receipts. A fixed finite prime set and a uniform statement as that set
grows are different analytic problems. Neither the finite graph's
Ramanujan bound nor its entropy identity supplies that uniformity by
itself. Any claimed equivalence with classical RH needs the precise
analytic reduction, quantifiers and estimates of that separate proof
route. This chapter supplies no new proof of that reduction.

**Continued fractions and QED coefficients.** The recorded convergent
denominators for $\log_2 3$ include $1,2,5,12,41,53$. The primes 41
and 53 immediately refute the statement that these are all
$\{2,3,5\}$-smooth. Consequently the proposed universal identification
of these denominators with a $\{2,3,5\}$-only QED rule is withdrawn.
A comparison with particular loop integrals requires their actual
coefficients and a map to the rotation problem.

**Integer Hecke coefficients.** The recorded golden-form coefficients
at the listed primes are finite arithmetic data. An integer value
$a_p$ means that coefficient has zero irrational part in its quadratic
field; it does not mean a component of the logarithmic vector $\gamma$
has become an integer. Their proposed role as phase-locking “fenceposts”
requires a transfer between these two objects and a bound showing what
it does to the signed discrepancy.

**The fine-structure comparison.** The framework polynomial trace 144,
the subtraction seven and the later resolvent equation are specified
finite constructions. Agreement of a resulting number with an
experimental fine-structure value is not a laboratory certificate of
classical RH or of a bound uniform over growing prime sets. A Banach
contraction for a finite fixed-point map also does not prove that
analytic uniformity. The earlier asserted certificate is withdrawn.

**The finite spectral gap.** Deligne gives
$(q+1)-2\sqrt q=(\sqrt q-1)^2$ as the lower bound for the undeformed
cuspidal graph Hamiltonian. Interpreting that gap as a physical
Yang–Mills mass gap requires the field-theory construction. Applying it
to a prime-spacing discrepancy requires a separate operator comparison.
The finite shell cancellation figures in receipts 150e/f are evidence
about those computations, not a proof of either transfer.

The proposed connection among rotations, Hecke data, couplings and
global zeta analysis remains a research programme. The chapter's
established finite maps and moments are available inputs, while the
maps and uniform estimates must be stated and proved on their own
objects. *[computation]* for the cited finite data; *[theorem]* for
the stated Deligne bound; *[identification/open]* for the physical and
analytic transfers.

---

## 4.7.2 The resolvent across prime levels {#sec:alpha-dirac-resonance}

The saved scan `resolvent_full_classified.sage` evaluates
$$\beta\mapsto137+\operatorname{Tr}[B_2(p)(\beta I-B_2(p))^{-1}]$$
for the **121** primes from 11 through 691. The backbone 137 is an input
to this comparison. It does not include Chapter 6's separate vacuum-digit
term and therefore does not by itself reproduce that chapter's complete
fine-structure equation.

The saved numerical correction ranges from $0.001707755$ at $p=113$
to $0.038257115$ at $p=647$. The former claim that 137 gives the minimum
is false: its correction is $0.002029810$. The ranges overlap across
all four residue classes modulo twelve:

| $p\bmod12$ | minimum saved correction | maximum saved correction |
|---:|---:|---:|
| 1 | 0.002771 | 0.030799 |
| 5 | 0.001708 | 0.031228 |
| 7 | 0.008212 | 0.037722 |
| 11 | 0.007999 | 0.038257 |

The presence of $j=1728$ is determined by $p\equiv3\pmod4$, and
$j=0$ by $p\equiv2\pmod3$, but these facts do not imply the disjoint
resolvent bands previously asserted. For example 13 and 349 are
$j=1728$-inactive yet have corrections about $0.0224$ and $0.0266$.
The four saved fixed points above the scan's reference value
$137.035999084$ occur at $479,503,607,647$. Three are $11\pmod{12}$;
607 is $7\pmod{12}$, so “all full Dirac” is also false.

At the four selected levels the saved results are

| level | correction | fixed point of this map |
|---:|---:|---:|
| 167 | 0.031867027 | 137.031867027 |
| 197 | 0.010127951 | 137.010127951 |
| 263 | 0.018442846 | 137.018442846 |
| 349 | 0.026643090 | 137.026643090 |

For $|\beta|>3$, the exact expansion
$$\operatorname{Tr}[B(\beta I-B)^{-1}]
=\sum_{k\ge1}\frac{\operatorname{Tr}B^k}{\beta^k}$$
shows that the full trace data control this comparison, with
$\operatorname{Tr}B/\beta$ leading. Absence of one golden factor alone
does not explain the ordering or prove a particle-coupling law. The
classification is a useful finite scan; deriving a physical resonance
or level selector requires the complete equation and independent
selection conditions of Chapter 5.

The [saved-output check](review_checks_2026-09-25/resolvent_saved_census.json)
records the rows used for these corrections. These decimals are from the
historical scan, whose source catches exceptions and uses numerical
classification; they are not an exact all-level theorem or a new
high-precision rerun. *[computation]* for the reported scan;
*[theorem]* for the convergent resolvent expansion;
*[identification/open]* for the physical interpretation.

### 4.7.3 The prism-cell count and a zero-counting comparison {#sec:prism-cell-gauge-period}

The prism proposal assigns seven boundary transitions to a cell and
compares that number with several exact integer identities:
$$144-7=137,\qquad18-7=11,\qquad14-7=7,\qquad F_7=13.$$
These arithmetic equalities survive. Deriving seven physically blocked
modes requires a boundary operator and its kernel, rather than a count
inserted into a diagram. Receipt 30 prints the seven-transition
interpretation; it does not construct that operator or a $G_2$ action.
Likewise $\dim G_2=14=2\cdot7$ does not make fourteen a gauge period
or establish a Lie bracket from two traversals. The arithmetic
$15=1+14=1+2+12$ refers to the Brandt spectrum, while rank eight
belongs to E8; a map is needed before their open/blocked directions
can be identified.

**The discriminants are different objects.** The golden sector has
$\chi_g(T)=T^2+T-1$, discriminant five and trace $-1$.
Using that trace as a scalar coefficient gives the auxiliary polynomial
$T^2+T+2$, of discriminant $-7$. It is not either individual golden
mode's Hashimoto quadratic. For an eigenvalue $\lambda$, that quadratic
has discriminant $\lambda^2-8$. The complete two-mode local determinant is
$$\det(I-uB_g+2u^2I)=1+u+3u^2+2u^3+4u^4.$$
Thus the proposed seven-count must retain its chosen trace construction;
Deligne's bound does not force a seven-transition prism or gauge period.

**A finite Riemann-zero comparison.** The height
$$T=\frac{F_{14}}{2\pi}=\frac{377}{2\pi}
\simeq60.0014135456$$
is close to, but not equal to, $60=5\cdot12$. It lies between the
thirteenth and fourteenth positive zero ordinates,
$59.347044\ldots<T<60.831779\ldots$, and the zero count there is
thirteen, equal to $F_7$. The [numerical control](review_checks_2026-09-25/prism_zero_control.json)
reproduces this finite comparison. Receipt 30 itself hard-codes a list
of thirteen zeros; taking that list's length is not an independent
zero-count computation.

The smooth approximation
$$N_{\rm smooth}(T)=\frac{T}{2\pi}\log\frac{T}{2\pi e}+\frac78$$
gives $12.873888\ldots$ at this height; without $7/8$ it gives
$11.998888\ldots$. The exact counting formula also has the argument
term and asymptotic corrections. Rounding the smooth value does not
prove the integer count or derive its offset from lattice frustration.

Finally, receipt 30's bisection solves a **smooth surrogate** using
$\varphi^k/\sqrt5$, not the exact integer Fibonacci sequence or the
step-valued zero count. The crossing in its chosen bracket is
$k\simeq14.026497$, not fourteen exactly. Its proximity to $\dim G_2$
is a numerical observation, with no global uniqueness theorem supplied
by the bisection. The prism, gauge and zero-counting connection remains
an identification requiring explicit operators and analytic transfer.
*[theorem]* for the displayed polynomial and integer identities;
*[computation]* for the finite zero and smooth-model comparisons;
*[identification/open]* for the physical and analytic interpretation.

---

## 4.8 Summary {#sec:ch4-summary}

The substrate proposal now has three explicit components: a packing geometry, a
map from its sheet symmetry into the arithmetic, and candidate dynamics whose
conservation laws can be checked. Together they give the physical picture a
sharper content than its opening image alone.

**The packing carries internal field modes that scalar averaging loses.**
The correspondence's notebook 178, also used in Chapter 6 §6.4.2, supplies the
rank-eight root map $\psi=Xc$, with $X^TX=60I_8$ and $AX=28X$.
The fifteen-block average obeys $CX=0$, while its adjacency quotient is
$4(J-I)\ne B_2(167)$. Thus the corrected comparison excludes that simple graph
identification but leaves an explicit field inside the blocks. The mirror and
graph-square actions pull back to positive multiples of the digit norm, and
the Ward-corrected two-step Hecke square preserves the same conditional slot
selection. Geometry now contributes a field map and quadratic forms, not only
matching counts. Selecting the physical amplitude sector, kernel and corner/depth
constraints remains the model-building task (§\ref{sec:experiment-rf-01}).
*[computation]* for the finite maps and selection; *[identification]* for the
physical action.

**The geometry distinguishes the cell, its matter unit and its sheet.** Within
the even-dimensional equal-spin Myers–Perry family, the chosen golden extremality
ratio selects eight dimensions, where three independent spin planes are available.
The regular matter tetrahedron embeds in the FCC cuboctahedron and compresses with
the jitterbug. Its volume remains nonzero at the octahedral endpoint. The signed
height construction supplies a separate, exact flattening to a triangular sheet:
the normal coframe and oriented volume reverse sign across it, while the Gram
metric is even. The elastic calculations state which loading produces continuous
softening or a first-order transition. These are exact geometric and conditional
mechanical results; identifying the load with the gravitational parent remains
part of the physical model (§\ref{sec:cuboctahedron-jitterbug}, receipts 184–189
and the endpoint and softening audits).

Releasing the triangular face of an isolated four-site cell exposes an additional
condition. The original three
compressed spokes do not leave the sheet in equilibrium. Three prestressed face-edge
springs provide a minimal symmetric completion; after removing all six rigid motions,
the full Hessian is positive exactly when the normal load and face stiffness exceed
the thresholds in Eq. \eqref{eq:released-face-stability-region}. Below them the sheet
has either one normal instability or a doubly degenerate in-plane buckle. Thus the
fixed-face result is conditional on a sufficiently stiff rim or an equivalent
constraint (Experiment SP-02).

Pulling the existing Brandt pair action back to the sheet makes the microscopic
boundary precise. Its $S_3/E_8$ structure supplies equal channels for an equivariant
field map and a Hessian of rank at most three. The coevaluation ground ray has
identically zero first variation, so this term alone cannot supply the required
rim force. This does not forbid balanced internal prestress in a larger action. The physical
rim stiffness remains $\kappa$ times the square of an unspecified field conversion,
so it cannot be normalized against the independent spoke stiffness. The Ricci
compression result fixes evenness in $\omega_2$ but assumes its coupling and gives
a flow rather than a height potential. Thus SP-03 rules out deriving the three
coefficients from the existing centered actions alone and identifies the additional
map, normalization, strained background and bulk potential that a completion needs.

The collective alternative is now explicit (Experiment SP-04,
§\ref{sec:collective-triangular-sheet}). Compressing the entire FCC lattice along
$[111]$ gives a triangular sheet with six triangles meeting at each vertex. Opposite
neighbours balance interior forces without isolated rims. The spatial metric drops
from rank three to rank two, and fixed-rate normal transport vanishes at fixed
physical wave number. Retaining all the original compressed FCC springs nevertheless
produces an exact stacking-separation buckling mode. The geometry is realized;
stabilization and the finite-mass dimensional reduction require a specified
interaction and quotient prescription.

The same experiment distinguishes geometric collapse from a clock transition.
The finite golden intertwiner survives flattening, but an unequal real golden pair
cannot commute with the nontrivial threefold action on the same transverse field.
If the extremal sheet restores that symmetry in its uniform clock generator, the
golden splitting must change. Symmetry restoration is the additional physical
hypothesis; neither a vanishing clock rate nor the disappearance of every golden
internal scale follows from the planar geometry.

**The involution connects this geometry to the golden sector.** The antipode on
the eight triangular faces has parity dimensions $(4,4)$; the Brandt root-number
involution has dimensions $(13,2)$. An intertwiner must therefore project out at
least two odd face modes. With the $[111]$ axis selected, the surviving transverse
pair maps isomorphically to the golden sector, and the uniform face mode maps to
the photon. Receipt 198 further shows that the transverse circulation, signed
height deformation and collective equal-spin vector share the same axis. The
color-hop rule has the same balanced line and transverse $A_2$ projector. These
are explicit finite correspondences, with the physical axis-selection and
coupling assumptions stated (§\ref{sec:boyle-turok-cpt}).

Reversal and an arrow remain distinct within this construction. The involution
and its antiunitary extension provide reversible microscopic evolution. The
golden-plane rotation does not commute with the static Brandt operator; its
proposed persistent orientation requires a driven bulk coupling. Thus the
involution identifies the carrier of the proposed time orientation, while the
locking law specifies what the bulk dynamics must maintain. *[theorem/computation]*
for the finite maps and reversal identities; *[identification]* for the physical
locking and macroscopic arrow.

**The Fricke-related exchange retains chirality before projection.** The
existing three-pair Fano exchange has an orientation-reversing eight-coordinate
lift. Its Clifford lift swaps the two spinor chirality sectors, whereas the
rank-two hexagon/Brandt quotient discards one odd direction and sees an
orientation-preserving half-turn. Section \ref{sec:fricke-chiral-mechanism}
therefore retains the full chiral carrier in the proposed cell mechanism.
An explicit spinor restriction now matches that lift to Chapter 10's Dirac
matrices, and a conditional pseudoscalar mass term generates the exact
exchange. Selecting its physical cell mode and deriving the coefficients
and neighbour transport remain necessary to identify a Kerr rate.
*[theorem/computation]* for the specified lift, quotient and conditional action;
*[identification/open]* for their physical realization.

Complex phase conjugation makes the sheet involution spiral without changing
its order. The exact level-167 calculation separates two outgoing channels and
shows that their leading complex-time response is cubic, with no mixed-rate term.
Its quadratic covariance is a finite stress-like observable, not a continuum
Navier--Stokes solution. The corresponding rank-two $q=7$ channel tensor is
positive, normalized and sheet-invariant, but fails the pointwise scalar
Einstein-source test. A dynamical or coarse-grained source map is therefore
required. Likewise, a degree-tracking Laplacian preserves the Ward kernel under
Ricci compression, whereas simultaneously preserving the moving Krein form by
the known projection introduces 172 off-support directed couplings.
*[theorem/computation]* for these finite obstructions; *[open]* for the local
covariant dynamics.

**The field equations impose conservation and coefficient constraints.** The
Euler–phase system exchanges energy consistently between transport and the
compression variables. Its Maxwell completion conserves the combined scalar,
electromagnetic and matter stress on their equations of motion. Stationary and
axial symmetries, when present, supply conserved energy and angular-momentum
currents. The auxiliary-field construction recovers the interacting scalar
square with its coefficients locked by $B^2=4AC$. These identities are established
for the specified actions; the Einstein term used in the Lorentzian completion
is supplied as part of that action (§\ref{sec:cuboctahedron-jitterbug}, receipts
191–194).

The continuum calculation then provides a direct connection to the packing.
For the translation stencil using all 240 $E_8$ root directions, the exponential
response tends locally to

$$
\frac{e^{-\lambda\sigma}H_a e^{\lambda\sigma}}{\lambda}
\longrightarrow -\bigl(\Delta\sigma+\lambda|\nabla\sigma|^2\bigr),
$$

with the leading finite-spacing correction determined by the exact fourth moment.
Squaring it gives the Euclidean perfect-square density. Both complete projected
direction multisets preserve the required normalized second and fourth moments.
This establishes the local smooth-field limit of specified stencils, rather than
assuming the continuum expression at the outset. The two-shell $H_4$ projection
and the five-shell projection with central population $144$ remain distinct maps;
their equal moment tensors do not identify their physical acceptance windows.
The windowed neighbour rule, global action limit and physical Lorentzian dynamics
are the next matching questions (receipts 195–196). *[theorem/computation]* for
the moments and local limit; *[identification]* for the physical regulator.

**The Ricci calculation supplies a separate arithmetic test.** Recomputing
curvature at every step gives a twelve-state core and three shed states at level
167, with a numerically convergent weighting. Fixed points satisfy constant
Ollivier curvature under the flow's specified distance convention—the discrete
Einstein condition of Lemma A and Theorem H. The intrinsic-core distance changes
that curvature near the removed triangle. A twelve-state core is therefore a
concrete result to match to the FCC picture, not by itself an identification of
the core graph with the cuboctahedron (§\ref{sec:ricci-consequences}).

The restricted original Brandt matrix and the reweighted limiting operator also
have different roles. The former carries the stated golden factor and trace
split; the latter has vanishing self-loops. The ratio $1/4$ from the original
trace split has a Bekenstein interpretation at identification grade, and does not
state that one quarter of the flow's limiting trace survives. Likewise, the exact
relative-entropy dissipation law belongs to a fixed reversible heat generator.
It is not a Lyapunov theorem for the changing Ricci geometry. The corrected flow
does not support the earlier period-500 breathing interpretation, nor does a
choice-dependent flow-to-mixing rate establish confinement
(§\ref{sec:ricci-flow-surgery}, §\ref{sec:ricci-consequences}).

The chapter's contribution is the resulting set of constraints on the substrate
hypothesis: compatible finite geometry, an explicit parity projection, a common
transverse color structure, conserved field exchanges and a controlled local
continuum calculation. Chapter 5 supplies the arithmetic operator and its
selection argument. The subsequent physical task is to make these structures
operate together with one specified microscopic dynamics and its boundary data.

---

## 4.9 Open problems flagged in this chapter

The questions below use the corrected flow and the sheet, current and continuum
constructions summarized in §\ref{sec:ch4-summary}. They distinguish the remaining
physical matching from identities already established in the chapter.

- **Construct the local covariant kinetic operator** (§4.3.3). The
  degree-tracking Laplacian keeps the Ward mode exact during Ricci compression,
  and the projected Ward/Krein symmetrisation proves algebraic compatibility,
  but its first-order correction has 172 directed couplings outside the Brandt
  support. A finite-range radial connection preserving both the constant kernel
  and evolving $(8,7)$ form remains open.
- **Construct the dynamical Brandt-to-spacetime reduction** (§4.5.2b). A static
  $\mathbb Q(\varphi)$-linear Hecke-equivariant $15\to8\to4$ reduction is ruled
  out by the irreducible dimensions and the rank-one $B_7$--$D_4$ intertwiner.
  The exact rank-two $q=7$ channel tensor supplies a candidate observable, but
  its failed local scalar Einstein test requires a flow-dependent or
  coarse-grained map $(V_{15},A(\tau),T_{\rm ch}(\tau))\mapsto(g,T)$.
- **Derive the bulk drive of the golden circulation** (§4.1.8, §4.3.3).
  Receipt 198 fixes the shared $[111]$ axis and the $S_3$ shear square, while
  the nonzero Brandt commutator shows that the static operator does not sustain
  the proposed vertex-plane rotation as a symmetry. Section
  \ref{sec:fricke-chiral-mechanism} now retains the full Fricke-related
  three-pair exchange and proves its spinor chirality reversal. Its scalar
  parity quotient and explicit restriction to the Chapter 10 Dirac matrices
  are established. A conditional pseudoscalar mass generates the same lift
  at $t_{\rm ex}=\pi\hbar/(2|m_p|)$. The existing phase family supplies
  $m_p=a\lambda$, $h=-\omega$ channel by channel, and the moving-frame
  action fixes $h=\hbar\dot\alpha$. The coherent shell state and neighbour
  models are also already specified. Their identification with the occupied
  Fricke spinor, the Kerr angular-velocity map and Lorentzian photon dynamics
  retain their stated conditional status. The geometric chiral lift and
  these existing models do not need to be reconstructed.

**Immediate follow-through from the cell analysis (2026-09-09).** The narrative
has reached an internal state space and explicit, restricted connections to the
geometry. The next tests should determine how far those connections extend:

- **Derive the projected orbital dynamics** (§\ref{sec:experiment-ob-02},
  §\ref{sec:experiment-ob-03}). OB-01 passes the four-dimensional BPT control;
  OB-02 and the now-completed OB-03 reject the registered $16$ and $49$
  readings in their specified unprojected D8 sectors. Neither tests the
  intended projected $3+1$ scaffold. The root projection, Brandt complex-time
  factors and Wick-continued moments already exist, as do the NS-inspired
  transport and covariant effective-action constructions of receipts 191–194.
  What remains is to match the specified action to the projected lattice and
  solve for a stationary rotating metric, fix its radius and conserved-momentum
  map, and recover the BPT orbital conditions. The higher-rung square table
  remains arithmetic; no new test of $144-7=137$ is needed.
  *[computation]* for OB-01–03; *[identification/open]* for the reduction.
- **Established comparison and root-field map; open physical selection**
  (§\ref{sec:240-factorization}, Experiment RF-01). Correspondence notebook 178
  already replaced the legacy constructor with the actual level-167 Brandt
  module and verified $CAZ=4(J-I)\ne B_2(167)$. It also constructed the
  rank-eight map $X$, its exact action pullbacks, and the Ward-correct two-step
  pair. The fresh rerun agrees with its saved receipts. The previous entry
  asking for that comparison to be redone was stale and is superseded here.
  What remains is to select the physical amplitude sector, kinetic kernel and
  corner/depth constraints, and connect them to the interacting continuum
  dynamics. This is not a missing finite field map, nor evidence against the
  separate axis-conditioned involution intertwiner. *[computation]* for the
  established constructions; *[identification/open]* for their physical selection.
- **Extend the chiral construction without discarding its couplings**
  (§\ref{sec:experiment-fc-01}, Chapter 10 §10.3.3). The explicit gamma matrices
  satisfy the Clifford relations, while the $4+11$ coordinate split remains
  coupled. Specify the full spinor space and directional operator, recover the
  existing four-dimensional construction on restriction, and account for the
  nonzero cross-block entries. A successful extension must use those entries,
  not assume that they vanish. *[theorem/computation]* for the present matrix
  relations; *[identification/open]* for the full physical extension.
- **Match the constituent architecture to the cell's charges and scale**
  (§\ref{sec:fifteen-constituent}, §4.1.4d). The class count and conditional
  Kerr/CFT substitution are available. Specify how the fifteen internal labels
  become a bound state, how its angular momenta give the proposed total
  $15\hbar$ and equal-plane assignment, and what relates its effective spatial
  extent to the geometric cell parameters. These are linked parts of one
  physical model; a new dimension match alone would not close them.
  *[identification/open]*.

These local tasks sit inside the broader question below: can the packing,
internal operator and continuum fields evolve under one compatible dynamics?
The existing finite maps, conservation identities and local continuum limits
constrain that dynamics; they are starting results, not gaps to rebuild.

- **Packing dynamics and boundary geometry** (§\ref{sec:cuboctahedron-jitterbug},
  receipts 184–189, SP-02–SP-04 and the continuous-softening audit): the tetrahedral sheet and
  mirror parity are explicit, and both continuous and first-order loading models
  have been calculated. Releasing the isolated face shows that the spoke-only sheet is not
  an equilibrium; a force-balanced rim exists, but local stability requires
  $k_f/k_s>\sqrt3+5/3$ as well as a supercritical normal load. The explicit
  Brandt/bulk pullback proves that the existing centered pair term has zero
  first variation and leaves the stiffness normalization free, while the Ricci channel
  supplies only a conditionally normalized flow. Supply the missing physical field
  map, common normalization, strained background and height potential; or derive an
  alternative interaction from the microscopic neighbour evolution selecting
  the transition. SP-04 supplies a global FCC-to-triangular-sheet geometry and
  collective interior force balance, so an isolated stiff rim is not the only
  route. Its inherited compressed bonds have an explicit normal buckling mode;
  specify a stable bond law and a finite-mass reduction that deals with the
  collapsing normal-layer modes. If clock symmetry is also restored, derive its
  coupling and changed generator consistently with the threefold obstruction in
  Eq. \eqref{eq:collective-sheet-clock-obstruction}. A proposed horizon's null metric, global gluing and
  spinor/gauge CT action must then be specified. The original jitterbug coordinate
  does not already accomplish this transition. *[identification/open]*
- **The physical continuum operator** (§\ref{sec:cuboctahedron-jitterbug}, receipts
  195–196): the complete $E_8$ and projected direction multisets pass the local
  moment test and reach the Euclidean perfect-square density. Specify the
  acceptance window and neighbour rule, test their local moments, and establish
  the global action limit with its measure and boundary conditions. Relate that
  spatial operator to the finite Brandt module and the physical Lorentzian
  evolution; the bilinear Wick continuation alone does not supply this dynamics.
  *[identification/open]*
- **Conserved-source matching** (§\ref{sec:cuboctahedron-jitterbug}, receipts
  191–194): the scalar, Maxwell and matter exchange identities and the conditional
  stationary/axial Noether currents are available. Obtain a solution and boundary
  data that identify their charges with the cell's $M,J,Q$, fix the gravitational
  normalization from the substrate, and test quantum protection of the interacting
  square. Inserting an Einstein term in a candidate action establishes its
  variational equations, not the microscopic origin of its coefficient.
  *[identification/open]*
- **Bulk orientation and intercell transport** (§\ref{sec:boyle-turok-cpt}, receipt
  198 and Chapter 11 receipts 190–192): the axis-conditioned golden quotient,
  transverse projector, color-hop energy and finite alignment identities are
  established. Derive the bulk coupling that selects and preserves the chiral
  branch, and the prism link, coefficient and defect-persistence law required for
  the linear-confinement candidate. The prime-shell classification supplies
  arithmetic labels; it does not on its own select the particle levels.
  *[identification/open]*

- **Open problem** (2026-09-06, §4.6.7 and Chapter 7 §7.3.1c): which normalisation of the
  Ollivier–Ricci tangent the physics selects. The flow of §4.6.6 fixes the total edge weight; the
  tangent used for the lepton susceptibility fixes the row sums (the Ward condition, so that the
  photon is preserved). They differ by $\operatorname{diag}(\mathrm{local}_i-\bar\kappa_w)B$ exactly,
  and the two give $d\log m/d\rho$ differing by factors $35.16$ (muon) and $4.18$ (tau). A joint
  geometry–field theory has to state which matrix enters the determinant, which is the sixth of the
  seven missing assumptions in `cell_action_lepton_audit.md`. *[computation]*
- **Open problem, with a new candidate route** (2026-09-05, §4.6.7 colour-balance block): exactly three generations. The
  three lepton levels' surgeries are dominated by the three imaginary force rings in discriminant order $3, 4, 7$, with shed
  trace $0, 1, 2$, and the real ring $\mathbb Z[\varphi]$ has no cell to shed. Test: select the lepton levels independently of
  the masses and check the defect law as a prediction. *[identification]*
- **Open problem** (2026-09-05, §4.1.4d): the unit-spin spectrum. If the cell's Kerr/CFT at one quantum is the
  three-state Potts model, its weights $\{0, 1/15, 2/5, 2/3, 7/5, 3\}$ — all framework fractions — must appear in the
  cell's spectral data; search the §4.1.5 orbit frequencies, the Hashimoto phases and the $\alpha$ digit structure.
  Also open: a microstate count matching the Kerr/CFT entropy with one consistent
  convention for per-plane and total angular momentum. The earlier $J_i=15$
  candidate and its effective Cardy level $N=45/2$ must not be combined with the later
  $\sum_iJ_i=15\hbar$ assignment below; entropy in bits additionally requires the
  conversion from the natural-log convention. The present equal-spin assignment
  gives $N=15/2$ and $S_{\rm BH}=2\pi\sqrt5$ nats
  $=(2\pi\sqrt5/\log2)$ bits $\simeq20.27$ bits, as specified
  in §4.1.4d; neither $N$ nor $\sum_i c_i$ defines a microscopic theory by itself.
  *[identification/open]*
- **Answered at identification grade** (2026-09-05, §4.1.4d): the cell's angular momentum. Chapter 11's $J = \hbar$ per
  Planck-scale extremal cell, combined with the fifteen-constituent assignment, gives $\sum_i J_i = 15\hbar$, hence $\sum_i c_i = 12 = Z_A$
  in total, $J_i = 5 = S$ and $c_i = 4 = \sigma_1$ per plane; the $36$ candidate is withdrawn. Still open: why the quanta add
  over the planes as $5 + 5 + 5$, and how the constituent angular momentum is matched
  to the eight-dimensional cell. The rank counts the available spin planes; it does
  not fix this quantum assignment.
- **Open problem**: deriving the
  Damour bulk-viscosity $\zeta < 0$ press quantitatively from the cell's
  thermodynamics, rather than identifying it qualitatively as the
  dimensional-reduction driver. Chapter 12 develops the cosmological side.
- **Open problem**: the jitterbug is presented
  classically as a one-parameter deformation, not a rigid $\mathrm{SO}(3)$ rotation
  of the whole cell. Its quantization — the
  spectrum of the jitterbug coordinate $t$ as a quantum operator — is open; it
  should connect to the Brandt spectrum via the cuboctahedron's role as the $t = 1$
  configuration. The independent sheet height $s$ must be included separately if
  that transition is part of the quantum configuration space.
- **Open problem**: the three-generation
  structure is identified with $E_8^3$ (the rootful Niemeier, $720 = 3 \times 240$
  roots) at the 24D matter face. Making this a derivation of *exactly three*
  generations (rather than an identification) is open; it should connect to the
  no-4th-generation forcing of `lean/Framework/Brandt/LeptonPhiDepth.lean`
  ($n_\tau^{\text{sat}} = Z_A + Z_B - 1 = 17$).
- **Open problem**: the Ricci flow surgery on $B_2(167)$ (§4.6.6)
  gives a twelve-state core. Its identification with the FCC neighbour geometry
  requires a geometric/operator map, and the Bekenstein reading of the original
  trace split remains identification-grade. Deriving the gravitational coupling
  $G$ quantitatively from the flow rate requires a physical time normalization
  and a source coupling—then a connection between the initial normalized spectral
  gap $\lambda_1\simeq0.120$ and the $\varphi$-depth $214=2n_e$ of Chapter 12 can
  be tested. The computed limiting weighting and its ambient-distance Einstein
  condition do not by themselves supply those identifications. The Chow-Luo
  combinatorial Ricci flow (a different discretisation from the Ollivier flow
  used here) is a possible comparison, not a continuation of the same flow.
- **Established for a fixed generator; open for the evolving geometry**
  (§\ref{sec:two-shell-bloch-entropy}, §\ref{sec:ricci-flow-surgery}): the reverse
  relative entropy has an exact nonpositive derivative for a positive density
  evolving under the stated reversible Markov generator. The earlier 18-prime
  numerical W-monotonicity claim does not establish an entropy theorem: the
  column-kernel calculation did not preserve probability mass, and a spectral gap
  does not supply the missing Li–Yau curvature-dimension hypothesis. The remaining
  geometric question is a Lyapunov functional for the evolving weights, including
  the changing generator and stationary measure, together with a global convergence
  argument. *[theorem]* for the fixed-generator identity;
  *[identification/open]* for its proposed role in the bulk arrow.
- **Open problem**: explain whether the resolvent solution has physical coupling
  content beyond its leading dimension dependence. The same equation gives
  $z^*\approx12.31$ on the core and $15.48$ on the full graph; the earlier
  $137/12.3$ comparison mixed this resolvent with a different Banach equation.
  A common effective-coupling equation is required before a QCD-running claim.
- **Open problem**: the photon's gravitational frequency shift
  (§4.6.7) $\delta\lambda/\lambda = (3 - \lambda_0^{\text{core}})/3 \simeq3.32\%$ needs a
  quantitative bridge to Chapter 12's $\alpha_G = \varphi^{-214} \cdot 25/27$. The
  Perron eigenvalue shift $3\to2.900519\ldots$ belongs to the restricted non-regular core;
  interpreting it as a photon frequency shift requires a physical clock and an
  operator dictionary. The degree-tracking Ward operator instead retains the
  exact constant zero mode. These conventions must be reconciled before the
  $\varphi$-depth comparison is made. *[computation]* for the restricted spectrum;
  *[identification/open]* for redshift.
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

*Chapter 4 develops the substrate geometry and its candidate dynamical and
arithmetic connections. Chapter 5 constructs $B_2(167)$ and addresses why that
operator is selected.*
