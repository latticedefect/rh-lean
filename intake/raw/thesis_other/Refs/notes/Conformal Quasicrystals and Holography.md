Conformal Quasicrystals and Holography
Latham Boyle1
, Madeline Dickens2 and Felix Flicker2,3
1Perimeter Institute for Theoretical Physics, Waterloo, Ontario N2L 2Y5, Canada, N2L 2Y5
2Department of Physics, University of California, Berkeley, California 94720, USA
3Rudolf Peierls Centre for Theoretical Physics, University of Oxford, Department of Physics,
Clarendon Laboratory, Parks Road, Oxford, OX1 3PU, United Kingdom
Recent studies of holographic tensor network models defined on regular tessellations of hyperbolic
space have not yet addressed the underlying discrete geometry of the boundary. We show that the
boundary degrees of freedom naturally live on a novel structure, a conformal quasicrystal, that provides a discrete model of conformal geometry. We introduce and construct a class of one-dimensional
conformal quasicrystals, and discuss a higher-dimensional example (related to the Penrose tiling).
Our construction permits discretizations of conformal field theories that preserve an infinite discrete
subgroup of the global conformal group at the cost of lattice periodicity.
I. INTRODUCTION
A central topic in theoretical physics over the past two
decades has been holography: the idea that a quantum
theory in a bulk space may be precisely dual to another
living on the boundary of that space. The most concrete
and widely-studied realization of this idea has been the
AdS/CFT correspondence [1–3], in which a gravitational
theory living in a (d + 1)-dimensional negatively-curved
bulk spacetime is dual to a non-gravitational theory living on its d-dimensional boundary. Over the past decade,
investigations of this duality have yielded mounting evidence that spacetime and its geometry can in some sense
be regarded as emergent phenomena, reflecting the entanglement pattern of some other underlying quantum
degrees of freedom [4].
Recently, physicists have been interested in the possibility that discrete models of holography would permit
them to understand this idea in greater detail, by bringing in the tools of condensed matter physics and quantum information theory — much as lattice gauge theory
led to conceptual and practical progress in understanding gauge theories in the continuum [5]. Recent years
have seen a surge of interest in discrete models of holography based on tensor networks (TNs). Such holographic
TNs relate the quantum degrees of freedom (DOF) living on a discretized (d + 1)-dimensional hyperbolic space
to corresponding DOF on the discretized d-dimensional
boundary of that space. They bridge condensed matter
physics, quantum gravity, and quantum information.
In condensed matter physics, holographic TNs provide a computationally efficient description of the highlyentangled ground-states of quantum many-body systems
(particularly scale invariant systems or systems near their
critical points). The entanglement pattern is described
by tensors living on an emergent discrete hyperbolic geometry in one dimension higher [6–11]. On the quantum
gravity side, the TNs are a kind of UV regulator of the
physics in the bulk, and a proposed way to represent the
fact that spacetime and its geometry may be regarded as
emergent phenomena, reflecting the entanglement pattern of some other underlying quantum degrees of freedom [12–24]. Meanwhile, quantum information theory
provides a unifying language for these studies in terms
of entanglement, quantum circuits, and quantum error
correction [25].
These investigations have gradually clarified our understanding of the discrete geometry in the bulk. There
has been a common expectation, based on an analogy
with AdS/CFT [1–3], that TNs living on discretizations
of a hyperbolic space define a lattice state of a critical
system on the boundary and vice-versa. Initially, this
led Swingle to interpret Vidal’s Multiscale Entanglement
Renormalization Ansatz (MERA) as a discretized version of a time-slice of the AdS geometry [7, 12]. However, MERA has a preferred causal direction, while any
discretization of a spacelike manifold should not. To fix
this issue, it was proposed that MERA was related, first
to a different object known as the kinematic space of AdS
[18, 26] and, more recently, to a light-like geometry [27].
Meanwhile, new TN models (e.g. the holographic
quantum error-correcting codes of [16], the hyperinvariant networks of [21], or the matchgate networks of
[24]) were introduced to more adequately capture AdS.
The key feature of these new TNs is that they live on
regular tilings of hyperbolic space [28]. The symmetries
of such a tessellation form an infinite discrete subgroup
of the continuous symmetry group of the AdS time-slice,
much as the symmetries of an ordinary 3D lattice or crystal form an infinite discrete subgroup of the continuous
symmetry group of 3D Euclidean space. Physically, such
TNs represent a discretization of the continuous bulk
space, much as a crystal represents a discretization of
a continuum material. In this paper, we restrict our attention to TNs of this type.
Despite progress in describing the discrete bulk geometry, the question of which discrete geometric spaces are
suitable for the boundary has received little attention. In
a discrete model of the AdS/CFT correspondence, we
expect to be able to construct the discrete boundary geometry entirely from the data of the bulk tessellation, in
analogy with the continuum case, where it is well-known
that the data of any asymptotically AdS spacetime define
a conformal manifold on its boundary [2]. While this expectation seems natural, we are unaware of a correspondarXiv:1805.02665v2 [hep-th] 12 Dec 2019
2
ing discrete construction in the literature. In condensed
matter physics, the discrete boundary geometry is typically assumed to be a periodic lattice; but, as we observe
here, there is no natural way in which an ordinary regular tessellation of hyperbolic space defines a periodic
lattice on its boundary, and no natural way for the discrete symmetries of the bulk to act on such a boundary
lattice [48] [49]. Thus we expect that, in implementing a
discrete version of AdS/CFT, it will be natural to replace
the periodic boundary lattice with a different discrete object. Such a replacement is reasonable, from a Wilsonian
viewpoint, as the choice of underlying lattice becomes
irrelevant at a critical point [30].
In this paper, we argue that the DOF on the boundary of a regular tessellation of hyperbolic space naturally
live on a remarkable structure – a conformal quasicrystal
(CQC) – built entirely from the data of the bulk tessellation. This is a new clue about the type of boundary
theory that should appear in a discrete version of holography. Far from being a simple periodic lattice, each
CQC locally resembles a self-similar quasicrystal [31–35]
(like the Penrose tiling [36], shown in Fig. 1) and possesses discrete symmetries worthy of a discretization of
a conformal manifold. In this paper, we focus on the
d = 1 case, but with a view towards higher dimensions
(which we discuss briefly near the end). We propose to
use our framework to construct discretizations of CFTs
that preserve an infinite discrete subgroup of the global
conformal group at the cost of exact discrete translation
invariance (which is replaced by quasi-translational invariance). We end with suggestions for future research,
and a discussion of how our results will hopefully provide
an important clue in the ongoing effort to formulate a discrete version of holography, and also lead to an improved
analytical and numerical understanding of the structure
of condensed matter systems at their critical points, and
other conformally invariant systems.
II. QUASICRYSTALS IN d = 1.
We begin by briefly introducing self-similar quasicrystals (SSQCs) in d = 1 (see Refs. [31–35] for further
details). For general d, an SSQC may be thought
of as a special quasiperiodically-ordered set of discrete
points in Euclidean space (like the vertices in an infinite 2D Penrose tiling, shown in Fig. 1). The same
SSQC can be constructed in two very different ways:
either (i) by a cut-and-project method based on taking an irrationally-sloped slice through a periodic lattice
in a higher-dimensional Euclidean space, and projecting
nearby points onto the slice; or (ii) by recursive iteration
of an appropriate substitution (or ‘inflation’) rule. Restricting to d = 1 in the following sections, we exploit
the second (inflation) perspective to develop a novel construction whereby 1D SSQCs emerge on the boundary of
a lattice in 2D hyperbolic space.
Let Π be a (possibly infinite) string of two letters, α
FIG. 1: The Penrose tiling [33]. The two different tiles (red
and blue) cover the entire Euclidean plane in an aperiodic
manner without gaps. Centers of approximate five-fold symmetry can be seen. The tiling can be created through a cutand-project method from a five-dimensional hypercubic lattice or a four-dimensional A4 lattice, or by applying ‘inflation
rules’ to a finite-size starting configuration [31–33].
and β; and let sα(α, β) and sβ(α, β) be two finite strings
of αs and βs. We can act on Π with the inflation rule
τ : (α, β) 7→ (sα(α, β), sβ(α, β)) (1)
which replaces each α or β in Π by the string sα(α, β)
or sβ(α, β), respectively, to obtain a new string Π0
. The
inverse map is the corresponding deflation rule:
τ
−1
: (sα(α, β), sβ(α, β)) 7→ (α, β). (2)
Note that, while the inflation rule has a well-defined action on any string Π of αs and βs, the corresponding
deflation map only has a well-defined action on a string
Π that may be uniquely partitioned into substrings of the
form sα(α, β) and sβ(α, β).
Any inflation rule τ induces a matrix Mτ that encodes the growth of Nα and Nβ (the number of αs
and βs, respectively, in the string). For example, under τ : (α, β) 7→ (αβα, αβαβα), which corresponds to
inflation rule 3b in Table 1 of [34], we have

N0
α
N0
β

= Mτ

Nα
Nβ

, Mτ =

2 3
1 2
. (3)
If λ is the largest eigenvalue of Mτ (λ = 3 + √
2), we can
represent Π geometrically as a sequence of 1D line segments or ‘tiles’ of length Lα and Lβ, where (Lα, Lβ) is
the corresponding left eigenvector of Mτ . If Nα
k
and N
β
k
denote the number of αs and βs after k successive applications of τ to some finite initial string, then in the limit
k → ∞, (Nα
k
, Nβ
k
) is the corresponding right eigenvector
of Mτ and grows like (Nα
k+1, Nβ
k+1) = λ(Nα
k
, Nβ
k
).
Two strings Π and Π0 are locally isomorphic (or locally
indistinguishable) if every finite substring contained in
3
FIG. 2: Illustration of unit cell and letter assignment on the
boundary of a simply-connected tile set S, in the {7, 3} tiling.
(a) Unit cell assignment. (b) Letter assignment. (c) Cyclically ordered strings of unit cells and letters. (d) Correspondence between unit cells and letters in the {7, 3} case.
one is also contained in the other so it would be impossible to distinguish them by inspecting any finite segment.
We say that Π is a τ -quasicrystal if it is equipped with
an inflation rule τ acting on the two interval types α
and β [50] such that: (i) the matrix Mτ has determinant
±1, with its largest eigenvalue λ given by an irrational
Pisot-Vijayaraghavan (PV) number; and (ii) the k-fold
deflation map τ
−k
is well-defined on Π for all positive
integers k. Condition (i) ensures that Π is quasiperiodic,
crystalline (in the sense that the Fourier representation
of its density profile exhibits delta function diffraction
peaks like a crystal), and has τ
−1 as the unique deflation
rule that inverts τ [31, 37]. Condition (ii) implies that
a particular τ -quasicrystal is locally isomorphic to every
other τ -quasicrystal and, in particular, is locally isomorphic to its own descendants under inflation. In this sense,
every τ -quasicrystal is self-similar under inflation by τ .
If a τ -quasicrystal Π is mapped to itself by (k successive
applications of) τ , we say it is (k-fold) self-same, an even
stronger scale-invariance property than self-similarity.
III. UNIT CELL ASSIGNMENT ON THE
HYPERBOLIC DISK
A regular {p, q} tessellation is constructed from regular
p-sided polygons (with p geodesic edges), where q such
polygons meet at each vertex. Such a tessellation exists
for any p, q > 2: when (1/p)+(1/q) is greater than, equal
to, or less than 1/2, respectively, it is a tessellation of the
sphere, Euclidean plane, or hyperbolic plane [28, 38].
Consider a regular {p, q} tessellation of the hyperbolic
plane, 1
p +
1
q <
1
2
. We will focus in this paper on the case
where p and q are both finite. Let S (the ‘seed’) be a
finite, simply-connected patch of tiles; and let it also be
convex, which here means that, if θc is the interior angle
of S at a vertex c, then: θc < 2π(1−1/q) for each boundary vertex (when q > 3); or θa + θb < 4π(1 − 1/q) for all
nearest-neighbor pairs ha, bi of boundary vertices (when
q = 3). On the boundary of S, we can assign different
unit cell types between which the DOF live. The assignment procedure, illustrated in Fig. 2a, is the following.
Consider the union U(S) of all tiles that share a vertex
with the boundary of S (excluding the tiles in S itself).
In the interior of U(S), we can draw a curve that crosses
every tile of U(S) exactly once. This curve partitions
every tile into two pieces, one contained in the interior of
the curve and one in the exterior. If the interior part of
the tile has n vertices, then we call it a type-n unit cell.
Once every cell on the boundary of S has been labeled in
this manner, we can write down a corresponding string
Q(S) of cell types as in Fig. 2c. These strings are inside
square brackets to emphasize that they are cyclically ordered. When S is convex, only two cell types appear on
its boundary (type-1 and type-2 when q > 3, and type-2
and type-3 when q = 3); but since the seed S in Fig. 2a
is not convex, a type-4 cell also appears.
In a concrete holographic TN model, a tensor is placed
on each vertex of S and contractions are performed
between nearest-neighbor tensors along the tessellation
edges. Extra tensors can be added to the edges, as in
the hyperinvariant networks of Evenbly [21], or bulk ancilla DOF to the vertex tensors, as in the holographic
quantum error correcting codes of Ref. [16]. The boundary DOF are defined on legs placed on the edges of the
tessellation emanating from S which are cut by the partitioning curve in Fig. 2a. Thus, the distance in the network between two adjacent DOF on the boundary of S
depends on the type of unit cell between them. In this
sense, the cell types defined here behave analogously to
the interval types Lα and Lβ between DOF placed on
the vertices of a d = 1 quasicrystal.
There is an alternative way to label the boundary of S
using only two symbols, that treats the q = 3 and q > 3
cases more uniformly, and continues to apply even when
S is nonconvex. Decompose every tile into the fundamental domains of the tiling symmetry group, which are right
triangles of angles π/2, π/q, and π/p. This decomposition is shown in Fig. 2b. Now consider the set of such
right triangles in the interior of S that share a vertex
with the boundary of S. Within this set we identify and
label two types of isosceles triangles – A and B. Each A
shares one vertex and no edges with the boundary of S,
and each B shares two vertices and one edge (see Fig. 2b).
This procedure, letter assignment, produces a cyclicallyordered string Λ(S), distinct from Q(S), containing only
As and Bs (see Fig. 2c).
There is a way to extract Q(S) from Λ(S) and viceversa by mapping each type-n unit cell to a string of As
4
and Bs. This correspondence is
1 ↔ A
−1
2 ↔ A
q−3
2 BA
q−3
2
3 ↔ A
q−3
2 BAq−2BA
q−3
2
.
.
.
n ↔ A
q−3
2 (BAq−2
)
n−2BA
q−3
2 ,
where n ≤ p. Here, if f(A, B) is any finite substring
then (f(A, B))x denotes its x-fold repetition whenever
x ∈ Z≥0, with (f(A, B))0
the empty substring. Fractional and negative exponents behave in the usual way,
e.g. AxA−y = Ax−y
for all x, y ∈ Q.
IV. INFLATION RULES ON THE HYPERBOLIC
DISK
We can append the ring of tiles U(S) to the set S
to obtain a new larger set S
0 = S + U(S), as in Fig. 3.
Accordingly, we add a layer of tensors to our TN to obtain
a holographic TN model on S
0 whose DOF are defined
between the unit cells on the boundary of S
0
. The vertices
that were formerly on the boundary (i.e. the ones that
were not completely surrounded by the tiles of S) are now
in the interior (i.e. are completely surrounded by the tiles
of S
0
). We dub this procedure vertex completion.
Vertex completion induces a mapping τΛ(p, q) :
Λ(S) → Λ(S
0
). Remarkably, τΛ(p, q) is an inflation rule
on A and B and is the same for every S. If we define the
stringlets
sL := A
1/2B
(p−2)/2
, sR := B
(p−2)/2A
1/2
, (4)
then τΛ(p, q) can be written
A 7→ (sLsR)
−1 = A
−1/2B
2−pA
−1/2
, (5a)
B 7→
(
sL(sRsL)
q−3
2 B−1
(sRsL)
q−3
2 sR (q odd),
(sRsL)
q−2
2 B−1
(sRsL)
q−2
2 (q even).
(5b)
This version of the substitution rule is the canonical one,
in the sense that it respects the symmetry of the parent
tile (A or B) under reflection about its midline, but another equivalent version (which is asymmetric) is simpler
and more convenient:
A 7→ A
−1B
2−p
, B 7→ B
p−3A(B
p−2A)
q−3
. (6)
Note that two substitution rules {α, β} 7→ {sα, sβ} and
{α, β} 7→ {s¯α, s¯β} are equivalent if ¯sα = usαu
−1 and
s¯β = usβu
−1
for some finite string u = u(α, β). In particular, the two substitution rules (5) and (6) both correspond to the substitution matrix
MτΛ(p,q) =

−1 q − 2
2 − p (p − 2)(q − 2) − 1

. (7)
FIG. 3: Demonstration of how vertex completion induces
inflation rules on boundary letters and unit cells, for the
{7, 3} tiling. The induced letter inflation rule (A, B) 7→
(A
−1B
−5
, B4A) is the same for every tile set S, convex
or not. When S is convex, only type-2 and type-3 unit
cells appear and there is an induced unit cell inflation rule
(2, 3) 7→ (223, 23). Note that vertex completion preserves convexity and that every tile set S becomes convex after finitely
many vertex completions.
The corresponding induced map τQ(p, q) : Q(S) →
Q(S
0
) is also an inflation rule on two unit cell types whenever S is convex. The rule τQ(p, q) can be extracted by
combining τΛ(p, q) with the cell-to-letter mapping. When
q > 3:
1 7→ 1
q−4
2 (2 1q−3
)
p−3
2 1
q−4
2 , (8a)
2 7→ 1
q−4
2 (2 1q−3
)
p−4
2 1
q−4
2 , (8b)
and when q = 3:
2 7→ 3
1
2 2
p−5
3
1
2 , (9a)
3 7→ 3
1
2 2
p−6
3
1
2 . (9b)
5
The matrices MτQ(p,q) and MτΛ(p,q) are related by change
of basis. They have unit determinant, and eigenvalues
λ±(p, q) = γp,q ± (γ
2
p,q − 1)1/2
(10)
with
γp,q :=
(p − 2)(q − 2)
2
− 1. (11)
These results are consistent with the previous findings
of Ref. [39]. Note that the largest eigenvalue λ+(p, q)
is irrational and PV whenever 1
p +
1
q <
1
2
. When S is
nonconvex, τQ(p, q) acts on the many cell types of Q(S)
in a complicated way. However, every tile set S maps to
a convex set under finitely many vertex completions, and
vertex completion preserves convexity once established.
V. CONFORMAL QUASICRYSTALS ON THE
BOUNDARY OF THE DISK
Consider any finite simply-connected tile set S of
the {p, q} tessellation. By repeatedly carrying out layers of vertex completions we generate a sequence of
tile sets {Sn}n∈Z≥0
, with initial element S0 = S, and
{Q(Sn)}n∈Z≥0
. Concurrently we can consider a family of
holographic TN models defined on each Sn whose DOF
live on the boundary of Sn. In the limit n → ∞ the tile
set covers the entire hyperbolic disk and we can ask about
the unit cell assignment Q∞(S) := limn→∞ Q(Sn) living
at the disk boundary. We can interpret Q∞(S) as a type
of emergent quasicrystal harboring the DOF. To see this,
recall that for all n above some n
∗ > 0, Q(Sn) contains
only two cell types and thus τQ(p, q) acts on these two
cell types as an inflation rule. Taking Q(Sn∗ ) as an initial
string and iterating τQ(p, q) infinitely many times generates the infinite cyclically-ordered string Q∞(S) which is
self-same under τQ(p, q). Thus Q∞(S) is locally isomorphic to a τQ(p, q)-quasicrystal, which is the promised quasicrystalline interpretation. We call any Q∞(S) obtained
in this manner a {p, q} conformal quasicrystal (CQC).
VI. DISCRETE CONFORMAL GEOMETRY
Our construction naturally endows CQCs with a discrete analog of conformal geometry. In the continuum, conformal geometry refers to those properties of a
(pseudo-)Riemannian manifold that are invariant under
position-dependent rescalings (or Weyl transformations)
of the metric tensor gµν(x) 7→ Ω
2
(x)gµν(x). Thus, length
scales are not well-defined in conformal geometry. Conformal properties are preserved under conformal maps,
diffeomorphisms fixing the metric up to a Weyl transformation. These are all the diffeomorphisms in d = 1
and just the angle-preserving diffeomorphisms in d ≥ 2.
In physics, conformal geometries underlie conformal field
theories (CFTs), which are quantum field theories that
are symmetric under such conformal maps [40, 41]. Here,
we show that one can relate any two CQCs with the
same {p, q} via a discrete analog of a Weyl transformation. Hence CQCs inherit discrete conformal geometry,
defined to be the properties fixed under discrete Weyl
transformations.
Let M(S) 6= S denote a finite simply-connected tile set
obtained from S in any manner. Q∞(S) and Q∞(M(S))
are locally isomorphic, but they differ in their global
structures. To relate Q∞(S) and Q∞(M(S)), a map Ω
such that Ω(Q∞(S)) = Q∞(M(S)) is needed. We say
that any such Ω is a discrete Weyl transformation. Ω
acts upon the global structure of the CQC by a positiondependent set of inflations and deflations. The TN model
is correspondingly transformed by adjoining or removing
tensors from the edges in a position dependent way.
The intuition behind our definition comes from
an analogy with Weyl transformations in continuum
AdS/CFT. There, a Weyl transformation corresponds to
a change of choice of how to approach the boundary [3].
More precisely, the line element for (d + 1)-dimensional
hyperbolic space can be written in global co-ordinates as
ds
2 =
dρ
2 + sin2
(ρ)dΩ2
d
cos2(ρ)
, (12)
where ρ ∈ [0, π/2) is the radial co-ordinate and dΩ2
d
is
the line element on the unit d-sphere Sd. Now consider a
family of d-dimensional hypersurfaces of spherical topology, parameterized by ρ(x, ) = π
2 −f(x) where x are the
co-ordinates on Sd and f(x) is an arbitrary positive function on Sd. To approach the boundary, we take  → 0
+
in an x-independent way. As  → 0
+, a constant- hypersurface has induced line element:
ds
2

(x) ∼
2

2
dΩ2
d
(x)
f
2(x)
, (13)
so we see that changing the hypersurface profile f(x) 7→
Ω
−1
(x)f(x) induces the Weyl transformation
ds
2

(x) 7→ Ω
2
(x)ds
2

(x). (14)
In our construction, the choice of initial tile set S is analogous to the choice of hypersurface profile f(x), while
iterating vertex completions infinitely many times corresponds to taking  → 0
+. Thus, it is natural to interpret S 7→ M(S) as inducing a Weyl-like transformation
Q∞(S) 7→ Ω(Q∞(S)) = Q∞(M(S)).
VII. SYMMETRIES OF CONFORMAL
QUASICRYSTALS IN d = 1
Now let us emphasize two different types of symmetry possessed by any CQC Q∞(S) of type {p, q}. First,
it has a kind of exact scale symmetry: invariance under τQ(p, q). Second, it is invariant, up to a discrete
Weyl transformation, under an infinite discrete group
6
called the triangle group ∆(2, p, q). This is the symmetry group of the {p, q} tiling; it is generated by reflections across the fundamental right-triangle domains
of the tiling [42]. Each such reflection induces a conformal map of the boundary into itself. Under an element
of ∆(2, p, q), S maps to a different simply-connected S
0
which produces Q∞(S
0
). Since S
0 = M(S) for some M,
it follows that Q∞(S) and Q∞(S
0
) are related by a discrete Weyl transformation, as required. Thus we regard
∆(2, p, q) as a discretization (i) of the isometry group of
the hyperbolic disk which acts on the bulk tessellation;
and (ii) of the conformal group of the circular boundary
which acts on the CQCs.
VIII. DISCUSSION
Before discussing our results, let us briefly summarize:
The past decade has seen exciting developments in our
understanding of quantum gravity: in particular, arguments based on holography and gauge/gravity duality
have led to a tantalizing but still-fragmentary picture in
which spacetime emerges from the pattern of entanglement in an underlying quantum system. In particular,
there has been much recent interest in attempts to make
this picture more concrete, in the context of AdS/CFT,
by developing a discrete formulation of holography, based
on replacing the continuous hyperbolic “bulk” space by a
discrete regular tesselation of hyperbolic space (or some
other tesselation which respects a large discrete subgroup
of the original space’s symmetries). These developments
are part of a family of ideas which are sometimes summarized by the slogan “it from qubit.”
Previous works have focused on discretizing the bulk
geometry, but have not thought through the corresponding implications for the boundary geometry. In this paper, we have shown that when one discretizes the bulk
geometry in a natural way (e.g. on an regular tesselation), one also induces a remarkable discretization of the
lower-dimensional “boundary” geometry into a fascinating new kind of discrete geometric structure which we call
a “conformal quasicrystal.” The main goal of this paper
was to point out the existence of these new structures, to
define and explain their basic properties, and to emphasize that they appear to be the natural discrete spaces
living on the boundary side of the holographic duality.
We think this is an important clue for the ongoing efforts to formulate a discrete version of holography (perhaps in terms of tensor networks) [51]: in a correct discrete formulation of AdS/CFT, we expect the boundary
theory to live on a conformal quasicrystal (rather than
on an ordinary lattice, as imagined in previous works).
Similarly, since the boundary theory in AdS/CFT is scale
invariant, it suggests that the natural way to discretize
and numerically simulate scale invariant systems (such
as conformal field theories, or condensed matter systems
near their critical points) is to discretize them on a conformal quasicrystal, rather than on a periodic lattice.
Thus, we hope that this work opens the door to more
efficient simulation of the dynamics and quantum states
of such systems (although much work remains in order
to translate this hope into practice).
Let us now mention various directions for future work:
We expect our definitions and results to extend readily to higher dimensions. Consider, for example, the selfdual {3, 5, 3} regular honeycomb in three-dimensional hyperbolic space. This is constructed by gluing together
icosahedra such that the vertex figure at every corner is
a dodecahedron [28, 38]. Now imagine that we take the
initial seed S to be one such icosahedron, and then carry
out vertex completion, assigning boundary unit cells at
every step. At each step we obtain a 2D layer of spherical topology with 12 points of exact five-fold orientational
symmetry (or, more precisely, D5 symmetry), lying radially above the 12 vertices of the initial icosahedron.
Hence, after iterating infinitely many times, we obtain a
layer of spherical topology at the boundary, tesselated by
an infinite number of tiles. This layer still has 12 points
of D5 symmetry, and in the vicinity of any such point it
appears to be an infinite tiling of the 2D Euclidean plane.
Since points of D5 symmetry are forbidden in an ordinary
(periodic) 2D crystal, we expect the boundary to once
again be quasicrystalline. Indeed, the 2D quasicrystalline
tilings with 5-fold orientational order are all closely related to the Penrose tiling [31, 33, 35, 36, 45]. (Note that,
although the usual Penrose tiling has at most one point
of exact D5 symmetry, the Penrose-like CQC living at
the boundary of {3, 5, 3} can have 12 such points, as explained above. This is the higher-dimensional analogue
of a phenomenon that already occurs in the 1D CQCs
constructed above: the CQC generated from a regular
p-gon initial seed will have 2p points of perfect reflection
symmetry, in contrast to the self-similar 1D quasicrystal that it locally resembles, which has at most one such
point.)
The conjecture that {3, 5, 3} hosts a CQC generalization of the Penrose tiling on its boundary is supported
by a calculation [46] of the ratio Nk+1/Nk as k → ∞,
where Nk is the number of boundary cells after k layers
of vertex completion (this ratio is expected to be equal
to the largest eigenvalue of the matrix Mτ associated to
the inflation rule τ induced by the vertex completion).
The limiting ratio is found to be Nk+1/Nk → ϕ
8
, where
ϕ is the golden ratio. Note that this is irrational and
PV (as expected for a 2D quasicrystal) and is a power
of ϕ (as expected for a quasicrystal with 5-fold orientational order in particular [31, 33, 35, 36]). If we compare
this to the scaling ratio for the standard Penrose tiling
(Nk+1/Nk → ϕ
2
), it suggests either that a single layer of
vertex completion in the {3, 5, 3} honeycomb corresponds
to four iterations of the usual Penrose tiling inflation rule,
or else that the Penrose tiling and {3, 5, 3} CQC are related in some way besides local isomorphism.
We have seen that applying vertex completion to a
regular {p, q} tiling of hyperbolic space yields a τQ(p, q)-
quasicrystal. There are, however, other τ -quasicrystals
7
that are not obtained in this way – like the example given
above in Eq. (3). We wonder whether every remaining
inflation rule τ is also naturally induced by applying some
appropriate generalization of vertex completion to some
appropriate tiling of hyperbolic space. Tilings beyond
the regular {p, q} type would seem to be necessary.
The remarkable conformal geometry of CQCs suggests
that their importance extends beyond the realm of holographic TN models. We propose to use them as the underlying spaces on which to discretize CFTs, in at least
two ways. First, one can discretize a QFT partition function onto a τ -quasicrystal directly. After implementing
a real space renormalization group procedure whereby
DOF are decimated according to τ
−1
, the RG fixed points
can be identified with the discrete CFTs. Second, one can
work by analogy with AdS/CFT. Consider the partition
function ZS,n[y] of a discretized field theory on the n-fold
image Sn under vertex completion of a simply-connected
subset S of the bulk tessellation, such that the fields take
values y at the boundary of Sn. As n → ∞, we propose
to interpret ZS,∞[y] as the moment-generating function
of a discrete CFT on the boundary.
From a practical standpoint, such CQC-based discretizations may be important for studying scaleinvariant physical systems such as CFTs or condensed
matter systems at their critical points. These discretizations should permit finite-size simulations of such systems, in ways which preserve an exact discrete subgroup
of their scale symmetry. This is in contrast with ordinary lattice gauge theory simulations, or other periodic
lattice models, which instead preserve an exact discrete
subgroup of translation symmetry, at the cost of breaking
scale invariance. We can attempt to finitize a numerical
calculation on a conformal quasicrystal by restricting to
an annulus in the reciprocal space of the quasicrystal and
imposing the boundary condition that observables on the
inner and outer boundaries of the annulus are the same
up to an appropriate scale factor. This would provide the
analog in discrete CFTs of a periodic boundary condition
in a periodic lattice model, along the scale direction instead of in real space. The resulting finite problem can
then be attacked with a large arsenal of Monte Carlo and
tensor network methods. Our hope is that this approach
may lead to more accurate and efficient numerical simulation of such systems, perhaps allowing us to simulate
much larger systems, and leading to qualitative improvements in our understanding.
TN algorithms based on inflations and deflations may
also find use in the numerical description of quantum
critical states. We can imagine implementing a MERAlike coarse-graining scheme induced by the quasicrystalline structure. Consider the simplest τ -quasicrystals,
the 1D Fibonacci quasicrystals generated by the inflation
rule τ : {α, β} 7→ {β
1/2β
1/2
, β1/2αβ1/2}. Given an initial Fibonacci quasicrystal Π, we can use a deflation-like
rule to obtain a coarser quasicrystal c(Π) in two steps:
(i) slice every β interval into two halves, β
1/2
, resulting in a string which can be uniquely partitioned into
FIG. 4: A ‘quasi-MERA’ tensor network based on the 1D
Fibonacci quasicrystal. Vertices denote tensors and edges denote contractions between tensors. 3- and 4-legged tensors
represent isometries and disentanglers, respectively. Dotted
lines separate layers related by the Fibonacci deflation rule.
substrings of the form β
1/2β
1/2 and β
1/2αβ1/2
; (ii) glue
these substrings together to form intervals α
0 = β
1/2β
1/2
and β
0 = β
1/2αβ1/2 of respective lengths Lα0 = Lβ and
Lβ0 = Lα+Lβ. Iterating this procedure yields a sequence

c
k
(Π)	
k∈Z≥0
of successively coarser quasicrystals. We
can now construct a MERA-like circuit as follows. Embed each quasicrystal c
k
(Π) into the two-dimensional
plane, such that c
k+1(Π) is parallel to and lies above
c
k
(Π) for every k. Assign to every point in c
k
(Π) a tensor,
and contract each tensor only with its nearest neighbors
in c
k+1(Π) and c
k−1
(Π). This results in 3- and 4-legged
tensors; if we choose these to be isometries and unitary
disentanglers, respectively, then we acquire the desired
MERA-like circuit. We call this network, depicted in
Fig. 4, the quasi-MERA due to its relationship with the
quasicrystalline inflation rule τ .
To see why the quasi-MERA may be special, we contrast the deflation-based decimation procedure of the τ -
quasicrystal with the standard block decimation of the
periodic crystal. Unlike the periodic crystal, for every
τ -quasicrystal layer there is a local refinement (inflation)
rule which is inverted by an unambiguous local coarsegraining (deflation) rule. To see why this cannot hold for
an ordinary crystal, consider the example of a 1D periodic lattice with intervals of length a. We can produce
a more refined lattice (with intervals of length a/2) by
the local rule of chopping each interval in half; but the
inverse coarse-graining transformation is not locally well
defined: there is an ambiguity about which pair of short
intervals to glue together to make a long one, so that N
‘joiners’ at widely-separated points on the lattice would
make different, incompatible choices about which tiles to
join, and O(N) defects would be produced. Hence, block
decimating a periodic lattice destroys information about
how to locally recover the original lattice. Since the or-
8
dinary (binary) MERA architecture relies on this form
of block decimation, its description of a quantum state is
necessarily lossy, even at criticality. By contrast, when
coarse-graining the Fibonacci quasicrystal as in Fig. 4,
one can locally and unambiguously determine, from the
tiles α and β in a given layer, where to place the larger
intervals α
0 and β
0
in the next layer up. In this sense,
the coarse-graining transformation for a τ -quasicrystal is
lossless, in contrast to the block decimation of a periodic
lattice. For this reason, we ask whether the quasi-MERA
can give an exact description of a quantum critical state
provided that the system is already discretized on the
appropriate quasicrystal. This is a nontrivial statement
that requires numerical checking and benchmarking.
Geometrically, the quasi-MERA construction of Fig. 4
generates a novel emergent ‘tiling’ of the hyperbolic halfplane by hexagons, with 3 or 4 glued together at a vertex.
However, this network should be conceptually separated
from the TNs considered in the main paper because, unlike those, this network can harbor unitary disentanglers
and has a preferred causal direction. Specifically, we do
not believe that the quasi-MERA should be interpreted
as a discretization of a space-like slice of AdS2+1. In view
of Refs. [18] and [27], we ask whether Fig. 4 could be interpreted as a discretization of the kinematic space, or
some other causal geometry.
We leave the investigation of these many exciting possibilities for future studies.
Acknowledgments
We thank Ehud Altman, Guifre Vidal and Mudassir
Moosa for helpful discussions. LB acknowledges support from an NSERC Discovery Grant. MD acknowledges the NSF Graduate Research Fellowship Program
and the Perimeter Institute for Theoretical Physics for
partial funding. FF acknowledges support from a Lindemann Trust Fellowship of the English Speaking Union,
and the Astor Junior Research Fellowship of New College,
Oxford. Research at Perimeter Institute is supported by
the Government of Canada through the Department of
Innovation, Science and Economic Development and by
the Province of Ontario through the Ministry of Research
and Innovation. Figs. 2 and 3 have been generated with
the assistance of the KaleidoTile software [47].
[1] J. M. Maldacena, The Large N limit of superconformal
field theories and supergravity, Int. J. Theor. Phys. 38,
1113 (1999) [Adv. Theor. Math. Phys. 2, 231 (1998)]
[hep-th/9711200].
[2] E. Witten, Anti-de Sitter space and holography, Adv.
Theor. Math. Phys. 2, 253 (1998) [hep-th/9802150].
[3] J. Kaplan, Lectures on Ads/CFT from the Bottom Up,
Johns Hopkins University course notes (unpublished).
[4] M. Van Raamsdonk, Gen. Rel. Grav. 42,
2323 (2010) [Int. J. Mod. Phys. D 19,
2429 (2010)] doi:10.1007/s10714-010-1034-0,
10.1142/S0218271810018529 [arXiv:1005.3035 [hepth]].
[5] K. G. Wilson, Phys. Rev. D 10, 2445 (1974).
doi:10.1103/PhysRevD.10.2445
[6] G. Vidal, Entanglement Renormalization, Phys. Rev.
Lett. 99, no. 22, 220405 (2007) [cond-mat/0512165].
[7] G. Vidal, Class of Quantum Many-Body States That Can
Be Efficiently Simulated, Phys. Rev. Lett. 101, 110501
(2008) [quant-ph/0610099].
[8] G. Vidal, Entanglement Renormalization: an Introduction, in Understanding Quantum Phase Transitions,
CRC Press (2010) [arXiv:0912.1651].
[9] R. N. C. Pfeifer, G. Evenbly and G. Vidal, Entanglement
renormalization, scale invariance, and quantum criticality, Phys. Rev. A 79, 040301 (2009) [arXiv:0810.0580
[cond-mat.str-el]].
[10] G. Evenbly and G. Vidal, Tensor Network States and Geometry, J. Stat. Phys. 145, 891 (2011) [arXiv:1106.1082
[quant-ph]].
[11] R. Orus, Advances on Tensor Network Theory: Symmetries, Fermions, Entanglement, and Holography, Eur.
Phys. J. B 87, 280 (2014) [arXiv:1407.6552 [condmat.str-el]].
[12] B. Swingle, Entanglement Renormalization and Holography, Phys. Rev. D 86, 065007 (2012) [arXiv:0905.1317
[cond-mat.str-el]].
[13] B. Swingle, Constructing holographic spacetimes using
entanglement renormalization, arXiv:1209.3304 [hep-th].
[14] X. L. Qi, Exact holographic mapping and emergent spacetime geometry, arXiv:1309.6282 [hep-th].
[15] J. Molina-Vilaplana, Holographic Geometries of onedimensional gapped quantum systems from Tensor Network States, JHEP 1305, 024 (2013) [arXiv:1210.6759
[hep-th]].
[16] F. Pastawski, B. Yoshida, D. Harlow and J. Preskill,
Holographic quantum error-correcting codes: Toy models for the bulk/boundary correspondence, JHEP 1506,
149 (2015) [arXiv:1503.06237 [hep-th]].
[17] P. Hayden, S. Nezami, X. L. Qi, N. Thomas, M. Walter and Z. Yang, Holographic duality from random tensor networks, JHEP 1611, 009 (2016) [arXiv:1601.01694
[hep-th]].
[18] B. Czech, L. Lamprou, S. McCandlish and J. Sully, Tensor Networks from Kinematic Space, JHEP 1607, 100
(2016) [arXiv:1512.01548 [hep-th]].
[19] M. Han and L. Y. Hung, Loop Quantum Gravity, Exact Holographic Mapping, and Holographic Entanglement Entropy, Phys. Rev. D 95, no. 2, 024011 (2017)
[arXiv:1610.02134 [hep-th]].
[20] X. L. Qi, Z. Yang and Y. Z. You, Holographic coherent
states from random tensor networks, JHEP 1708, 060
(2017) [arXiv:1703.06533 [hep-th]].
[21] G. Evenbly, Hyperinvariant Tensor Networks and Holography, Phys. Rev. Lett. 119, no. 14, 141602 (2017)
[arXiv:1704.04229 [quant-ph]].
9
[22] T. J. Osborne and D. E. Stiegemann, Dynamics for holographic codes, arXiv:1706.08823 [quant-ph].
[23] N. Bao, C. Cao, S. M. Carroll and A. Chatwin-Davies,
De Sitter Space as a Tensor Network: Cosmic No-Hair,
Complementarity, and Complexity, Phys. Rev. D 96, no.
12, 123536 (2017) [arXiv:1709.03513 [hep-th]].
[24] A. Jahn, M. Gluza, F. Pastawski and J. Eisert, Holography and criticality in matchgate tensor networks,
arXiv:1711.03109 [quant-ph].
[25] M.A. Nielsen and I.L. Chuang, Quantum computation
and quantum information, Cambridge University Press
(2010).
[26] B. Czech, L. Lamprou, S. McCandlish and J. Sully, Integral Geometry and Holography, JHEP 1510, 175 (2015)
[arXiv:1505.05515 [hep-th]].
[27] A. Milsted and G. Vidal, arXiv:1812.00529 [hep-th].
[28] H.S.M. Coxeter, Regular honeycombs in hyperbolic space,
Proceedings of the International Congress of Mathematicians 3, 155 (1954).
[29] L. Brekke and P. G. O. Freund, Phys. Rept. 233, 1
(1993). doi:10.1016/0370-1573(93)90043-D
[30] J.M. Luck, A classification of critical phenomena on
quasicrystals and other aperiodic structures, Europhysics
Letters 24, 359 (1993).
[31] M. Senechal, Quasicrystals and Geometry, Cambridge
University Press (1995).
[32] C. Janot, Quasicrystals: A Primer, Clarendon Press, Oxford (1994).
[33] M. Baake and U. Grimm, Aperiodic Order: Volume 1:
A Mathematical Invitation, Cambridge University Press
(2013).
[34] L. Boyle and P. J. Steinhardt, Self-Similar OneDimensional Quasilattices, arXiv:1608.08220 [math-ph].
[35] L. Boyle and P. J. Steinhardt, Coxeter Pairs, Ammann
Patterns and Penrose-like Tilings, arXiv:1608.08215
[math-ph].
[36] M. Gardner, Extraordinary nonperiodic tiling that enriches the theory of tiles, Sci. Amer. 236, 110 (1977).
[37] E. Bombieri and J.E. Taylor, Which distributions of matter diffract? An initial investigation, J. Phys. Colloques
47, C3-19 (1986); Quasicrystals, tilings, and algebraic
number theory: some preliminary connections, Contemp.
Math 64, 241 (1987).
[38] H.S.M. Coxeter, Regular Polytopes, Methuen & Co. Ltd.,
London (1948).
[39] R. Rietman, B. Nienhuis, and J. Oitmaa, The Ising
model on hyperlattices, Journal of Physics A: Mathematical and General 25, 6577 (1992). doi:10.1088/0305-
4470/25/24/012
[40] P. H. Ginsparg, Applied Conformal Field Theory, in
Fields, Strings and Critical Phenomena (Les Houches,
Session XLIX, 1988) [hep-th/9108028].
[41] P. Di Francesco, P. Mathieu and D. Senechal, Conformal
Field Theory, Springer-Verlag, New York (1997).
[42] W. Magnus, Noneuclidean Tesselations and Their
Groups, Academic Press, New York and London (1974).
[43] T. Banks, W. Fischler, S. H. Shenker and
L. Susskind, Phys. Rev. D 55, 5112 (1997)
doi:10.1103/PhysRevD.55.5112 [hep-th/9610043].
[44] I. R. Klebanov and M. J. Strassler, JHEP 0008,
052 (2000) doi:10.1088/1126-6708/2000/08/052 [hepth/0007191].
[45] D.S. Rokhsar, D.C. Wright,and N.D. Mermin, The twodimensional quasicrystallographic space groups with rotational symmetries less than 23-fold, Acta Cryst. A 44,
197 (1988).
[46] L. Nemeth, The growing ratios of hyperbolic regular mosaics with bounded cells, Armenian J. of Math. 9, 1 (2017)
[arXiv:1705.02648 [math.MG]].
[47] J. Weeks, KaleidoTile, a computer program for creating
spherical, Euclidean and hyperbolic tilings.
[48] Note that, in this paper, as in [16, 21, 24], we focus on ordinary regular {p, q} tesselations (i.e. tesselations where
each tile is a regular p-gon, q such tiles meet at each
vertex, and p and q are both finite), since these represent the natural discretizations of theories that are local
in the bulk. Another fascinating possibility is to relax
this locality restriction and consider {p, ∞} tilings of the
hyperbolic plane in which infinitely many tiles meet at
each vertex; in this case, tile edges are infinitely long,
and the tile vertices live at infinity, on the boundary of
the hyperbolic plane, where they can then induce a periodic structure at infinity. Ref. [22] contains a detailed
exploration of this latter possibility and, in particular, in
this context presents an interesting toy model in which
the discrete symmetries in the bulk may be related to
a discretization of the conformal group of the boundary.
The dual cases {∞, q} consist of regular polygons with
an infinite number of sides (apeirogons), with q meeting
at each vertex. When q is a prime p, the boundary theory
is then naturally described by the p-adic numbers [29].
[49] Yet another possibility is to replace the regular tiling
in the bulk by a random tensor network as in [17]. In
AdS/CFT, a key role is played by the isometry group of
the bulk AdS space, and a regular tiling has the advantage that it preserves a large discrete subgroup of this
symmetry. However, for some purposes, a random tensor
network may also have certain advantages, and it would
be interesting to investigate the mathematical structure
that it induces on the boundary. If the random tensor
network in the bulk respects the properties of the regular tiling in a statistical sense, then the random structure
induced on the boundary should also respect the properties of the corresponding conformal quasicrsytal in a
statistical sense, but we leave the investigation of this
topic to future work.
[50] Strictly speaking, this is a τ -quasicrystal of degree two,
since τ acts on two interval types; if τ acts on n interval
types we would have a τ -quasicrystal of degree n.
[51] Note that, besides AdS/CFT, examples of holography
include the BFSS matrix model [43] and the KlebanovStrassler construction [44]. The ideas described in this
paper relate to the AdS/CFT context; but we hope that
progress in this context may lead to progress in the other
holographic settings as well.