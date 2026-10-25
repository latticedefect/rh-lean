License: arXiv.org perpetual non-exclusive license
arXiv:2601.07769v1 [hep-th] 12 Jan 2026
Spacetime Quasicrystals
Latham Boyle
Higgs Centre for Theoretical Physics, University of Edinburgh, UK
Perimeter Institute for Theoretical Physics, Waterloo, Ontario, Canada
Sotirios Mygdalas
Perimeter Institute for Theoretical Physics, Waterloo, Ontario, Canada
Department of Physics & Astronomy, University of Waterloo, Waterloo, Ontario, Canada
(January 12, 2026)
Abstract
Self-similar quasicrystals (like the famous Penrose and Ammann-Beenker tilings) are exceptional geometric structures in which long-range order, quasiperiodicity, non-crystallographic orientational symmetry, and discrete scale invariance are tightly interwoven in a beautiful way. In this paper, we show how such structures may be generalized from Euclidean space to Minkowski spacetime. We construct the first examples of such Lorentzian quasicrystals (the spacetime analogues of the Penrose or Ammann-Beenker tilings), and point out key novel features of these structures (compared to their Euclidean cousins). We end with some (speculative) ideas about how such spacetime quasicrystals might relate to reality. This includes an intriguing scenario in which our infinite 
(
3
+
1
)
D universe is embedded (like one of our spacetime quasicrystal examples) in a particularly symmetric 
(
9
+
1
)
D torus 
T
9
,
1
 (which was previously found to yield the most symmetric toroidal compactification of the superstring). We suggest how this picture might help explain the mysterious seesaw relationship 
M
Pl
​
M
vac
≈
M
EW
2
 between the Planck, vacuum energy, and electroweak scales (
M
Pl
, 
M
vac
, 
M
EW
).

preprint: hYp3R-Qu451
IIntroduction
Refer to caption
Refer to captionRefer to caption
Figure 1:Left, a patch of the Penrose tiling [58] given by rhombs in purple, underlaid by its “inflation” in pink. Right top, the thin (red) and thick (blue) Penrose rhombs, along with their edge-matching rules and inflation rules. Right bottom, Conway’s version of the tiles: “darts” (red) and “kites” (blue) are given with their inflation rules. The two versions are equivalent since tilings built from kites and darts are mutually locally derivable from tilings by rhombs. For an introduction to the Penrose tiling, see Ref. [31].
Self-similar quasicrystals (like the Penrose tiling [58, 31] in Fig. 1) are mathematical structures whose beautiful and unexpected properties have fascinated mathematicians since their discovery in the 1970s [31, 36, 8, 5]. Among many other fascinating features, they: (i) are intrinsically non-periodic, yet perfectly long-range ordered (with a pure-point diffraction spectrum, like a crystal); (ii) have a “non-crystallographic” orientational symmetry – too large to be compatible with any periodic pattern; and (iii) embody a kind of discrete scale-invariance or self-similarity that is also impossible in a periodic pattern. Moreover, these three features are tightly intertwined – a manifestation of the deep connections between the geometry of lattices [19], Coxeter’s theory of reflection symmetry [20, 21, 22, 40], and algebraic number theory [61, 46, 17].

Such patterns were initially of interest to mathematicians, but beautiful mathematical ideas often manage to find a place in the real world! In the 1980s, these patterns turned out to be the blueprints for a new class of materials (quasicrystals), first discovered in the lab [62], and later found to also occur naturally [13] (forming e.g. in the birth of the Solar System [39], in lightning strikes [12], and in the first atomic bomb test [11]). More recently, they have also appeared in other, completely different situations: as the blueprints for quantum error correcting codes [48], and in the context of discretizing scale-invariant/conformally-invariant systems and “discrete holography” [15, 16], all of which suggests a possible connection to quantum gravity.

Motivated both by these physical connections, and also by pure mathematical interest, in this paper we show how self-similar quasicrystals may be naturally generalized from Euclidean space to Minkowski spacetime; and we construct the first examples of such Lorentzian quasicrystals (essentially the spacetime analogues of Euclidean quasicrystals like the Penrose tiling or the Ammann-Beenker tiling).1
1We draw the reader’s attention to previous references [29, 65, 30, 38] that have studied dynamical/physical models that they dub “time quasicrsystals” or “spacetime quasicrystals.” These are something different from the spacetime patterns constructed in present paper, in which quasiperiodicity, non-crystallographic orientational symmetry, and discrete self-similarity are intrinsically knit together as in the Penrose or Ammann-Beenker tilings.
 We point out key novel features of these objects (compared to their Euclidean cousins), and end with some (speculative) ideas about how such spacetime quasicrystals might relate to reality.

A summary of the paper is as follows:

In Sec. II we introduce some background about lattices and their symmetries, Coxeter’s general theory of reflection groups, and algebraic number theory.

In Sec. III, as a warm-up for spacetime, we first develop the theory of quasicrystals in ordinary Euclidean space. After reviewing the standard “cut-and-project” (C&P) scheme (for constructing a quasicrystal by taking an irrationally-sloped “cut” through a higher-dimensional lattice, and projecting nearby lattice points onto the cut), we describe a variant of particular interest, which we call the “symmetric cut-and-project” (sC&P) scheme, in which quasiperiodicity, non-crystallographic symmetry, and discrete scale-invariance are intrinsically interwoven in the desired fashion (as in the Penrose or Ammann-Beenker tilings). Whereas the most standard C&P scheme uses a “window” to choose lattice points near the cut, we also discuss a more general C&P scheme based on a “weighting function” (which weights different points differently, according to their distance from the cut), and this allows us to define “self-dual” and “globally-scale-invariant” quasicrystals. (This will be important when we turn to Lorentzian quasicrystals.) To illustrate all of this, we use sC&P to construct the standard Ammann-Beenker tiling, as well as its self-dual variant (see Fig. 7). We end by discussing the types of (quasi)symmetries/dualities that sC&P quasicrystals have, and delineating two distinct types of scale invariance (“local” and “global”).

This section is mainly a review, although the reader may find certain aspects of our formulation novel or helpful, as it has been designed (i) to clarify the logical connection between quasiperiodicity, non-crystallographic symmetry and discrete self-similarity or scale-invariance; and (ii) relatedly, to make the generalization from Euclidean to Lorentzian spacetime simple and natural. (And, to our knowledge, our notions of self-dual and globally-scale-invariant quasicrystals are also new.)

In Sec. IV we are finally ready to extend our discussion to spacetime. First, in Sec. IV.1, we introduce Lorentzian lattices (i.e. lattices in Minkowski spacetime) and their reflection symmetries, focusing on the key novel features compared to lattices in Euclidean space. Then in Sec. IV.2 we explain how the sC&P algorithm may be naturally extended to spacetime. Crucially, the quasicrystal’s non-crystallographic orientational symmetry is now a dramatically larger (in fact infinite!) group, and consequently, the sC&P window (or weighting function) must also be much more symmetric. In Sec. IV.3 we discuss further consequences of this fact: spacetime quasicrystals are a symmetric point set without an associated symmetric tiling; and they do not have local scale invariance, but instead can have global scale invariance or self-duality. Then, in Sec. IV.4, we construct the first two examples of such spacetime quasicrystals: (i) the 
1
+
1
 dimensional (self-dual or globally-scale-invariant) spacetime quasicrystal obtained from the 
(
3
+
1
)
 dimensional odd self-dual Lorentzian lattice 
I
3
,
1
, and (ii) the four particularly interesting 
3
+
1
 dimensional (self-dual or globally-scale-invariant) spacetime quasicrystals obtained from the remarkable 
(
9
+
1
)
 dimensional even self-dual Lorentzian lattice 
II
9
,
1
.

In Sec. V we present some (speculative) ideas about how such spacetime quasicrystals might relate to reality.

Sec. V.1 is devoted to one such speculation: In Ref. [52], Moore pointed out that the most symmetric toroidal compactification of the superstring was obtained by curling all 10 dimensions of spacetime (including time) into a particularly symmetric torus 
T
9
,
1
 obtained by modding out 
(
9
+
1
)
D Minkowski space by the remarkable 
(
9
+
1
)
D even self-dual lattice 
𝕀
​
𝕀
9
,
1
: 
T
9
,
1
=
ℝ
9
,
1
/
𝕀
​
𝕀
9
,
1
. At the time, it seemed that this 10D torus couldn’t have anything to do with the real world and was of purely academic interest (as it seemed to have closed time like curves, and lack our 
3
+
1
 macroscopic dimensions). However, we explain how the quasicrystal construction in Sec. IV.4.2 suggests a potential way around this conclusion: the most symmetric embeddings of 
(
3
+
1
)
D Minkowski spacetime 
ℝ
3
,
1
 in the 10D torus 
T
9
,
1
 are irrationally-sloped with respect to the torus, so that 
ℝ
3
,
1
 wraps around and around the torus, densely filling it, without ever intersecting itself. An observer confined to this 
ℝ
3
,
1
 would regard themselves as living in infinite 4D Minkowski spacetime, despite the fact that this spacetime is embedded in the completely compactified 10D spacetime torus 
T
9
,
1
 (the universe in a nutshell!). Moreover, we explain some (very tentative) arguments suggesting that this scenario might even be a helpful starting point for explaining the mysteriously large hierarchies between the Planck scale 
M
Pl
, the electroweak scale 
M
EW
 and the vacuum energy scale 
M
vac
 (
M
Pl
≫
M
EW
≫
M
vac
), as well as the seesaw relationship they are observed to obey (
M
Pl
​
M
vac
≈
M
EW
2
).

Sec. V.2 points out various other speculations and suggestions for why spacetime quasicrystals may be useful as a tool for discretizing/studying a variety of (nearly) scale-invariant physical systems of interest; and how they may connect to (or be useful in) other approaches to studying quantum gravity.

Finally, two appendices contain more technical results:

Appendix A summarizes Vinberg’s analysis of the reflection symmetries of self-dual Lorentzian lattices (since some of Vinberg’s relevant papers are hard to obtain, have not been translated into English, and also contain potentially-confusing typos in their Coxeter-Dynkin diagrams, which we correct).

Appendix B explains how the scale factors characterizing the discrete scale invariance of a quasicrystal are related to the units of an associated algebraic number field, and tabulates these number fields for the self-dual Lorentzian lattices up to dimension 10.

IIBackground Material
We begin in this section by reviewing some useful background material about mathematical lattices, Coxeter’s theory of reflection groups, and algebraic number theory.

II.1Lattices
In this subsection we give a brief summary of some of the key properties of mathematical lattices we will need in this paper. For more details see [19].

Let 
{
𝐛
i
}
 (
i
=
1
,
…
,
d
) be a basis for 
V
=
ℝ
d
. The 
ℤ
-span of 
{
𝐛
i
}
 is a 
d
-dimensional lattice 
Λ
∈
V
, i.e. 
Λ
 is the set of points in 
ℝ
d
 given by

Λ
=
{
∑
i
=
1
d
n
i
​
𝐛
i
​
(
n
i
∈
ℤ
)
}
.
(1)
Note that the choice of lattice basis 
{
𝐛
i
}
 is not unique: another basis 
{
𝐛
i
′
}
 generates the same lattice 
Λ
 if and only if it is related to 
{
𝐛
i
}
 by 
𝐛
i
′
=
M
i
​
j
​
𝐛
j
, where 
M
i
​
j
∈
GL
​
(
d
,
ℤ
)
 is an integer 
d
×
d
 matrix with determinant 
±
1
.

We let 
Λ
𝐭
 denote the same lattice 
Λ
 translated (relative to the origin of 
ℝ
d
) by the vector 
𝐭
∈
ℝ
d
:

Λ
𝐭
=
{
∑
i
=
1
d
𝐭
+
n
i
​
𝐛
i
​
(
n
i
∈
ℤ
)
}
.
(2)
The 
d
-dimensional parallelotope 
τ
 with edges 
𝐛
i

τ
=
{
∑
i
=
1
d
x
i
​
𝐛
i
,
 0
≤
x
i
<
1
}
(3)
is called a unit cell for the lattice (since every point in the lattice is related to a unique point in the fundamental domain by translation by an integer linear combination of the basis vectors). In other words, 
τ
=
ℝ
d
/
Λ
.

We will regard 
ℝ
d
 as a 
d
-dimensional vector space 
V
 equipped with a real-valued inner product 
⟨
⋅
,
⋅
⟩
.2
2In Sec. IV, in order to pass from space to spacetime, we will generalize 
⟨
⋅
,
⋅
⟩
 from a (positive definite) inner product to a (indefinite) nondegenerate bilinear form.
 Since the inner product is positive definite, we can choose an orthonormal basis (or “Cartesian basis”) 
{
𝐞
α
}
 for 
V
 with

⟨
𝐯
,
𝐰
⟩
=
⟨
v
α
​
𝐞
α
,
w
β
​
𝐞
β
⟩
=
v
α
​
δ
α
​
β
​
w
β
(4)
where 
δ
α
​
β
 is the Kronecker delta.

Given any 
Λ
, we can define its dual lattice 
Λ
∗
 as the set of all vectors that have integer inner product with any point in 
Λ
:

Λ
∗
=
{
𝐯
∗
∈
V
|
⟨
𝐯
∗
,
𝐯
⟩
∈
ℤ
,
∀
𝐯
∈
Λ
}
.
(5)
We say 
Λ
 is an integer lattice if the inner product of any two vectors in the lattice is an integer

⟨
𝐯
,
𝐯
′
⟩
∈
ℤ
(
∀
𝐯
,
𝐯
′
∈
Λ
)
.
(6)
Note that if 
Λ
 is an integer lattice it is a subset of its dual lattice (
Λ
⊆
Λ
∗
).

We say 
Λ
 is a unimodular lattice if its unit cell 
τ
 has unit volume; or, in other words, if the 
d
×
d
 matrix whose columns are the basis vectors 
𝐛
i
 has:

det
​
{
𝐛
i
}
=
±
1
.
(7)
We say 
Λ
 is self-dual if it is the same as its dual lattice

Λ
=
Λ
∗
.
(8)
Λ
 is self-dual if and only if it is integer and unimodular.

A self-dual lattice 
Λ
 is even or Type II if the inner product of any two points in 
Λ
 is an even integer; otherwise, it is odd or Type I.

Self-dual lattices are relatively rare: Euclidean self-dual lattices have been classified up to dimension 
d
=
25
 and are summarized in Table 2.2 in [19]. Type I lattices exist in all dimensions: up to 
d
=
8
, the only Type I lattice is the hypercubic lattice 
ℤ
d
; for 
d
≥
9
 a second lattice 
E
8
⊗
ℤ
d
 appears; in 
d
=
12
 there is a third lattice 
D
12
+
; and the number increases in higher dimensions.

Type II lattices have especially remarkable properties and are even rarer: they only occur when the dimension 
d
 is a multiple of 8. In the lowest dimension (
d
=
8
) the unique Type II lattice the 
E
8
 root lattice. Next, in 
d
=
16
, there are two such lattices: 
E
8
⊕
E
8
 and the 
S
​
O
​
(
16
)
 root lattice 
D
16
+
. Then, in 
d
=
24
, there are 24 such lattices, including one particularly remarkable lattice with no roots (the Leech lattice). And in higher dimensions (
d
=
32
,
40
,
…
) the number grows rapidly.

In Sec. IV, we will see there is a much simpler classification of self-dual lattices in spacetime and, more generally, in spaces with indefinite signature 
(
p
,
q
)
.

Refer to caption
Refer to caption
Figure 2:The Coxeter-Dynkin diagrams for the irreducible Coxeter groups of finite/spherical type (left panel) and affine/planar type (right panel). The non-crystallographic cases (
H
4
, 
H
3
 and 
I
2
n
) are grouped in the box at lower left. Each affine diagram (at right) may be obtained by adding a single “extending root” to the corresponding finite crystallographic diagram (at left); or, alternatively, by removing a single extending node (any of the black nodes) from any affine diagram (at right) we obtain the corresponding finite crystallographic diagram (at left).
II.2Coxeter Theory
In this subsection, we briefly summarize some basic notions of Coxeter’s theory of reflection groups [20, 21, 22, 40, 49].

Consider the vector space 
V
=
ℝ
d
 equipped with the (positive definite) inner product 
⟨
⋅
,
⋅
⟩
. In the basis 
{
𝐯
μ
}
 (
μ
=
1
,
…
,
d
), the metric is a symmetric, positive-definite matrix 
g
μ
​
ν
=
⟨
𝐯
μ
|
𝐯
ν
⟩
.

Now consider a codimension-one hyperplane through the origin in 
V
 (a mirror 
M
), with normal vector 
𝐫
=
r
μ
​
𝐯
μ
 (its root). Reflection through 
M
 corresponds to the linear map

𝐱
→
𝐱
−
2
​
⟨
𝐱
,
𝐫
⟩
⟨
𝐫
,
𝐫
⟩
​
𝐫
.
(9)
In the basis 
{
𝐯
μ
}
, this is described by 
x
μ
→
R
ν
μ
​
x
ν
 with the reflection matrix

R
ν
μ
=
δ
ν
μ
−
2
​
r
μ
​
r
ν
r
2
(10)
where, throughout this paper, we use the standard physics notation where Greek indices are lowered and raised using the metric 
g
μ
​
ν
 and its inverse 
g
μ
​
ν
, respectively, the “Einstein summation convention” in which a pair of repeated indices (one up and one down) are implicitly summed from 
1
 to 
d
, and 
r
2
≡
⟨
𝐫
,
𝐫
⟩
=
r
μ
​
r
μ
. Note that the matrix 
R
ν
μ
 squares to the identity matrix

R
2
=
1
.
(11)
If two different mirrors 
M
i
 and 
M
j
 meet at an angle 
π
/
m
i
​
j
 (
m
i
​
j
∈
ℤ
+
)
, so that their roots 
𝐫
i
 and 
𝐫
j
 satisfy

⟨
𝐫
i
,
𝐫
j
⟩
(
r
i
2
​
r
j
2
)
1
/
2
=
−
cos
​
π
m
i
​
j
,
(12)
the corresponding reflection matrices 
R
i
 and 
R
j
 satisfy

(
R
i
​
R
j
)
m
i
​
j
=
1
.
(13)
A group that is generated by successive reflections in such mirrors is a reflection group.

A Coxeter group 
G
 is an abstraction and generalization of a reflection group: it is a group generated by 
n
 generators 
S
=
{
R
1
,
…
,
R
n
}
, subject to the relations 
(
R
i
​
R
j
)
m
i
​
j
=
1
, where 
m
i
​
j
 is a symmetric integer 
n
×
n
 matrix 
(
m
i
​
j
=
m
j
​
i
,
m
i
​
j
∈
ℤ
)
, with 
m
i
​
i
=
1
 along the diagonal, and 
m
i
​
j
>
1
 off the diagonal (i.e. when 
i
≠
j
). The pair 
(
G
,
S
)
 is called a Coxeter system. The matrix 
m
i
​
j
 is called the Coxeter matrix, and the corresponding reflections 
R
i
, mirrors 
M
i
, and roots 
𝐫
i
 (
i
=
1
,
…
,
n
)
 are called the fundamental reflections, fundamental mirrors, and fundamental roots, respectively. (The number 
n
 of fundamental roots is called the rank of 
G
.)

So a Coxeter group is specified entirely by its Coxeter matrix 
m
i
​
j
, which is conveniently summarized by a Coxeter diagram (or Coxeter-Dynkin diagram) in which we draw 
n
 dots – one for each fundamental reflection (or mirror, or root) – and then draw a line between each pair of distinct dots 
i
 and 
j
, labelled by the corresponding integer 
m
i
​
j
. For convenience, we then adopt the further standard conventions: if 
m
i
​
j
=
2
 we omit both the line and its integer label; if 
m
i
​
j
=
3
 we draw a single line and suppress the label; if 
m
i
​
j
=
4
 we draw a double line and suppress the label; and if the line connects a long root to a short root, we indicate this by adding an arrow to the line pointing to the short root.

A Coxeter group is irreducible (resp. reducible) if its Coxeter diagram is connected (resp. disconnected). Any reducible Coxeter group naturally decomposes into a product of irreducible Coxeter groups (corresponding to the connected pieces of its Coxeter diagram).

Refer to caption
Refer to caption
Refer to caption
Figure 3:The “Coxeter complex” showing mirrors (geodesic curves) and images of the fundamental domain (triangular regions) for various Coxeter groups: left: the spherical (finite) 
[
5
,
3
]
 (icosahedral) group; center: the affine (planar) 
[
6
,
3
]
 group; right: the hyperbolic 
[
6
,
4
]
 group.
A Coxeter group has an associated geometric representation in the vector space 
V
=
ℝ
n
 spanned by the fundamental roots 
{
𝐫
1
,
…
,
𝐫
n
}
: if we take 
V
 to have a symmetric bilinear form 
B
​
(
𝐯
,
𝐰
)
 such that

B
​
(
𝐫
i
,
𝐫
j
)
=
−
cos
​
π
m
i
​
j
,
(14)
then the generator 
R
i
 is represented by the reflection

R
i
​
(
𝐯
)
=
𝐯
−
2
​
B
​
(
𝐯
,
𝐫
i
)
​
𝐫
i
.
(15)
(Note that vector 
𝐫
i
 is reversed by 
R
i
, while the hyperplane orthogonal to 
𝐫
i
 is fixed pointwise by 
R
i
.) The 
n
×
n
 Schläfli matrix 
S
i
​
j
 is twice the bilinear form 
B
, expressed in the root basis:

S
i
​
j
=
−
2
​
cos
​
π
m
i
​
j
.
(16)
Let 
S
i
​
j
 have 
p
 positive and 
q
 negative eigenvalues: we say it has signature 
{
p
,
q
}
. (Note that 
p
+
q
≤
n
 since 
S
i
​
j
 may also have some zero eigenvalues.)

Using the terminology conventions in [49], irreducible Coxeter groups may be classified into one of four types according to the signature of 
S
i
​
j

• Spherical: if 
{
p
,
q
}
=
{
n
,
0
}
 (i.e. if all eigenvalues of 
S
i
​
j
 are positive);
• Affine: if 
{
p
,
q
}
=
{
n
−
1
,
0
}
 (i.e. if all eigenvalues of 
S
i
​
j
 are positive, except one which vanishes);
• Hyperbolic: if 
{
p
,
q
}
=
{
p
,
1
}
 (i.e. if exactly one eigenvalue of 
S
i
​
j
 is negative);
• Higher-rank: if 
q
≥
2
 (i.e. if at least two eigenvalues of 
S
i
​
j
 are negative).
From a geometrical perspective, we can think about the spherical, affine, and hyperbolic Coxeter groups as reflection groups in the 
k
-dimensional maximally-symmetric space 
Y
k
 of positive, zero or negative curvature, respectively – i.e. the 
k
-dimensional sphere 
S
k
, 
k
-dimensional Euclidean space 
E
k
, or 
k
-dimensional hyperbolic space 
H
k
, respectively (see Fig. 3: left, center and right panels, respectively). For spherical and affine Coxeter groups, we have 
k
=
n
−
1
. In the spherical case, we can think of the 
k
-dimensional sphere 
S
k
 as embedded as the surface 
(
X
0
)
2
+
(
X
1
)
2
+
…
+
(
X
k
)
2
=
1
 in Euclidean space 
E
k
+
1
; and the mirrors as 
k
-dimensional hyperplanes passing through the origin of 
E
k
+
1
 and intersecting the 
S
k
 along “great” 
(
k
−
1
)
-dimensional spheres 
S
k
−
1
, so that the reflections across these hyperplanes in 
E
k
+
1
 naturally induce corresponding reflections across the 
(
k
−
1
)
-spheres 
S
k
−
1
 in 
S
k
. For hyperbolic Coxeter groups, we have 
k
=
p
. We can think of the 
k
-dimensional hyperbolic space 
H
k
 as the upper (
X
0
>
0
) sheet of the hyperboloid 
−
(
X
0
)
2
+
(
X
1
)
2
+
…
+
(
X
k
)
2
=
−
1
 in Minkowski space 
M
k
+
1
; and the mirrors as 
n
-dimensional hyperplanes passing through the origin of 
M
k
+
1
 and intersecting the 
H
k
 along 
(
k
−
1
)
-dimensional hyperbolic spaces 
H
k
−
1
, so that the reflections across these hyperplanes in 
M
k
+
1
 naturally induce corresponding reflections across the 
H
k
−
1
 in 
H
k
 (see Sec. IV).

If we draw all the mirrors in a given reflection group 
G
, they divide up the space 
Y
k
 into a set of congruent convex fundamental domains, which together form a tessellation 
T
 of 
Y
k
. If we pick one such fundamental domain (or Coxeter polytope) 
Γ
, the fundamental roots are the outward pointing normal vectors to its bounding mirror “faces” (or the hyperplanes defining them). So the corresponding Coxeter diagram specifies the shape of the fundamental domain 
Γ
: the number of its faces, and the angle at which each pair of faces meets (see Fig. 3). And the symmetries of the Coxeter diagram reflect symmetries of the Coxeter polytope itself: e.g. the 
ℤ
2
 symmetry of the 
A
n
, 
D
n
 and 
E
6
 graphs, or the larger 
S
3
 symmetry of the 
D
4
 graph which gives rise to the famous triality symmetry of the 
s
​
o
​
(
8
)
 Lie algebra. Given a choice of fundamental domain 
Γ
, successive reflections through its faces can map it to any other copy of 
Γ
 in the tessellation 
T
 of 
Y
k
, so that the “tiles” in 
T
 are in one-to-one correspondence with the elements in the group 
G
.

The spherical Coxeter groups have been completely classified (see the left panel of Fig. 2); and, moreover, Coxeter showed that these are precisely the finite Coxeter groups. The affine Coxeter groups have also been completely classified (see the right panel of Fig. 2). The hyperbolic Coxeter groups have not been classified; although the hyperbolic reflection groups whose fundamental domains are simplices have been classified (see Secs. 6.8 & 6.9 and Figs. 2 & 3 in [40]). Vinberg found additional hyperbolic reflection groups (with non-simplicial fundamental domains) by studying the reflection symmetries of Lorentzian lattices (see Sec. IV and App. A).

A Coxeter group is crystallographic if its geometric representation in 
V
=
ℝ
n
 (the space spanned by the fundamental roots) can stabilize a lattice 
Λ
 in 
V
 (i.e. the 
ℤ
-span of some basis of 
V
). Otherwise it is non-crystallographic. A necessary and sufficient condition for a Coxeter group to be crystallographic is that: (i) all of the edges in its Coxeter diagram are labelled by 
2
, 
3
, 
4
, 
6
, or 
∞
; and (ii) for each circuit (closed loop) in the Coxeter diagram, the number of edges labelled 4 (resp. 6) around the circuit is even (see Sec. 6.6 in [40]).

The crystallographic finite/spherical groups are closely related to affine groups: each affine diagram may be obtained by adding a single “extending node” to one of the crystallographic finite groups (see Fig. 2). The affine diagrams describe the full reflection symmetries of some periodic pattern in Euclidean space 
ℝ
n
, while the crystallographic finite/spherical diagrams arise as the point subgroups of those periodic patterns that fix a point where 
n
−
1
 of the mirrors cross.3
3The crystallographic finite Coxeter groups (and their associated Coxeter-Dynkin diagrams) also play a fundamental role in the classification of the finite-dimensional semi-simple Lie algebras (and their associated Lie groups) [41]. Thus, the list of finite crystallographic Coxeter-Dinkin diagrams in Fig. 2 (namely 
A
n
, 
B
n
, 
C
n
, 
D
n
, 
E
6
, 
E
7
, 
E
8
, 
F
4
 and 
G
2
) is also famous as the list of simple finite-dimensional Lie algebras. More general crystallographic Coxeter-Dynkin diagrams (including affine, hyperbolic and indefinite diagrams) play an analogous role in the classification of Kac-Moody algebras [43].

By contrast, the non-crystallographic finite/spherical groups are those that do not arise as the point groups within a larger periodic pattern. From Fig. 2, the only finite irreducible noncrystallographic Coxeter groups occur in two-dimensions (
I
2
n
, the symmetries of a regular 
n
-gon, with 
n
≠
2
,
3
,
4
,
6
), three-dimensions (
H
3
, the symmetries of the icosahedron) or four-dimensions (
H
4
, the symmetries of the 600-cell, the four-dimensional analogue of the icosahedron). These non-crystallographic groups play an important role in the theory of quasiperiodic tilings and quasicrystals, where they govern the orientational symmetries of such structures: e.g. the 2D Penrose tiling (with decagonal orientational symmetry 
I
2
10
) [58, 32], the 2D Ammann-Beenker tiling (with octagonal symmetry 
I
2
8
) [2, 10], various 3D quasicrystals and tilings (with icosahedral symmetry 
H
3
) [5], and the 4D Elser-Sloane quasicrystal (with symmetry 
H
4
) [27].

One way to obtain a non-crystallographic Coxeter subgroup 
H
 of a Coxeter group 
G
 is by folding its Dynkin diagram. This is process where we partition the fundamental generators of 
G
 into subsets, where all the generators in a given subset commute with one another; and then, for each subset, we take the product of all the generators in that subset, and regard that product as a new fundamental generator. For example (see the upper left of Fig. 4), if we partition the 8 generators 
{
R
1
,
…
,
R
8
}
 of 
E
8
 into four subsets; 
{
R
4
,
R
8
}
, 
{
R
3
,
R
5
}
, 
{
R
2
,
R
6
}
, 
{
R
1
,
R
7
}
, and use these subsets to define the new generators 
P
1
=
R
4
​
R
8
, 
P
2
=
R
3
​
R
5
, 
P
3
=
R
2
​
R
6
 and 
P
4
=
R
1
​
R
7
, we find that the 
P
i
’s obey the Coxeter relations of non-crystallographic Coxeter subgroup 
H
4
∈
E
8
. Fig. 4 illustrates some important examples in which finite Coxeter groups are folded to obtain their non-crystallographic subgroups. (These are the most important foldings from the standpoint of constructing ordinary Euclidean quasicrystals.)

Refer to caption
Figure 4:Obtaining non-crystallographic subgroups of finite Coxeter groups by folding. Top row: the foldings yielding the 
H
4
 and 
I
2
30
 subgroups of 
E
8
. Middle row: the foldings yielding the 
H
3
 and 
I
2
10
 subgroups of 
D
6
. Bottom row: the foldings yielding the 
I
2
5
, 
I
2
8
 and 
I
2
12
 subgroups of 
A
4
, 
B
4
 and 
F
4
 respectively.
II.3Symmetries of Lattices
Given a lattice 
Λ
 in vector space 
V
 with inner product 
⟨
,
⟩
, the automorphism group of 
Λ
, 
Aut
​
(
Λ
)
, is the group of linear transformations from 
V
→
V
 that map 
Λ
 to itself and preserve the inner product between vectors. It is a discrete subgroup of the orthogonal group 
O
​
(
V
)
.

We define a root of the lattice 
Λ
 to be a vector 
𝐫
 of positive norm 
N
​
(
r
)
=
⟨
𝐫
,
𝐫
⟩
>
0
 for which the associated reflection is a symmetry of 
Λ
. If 
Λ
 is self-dual, its roots are just the lattice vectors 
𝐫
∈
Λ
 whose norm 
N
​
(
𝐫
)
=
⟨
r
,
r
⟩
 equals 
1
 or 
2
. In particular, the lattice vectors with 
N
​
(
r
)
=
1
 or 
N
​
(
r
)
=
2
 are called the short roots and long roots, respectively.

The group generated by reflections in the mirrors corresponding to these roots is the reflection subgroup 
Γ
 of 
Aut
​
(
Λ
)
. An important subclass of lattices are reflective lattices – these are lattices for which the reflection subgroup 
Γ
 has finite index in 
Aut
​
(
Λ
)
. In other words, in a reflective lattice, nearly all of the automorphisms are generated by reflections in mirrors.

II.4Coxeter Elements
The product of all of a Coxeter group’s fundamental reflections (in any order) gives a special type of element in the group called a Coxeter element 
C
:

C
=
R
1
​
R
2
​
…
​
R
n
.
(17)
If the Coxeter-Dynkin graph is a tree or a forest of trees (i.e. no closed loops, as is always the case for finite and affine Coxeter groups) – the different Coxeter elements (obtained by multiplying the fundamental roots in different orders) are all equivalent up to symmetry (i.e. in the same conjugacy class in the Coxeter group [40]), so we may speak of the Coxeter element. However, we will later see that for some hyperbolic Coxeter groups, the diagrams do have closed loops, and the various Coxeter elements are not equivalent to one another (e.g. they have different eigenvalues).

The order 
h
 of a Coxeter element, i.e. the smallest positive integer 
h
 such that

C
h
=
1
,
(18)
is called the Coxeter number, and will be finite (resp. infinite) for a finite (resp. infinite) Coxeter group.

For finite 
G
, the eigenvalues of 
C
 are the primitive 
h
-th roots of unity 
ζ
h
m
i
, where 
ζ
h
≡
exp
​
(
2
​
π
​
i
/
h
)
, and 
m
i
 runs over the totatives of 
h
 (i.e. the positive integers less than 
h
 and coprime to 
h
). These eigenvalues occur in complex conjugate pairs 
ζ
h
m
i
 and 
(
ζ
h
m
i
)
∗
=
ζ
h
h
−
m
i
. Letting 
𝐳
m
i
,
𝐳
m
i
∗
 be the corresponding pair of complex-conjugate eigenvectors of 
C
, combinations of the form 
α
​
𝐳
m
i
+
α
∗
​
𝐳
m
i
∗
 span a real, two-dimensional eigenspace called a Coxeter plane, and the Coxeter element rotates this plane by an angle equal to 
2
​
π
​
m
/
h
.

Since the Coxeter elements 
C
 are the highest-order elements in 
G
, these Coxeter planes are particularly symmetric (i.e. they are the planes preserved by the largest subgroup of 
G
), and hence can be used to construct particularly symmetrical quasicrystals.

II.5Algebraic Number Theory
Here we briefly introduce a few basic definitions, ideas and results in algebraic number theory, which will be useful below. For more details, see Refs. [61, 46, 17] for standard introductions to algebraic number theory.

A field is a commutative ring in which the additive identity 
0
 and the multiplicative identity 
1
 are distinct, and any non-zero element has a multiplicative inverse. Classic examples are the rational numbers 
ℚ
, the real numbers 
ℝ
, and the complex numbers 
ℂ
.

An algebraic number field 
K
 is a field that is also a finite dimensional vector space over 
ℚ
. In particular, if the 
K
 is a 
d
-dimensional vector space over 
ℚ
, we say that the field extension 
K
/
ℚ
 has degree 
d
. For example, the field 
ℚ
​
[
D
]
 (of all numbers of the form 
a
+
b
​
D
, where 
a
 and 
b
 are rational numbers, and 
D
 is some fixed square-free integer) may be regarded as a two-dimensional vector space over 
ℚ
 (with basis vectors 
1
 and 
D
), and hence is an algebraic number field of degree two. Algebraic number fields of degree two are particularly simple, and are also known as quadratic fields. 
ℚ
​
[
D
]
 is a real quadratic field when 
D
>
0
 and an imaginary quadratic field when 
D
<
0
.

A monic polynomial 
P
​
(
x
)
 is a polynomial in 
x
 whose leading coeffcient is 
1
. To any element 
α
 in the algebraic number field 
K
 is associated a minimal polynomial 
P
α
,
ℚ
​
(
x
)
, which is the lowest-order monic polynomial with coefficients in 
ℚ
, having 
α
 as a root. The roots of 
P
α
,
ℚ
​
(
x
)
 are called the algebraic conjugates (or just conjugates) of 
α
.4
4If the extension 
K
/
ℚ
 is normal, one can equivalently say the conjugates of 
α
 are the images of 
α
 under the field automorphisms of 
K
 that fix the elements of 
ℚ
 – a key idea in Galois theory.

An algebraic integer is a complex number that is the root of a monic polynomial 
P
​
(
x
)
 with integer coefficients. Let 
𝒪
K
 denote the ring of algebraic integers in 
K
. An element of 
𝒪
K
 whose multiplicative inverse is also in 
𝒪
K
 is called a unit of 
K
. The units of 
K
 form a group under multiplication: the unit group 
𝒪
K
×
.

If we regard 
K
 as a finite-dimensional vector space over 
ℚ
, then multiplication by any element 
α
∈
K
 defines a linear transformation 
m
α
:
K
→
K
, 
m
α
​
(
x
)
=
α
​
x
. The determinant of this linear transformation is called the field norm (or just norm) of 
α
, denoted 
N
K
/
ℚ
​
(
α
)
. The element 
α
∈
K
 is a unit of 
K
 if and only if its norm is a unit in 
ℚ
, i.e. iff 
N
K
/
ℚ
​
(
α
)
=
±
1
.

An algebraic number field 
K
 of degree 
d
=
[
K
:
ℚ
)
]
 may be embedded in 
ℂ
 in 
d
 different ways: 
r
1
 of these are real embeddings (of 
K
 in 
ℝ
), while the remaining embeddings come in 
r
2
 complex-conjugate pairs, so

d
=
r
1
+
2
​
r
2
.
(19)
One way to determine the numbers 
r
1
 and 
r
2
 is as follows: if 
K
 is 
ℚ
​
[
α
]
 (defined as the smallest field containing both 
ℚ
 and 
α
), and 
P
α
,
ℚ
​
(
x
)
 is the minimal polynomial of 
α
 over 
ℚ
, then 
r
1
 is the number of its roots that are real, and 
2
​
r
2
 is the number that are complex.

Dirichlet’s Unit Theorem then tells us that the unit group 
𝒪
K
×
 of the number field 
K
 contains exactly 
r
=
r
1
+
r
2
−
1
 generators 
{
ε
i
}
i
=
1
,
…
,
r
, such that any unit can be written uniquely in the form

ζ
​
ε
1
m
1
​
…
​
ε
r
m
r
(20)
with 
m
i
∈
ℤ
, and 
ζ
 a root of unity in 
𝒪
K
×
. As an abstract group, 
𝒪
K
×
≃
μ
​
(
𝒪
)
×
ℤ
r
; 
r
 is called the rank of 
𝒪
K
, 
μ
​
(
𝒪
)
 is called the torsion group and the set 
{
ε
i
}
i
=
1
,
…
,
r
 are the fundamental units of 
K
.

IIIQuasicrystals in Euclidean space
Quasicrystals are aperiodic patterns that nevertheless have a pure-point Fourier transform (diffraction pattern), like a periodic crystal. And for particularly interesting quasicrystals (like the Penrose tiling or Ammann-Beenker tiling), these properties (along with a type of discrete scale invariance or self-similarity) follow from the quasicrystal’s underlying orientational symmetry.

In this section we introduce the cut-and project (C&P) scheme for constructing quasicrystals – first the ordinary C&P scheme in Sec. III.1, and then the symmetric C&P (sC&P) scheme in Sec. III.2 – before discussing the symmetries of these quasicrystals in Sec. III.3.

First, let us introduce some terminology: Given a 
d
-dimensional lattice 
Λ
∈
ℝ
d
, and a 
k
-dimensional subspace 
W
⊂
V
, we say that 
W
 is:

• rational if 
W
∩
Λ
 has rank 
ρ
=
k
.
• partially irrational if 
W
∩
Λ
 has rank 
0
<
ρ
<
k
,
• totally irrational if 
W
∩
Λ
 has rank 
0
.
In other words, the subspace 
W
 is totally irrational if it intersects the origin of 
Λ
, but no other points in 
Λ
.

III.1The Cut and Project (“C&P”) Scheme
We first review the non-symmetric cut-and-project (C&P) algorithm. (Note that C&P quasicrystals are also referred to as model sets in the mathematical literature [5]). For more details, see Ch. 7 in [5].

III.1.1Construction
Refer to caption
(a)
Refer to caption
(b)
Figure 5:An illustration of the C&P scheme explained in Sec. III.1. Left panel: constructing the quasicrystal 
Λ
ph
𝐭
,
W
. For each point 
𝐱
∈
Λ
𝐭
, if the “internal” point 
𝐱
in
=
Π
in
​
𝐱
 lies inside the window 
𝒲
, we include the “physical” point 
𝐱
ph
=
Π
ph
​
𝐱
 in the quasicrystal 
Λ
ph
𝐭
,
𝒲
 (see Sec. Sec. III.1.1 for details, included the weighted variant of the C&P scheme). Right panel: The corresponding Fourier transform 
Λ
^
ph
𝐭
,
W
 is produced by a closely analogous C&P scheme: for each point 
𝐩
∈
Λ
∗
 (the dual lattice), the Fourier transform includes a delta function located at the “physical” momentum 
𝐩
ph
=
Π
ph
​
𝐩
, with a coefficient given by 
W
^
​
(
−
𝐩
i
​
n
)
, where 
W
^
 is the Fourier transform of the “top-hat” or “indicator” function in the shape of the window 
𝒲
, which is evaluated at the “internal” momentum 
𝐩
in
=
Π
in
​
𝐩
. As a display convention, one can represent the “height” of the delta function at 
𝐩
ph
 by a circular disk centered at 
𝐩
ph
, with area proportional to the coefficient 
W
^
​
(
−
𝐩
in
)
, as indicated by the red circles in the right panel.
To construct a specific quasicrystal via C&P, we first make three choices:

• Choice 1: a 
d
-dimensional lattice 
Λ
𝐭
 in 
V
=
ℝ
d
.
• Choice 2: a totally irrational subspace 
V
ph
⊂
V
 of dimension 
0
<
d
ph
<
d
, with totally irrational orthogonal complement 
V
in
, so that 
V
=
V
ph
⊕
V
in
. We call 
V
ph
 and 
V
in
 the “physical space” and “internal space,” respectively.
• Choice 3: a subset 
𝒲
 of 
V
in
 (the “window”) or a function 
W
:
V
in
→
ℂ
 (the “weighting function).
It is convenient to let 
Π
ph
 and 
Π
in
 denote the projection operators onto the physical and internal subspaces, respectively (
V
ph
=
Π
ph
​
V
 and 
V
in
=
Π
in
​
V
); so we have 
Π
ph
2
=
Π
ph
, 
Π
in
2
=
Π
in
, 
Π
ph
​
Π
in
=
Π
in
​
Π
ph
=
0
 and 
Π
ph
+
Π
in
=
1
. More explicitly, we can always choose a basis 
{
𝐮
i
}
 for 
V
 that is orthogonal (
⟨
𝐮
i
,
𝐮
j
⟩
=
0
 for 
i
≠
j
) and adapted to the decomposition 
V
=
V
ph
⊕
V
in
:

{
𝐮
1
,
…
,
𝐮
d
ph
⏟
spans
​
V
ph
,
𝐮
d
ph
+
1
,
…
,
𝐮
d
⏟
spans
​
V
in
}
.
(21)
In an arbitrary basis 
{
𝐯
μ
}
, where 
𝐮
i
=
u
i
μ
​
𝐯
μ
, 
Π
ph
 is then

(
Π
ph
)
ν
μ
=
∑
i
=
1
d
ph
u
i
μ
​
u
i
,
ν
u
i
2
.
(22)
In general, we will use the subscripts “ph” and “in” to denote quantities that have been projected onto the physical or internal subspaces, respectively.

Given these three choices, we construct the corresponding quasicrystal using one of the following two schemes (as appropriate):

• The window scheme. If (in Choice 3) we choose the window 
𝒲
⊂
V
in
, then the corresponding quasicrystal 
Λ
ph
𝐭
,
𝒲
 is a subset of 
V
ph
, given by
Λ
ph
𝐭
,
𝒲
=
{
x
ph
|
x
∈
Λ
𝐭
,
x
in
∈
𝒲
}
(23)
In other words, for each lattice point 
𝐱
∈
Λ
𝐭
, if its internal position 
𝐱
in
=
Π
in
​
𝐱
 lies in the window 
𝒲
, we include its physical position 
𝐱
ph
=
Π
ph
​
𝐱
 as a point in the quasicrystal 
Λ
ph
 (see Fig. 5(a)).
• The weighting scheme. If we instead choose the weighting function 
W
:
V
in
→
ℂ
, the corresponding quasicrystal 
Λ
ph
𝐭
,
W
 is a distribution on 
V
ph
 given by
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
=
∑
𝐱
∈
Λ
𝐭
W
​
(
𝐱
in
)
​
δ
​
(
𝐯
ph
−
𝐱
ph
)
.
(24)
In other words, for each lattice point 
𝐱
∈
Λ
𝐭
, we add a delta function at the corresponding physical position 
𝐱
ph
=
Π
ph
​
𝐱
, with an amplitude given by the weighting function 
W
 evaluated at the internal position 
𝐱
in
=
Π
in
​
𝐱
.
The window scheme is essentially the special case of the weighting scheme where the weighting function 
W
 is the “indicator function” for region 
𝒲
:

W
​
(
𝐯
in
)
=
{
1
𝐯
in
∈
𝒲
,
0
𝐯
in
∉
𝒲
.
(25)
In the window scheme, the average number density 
n
¯
ph
 (in 
V
ph
) of points in 
Λ
ph
𝐭
,
𝒲
 equals the average number density 
n
¯
 (in 
V
) of point in 
Λ
, times the volume 
V
𝒲
 (in 
V
in
) of 
𝒲
:

n
¯
ph
=
n
¯
​
V
𝒲
.
(26)
Hence, to obtain a quasicrystal with a finite density of points, we must have a window 
𝒲
 of finite volume.

In the weighting scheme, if the weighting function 
W
 is non-zero over the entirety of 
V
in
, the resulting distribution 
Λ
ph
𝐭
,
W
 will have delta function “peaks” living over a dense set of points in 
V
ph
. In such a situation, it is less useful to talk about the number density of such delta function peaks (which is infinite); but rather, we can think about each unit delta function as the mass density distribution of a unit point mass, and talk about the average mass density of the distribution 
Λ
ph
𝐭
,
W
 as a whole. In particular, the average mass density 
ρ
¯
ph
 (in 
V
ph
) of points in 
Λ
ph
𝐭
,
W
 equals the average mass density 
ρ
¯
 (in 
V
) of point in 
Λ
, times the integral of the weighting function 
W
​
(
v
in
)
 over 
V
in
:

ρ
¯
ph
=
lim
R
→
∞
∫
R
𝑑
𝐯
ph
​
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
∫
R
𝑑
𝐯
ph
(27)
=
ρ
¯
​
∫
𝑑
v
in
​
W
​
(
𝐯
in
)
.
Hence, to obtain a quasicrystal with finite average mass density, the integral of 
W
​
(
𝐯
in
)
 over 
V
in
 must be finite.

III.1.2Diffraction Pattern
Let us now compute the diffraction pattern (Fourier transform) of the quasicrystal 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
.

In our Fourier conventions, a function 
f
​
(
𝐯
)
 and its Fourier transform 
f
^
​
(
𝐤
)
 are related by

f
^
​
(
𝐤
)
=
∫
𝑑
𝐯
​
e
−
2
​
π
​
i
​
⟨
𝐤
,
𝐯
⟩
​
f
​
(
𝐯
)
,
(28a)
f
​
(
𝐯
)
=
∫
𝑑
𝐤
​
e
+
2
​
π
​
i
​
⟨
𝐤
,
𝐯
⟩
​
f
^
​
(
𝐤
)
.
(28b)
The Fourier transform of 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
 is then given by

Λ
^
ph
𝐭
,
W
​
(
𝐤
ph
)
=
∫
𝑑
𝐯
ph
​
e
−
2
​
π
​
i
​
⟨
𝐤
ph
,
𝐯
ph
⟩
​
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
(29a)
=
∑
𝐱
∈
Λ
𝐭
e
−
2
​
π
​
i
​
⟨
𝐤
ph
,
𝐱
ph
⟩
​
W
​
(
𝐱
in
)
(29c)
=
e
−
2
​
π
​
i
​
⟨
𝐤
ph
,
𝐭
⟩
Vol
​
(
V
/
Λ
)
​
∑
𝐩
∈
Λ
∗
e
−
2
​
π
​
i
​
⟨
𝐩
in
,
𝐭
⟩
​
W
^
​
(
−
𝐩
in
)
×
δ
​
(
𝐤
ph
−
𝐩
ph
)
where, in (29c) we have substituted (24) and used the delta function 
δ
​
(
𝐯
ph
−
𝐱
ph
)
 to evaluate the 
𝐯
ph
 integral, and in (29c) we have used the Poisson summation formula 
∑
𝐱
∈
Λ
f
​
(
𝐱
)
=
1
Vol
​
(
V
/
Λ
)
​
∑
𝐩
∈
Λ
∗
f
^
​
(
𝐩
)
 [5] and then simplified using 
d
​
𝐱
=
d
​
𝐱
ph
​
d
​
𝐱
in
 and 
⟨
𝐤
,
𝐱
⟩
=
⟨
𝐤
ph
,
𝐱
ph
⟩
+
⟨
𝐤
in
,
𝐱
in
⟩
.

In other words, (29c) says that 
Λ
^
ph
𝐭
,
W
​
(
𝐤
ph
)
 is a pure-point diffraction spectrum that, apart from the pre-factor 
1
Vol
​
(
V
/
Λ
)
​
e
−
2
​
π
​
i
​
⟨
𝐤
ph
,
𝐭
⟩
, is given by a C&P procedure closely analogous to the one for 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
: for each dual lattice point 
𝐩
∈
Λ
∗
, we add a delta function at the corresponding physical momentum 
𝐩
ph
=
Π
ph
​
𝐩
, with an amplitude determined by the internal momentum 
𝐩
in
 and given, in particular, by 
e
−
2
​
π
​
i
​
⟨
𝐩
in
,
𝐭
⟩
​
W
^
​
(
−
𝐩
in
)
 (see Fig. 5(b)).

III.1.3Self-Dual Quasicrystals
First consider periodic crystals. By the Poisson summation formula, the distribution

γ
​
(
𝐯
)
=
∑
𝐱
∈
Λ
δ
​
(
𝐯
−
𝐱
)
(30)
has Fourier transform

γ
^
​
(
𝐤
)
=
∑
𝐩
∈
Λ
∗
δ
​
(
𝐤
−
𝐩
)
.
(31)
So if the lattice 
Λ
 is self-dual (
Λ
=
Λ
∗
), the distribution 
γ
 is also self-dual in the sense of invariance under Fourier transform (
γ
=
γ
^
). We say that such a distribution 
γ
 is a self-dual crystal.

Analogously, if the C&P quasicrystal 
Λ
ph
𝐭
,
W
 is invariant under Fourier transform (
Λ
ph
𝐭
,
W
=
Λ
^
ph
𝐭
,
W
) we say it is a self-dual quasicrystal. Comparing Eqs. (24) and (29c), we see this happens when the higher dimensional lattice 
Λ
 is self-dual (
Λ
=
Λ
∗
), untranslated (
𝐭
=
0
 or, more generally 
𝐭
∈
Λ
), and the weighting function is invariant under Fourier transform combined with inversion through the origin (
W
​
(
𝐱
)
=
W
^
​
(
−
𝐱
)
).

Note that this linear definition of self-duality is stronger than the quadratic one defined in Section §9.5.2 of [5]: i.e. whereas our linear condition (invariance of the distribution under Fourier transform) implies the quadratic condition (equality of the autocorrelation and the diffraction measure, both of which are quadratic in the weighting function 
W
), the converse is not true (since the quadratic condition discards all phase information).

Refer to caption
Figure 6:The projection of the 4D unit hypercube 
γ
4
 onto the internal space 
V
in
. The convex hull (blue octagon) defines the window 
𝒲
A
​
B
 used to generate the 8-fold-symmetric Ammann Beenker tiling shown in Fig. 7.
Also note that the window scheme, where 
W
 is the indicator function (25) for some compact window 
𝒲
, does not yield a self-dual quasicrystal. In particular, 
W
 is non-vanishing on a compact region in 
V
in
, implying that 
Λ
ph
𝐭
,
W
 has delta functions on a finite-density (non-dense) set of points in 
V
ph
; while 
W
^
 is non-vanishing on a non-compact region of 
V
in
, implying that 
Λ
^
ph
𝐭
,
W
 has delta functions on a dense set of points in 
V
ph
 (i.e. there are delta functions arbitrarily close to any point in 
V
ph
). By contrast, in a self-dual quasicrystal, 
W
 and 
W
^
 are both non-vanishing on a non-compact region of 
V
in
, implying that 
Λ
phys
t
,
W
 and 
Λ
^
phys
t
,
W
 both have delta functions on a dense set of points in 
V
ph
. For illustration, we present examples of both types (the 8-fold symmetric Ammann-Beenker tiling and its self-dual variant) in Sec. III.2.2 and Fig. 7.

 
Refer to caption
(a)
Refer to caption
(b)
Refer to caption
(c)
Figure 7:Illustrating the symmetric cut-and-project (“sC&P”) scheme (Sec. III.2) for Euclidean quasicrystals with 8-fold orientational symmetry. Left: a patch of the Ammann-Beenker tiling, obtained via sC&P as explained in Sec. III.2.2. Middle: a corresponding patch of its Fourier transform. Right: the self-dual variant of the Ammann-Beenker quasicrystal (which is the same as its Fourier transform) – see Sec. III.2.3. In the middle and right panels, each circle’s area represents the coefficient of the delta function located at its center; purple (pink) circles indicate positive (negative) amplitudes; and only amplitudes with absolute value 
>
10
−
1.4
 of the central peak’s amplitude are shown (since, if all peaks are included, they densely fill the plane, but most have tiny coefficients). Note that all three patches/panels are 8-fold symmetric; and are "the same patch" (but with different weightings/coefficients assigned to the points in the patch).
III.2The Symmetric C&P (“sC&P”) Scheme
In the general C&P scheme of Sec. III.1, a particular quasicrystal is specified by making three choices. But the most interesting quasicrystals (e.g. the Penrose tiling or the Ammann-Beenker tiling) are produced by a more refined version of this scheme (which we will call the “symmetric cut-and-project” or “sC&P” scheme).

III.2.1Construction
In the sC&P scheme, we again make three choices:

• Choice 1: a 
d
-dimensional lattice 
Λ
𝐭
 in 
V
=
ℝ
d
 with automorphism group 
Aut
​
(
Λ
)
.
• Choice 2: a noncrystallographic subgroup 
G
⊂
Aut
​
(
Λ
)
, and a decomposition 
V
=
V
ph
⊕
V
in
 that is invariant under 
G
: 
Π
ph
=
g
​
Π
ph
​
g
−
1
 (or equivalently 
[
Π
ph
,
g
]
=
0
), 
∀
g
∈
G
.
• Choice 3: a window 
𝒲
⊂
V
in
 or weighting function 
W
:
V
in
→
ℂ
 invariant under 
G
: i.e. 
𝒲
=
g
​
𝒲
 or 
W
​
(
𝐯
in
)
=
W
​
(
g
​
𝐯
in
)
, 
∀
g
∈
G
.
This produces a quasicrystal with orientational symmetry 
G
 (in the sense discussed below, Sec. III.3). Note that the total irrationality of 
V
ph
 and 
V
in
 now follows from the fact that 
G
 is non-crystallographic.

III.2.2Example 1: Ammann-Beenker Tiling
As a first example of this procedure, we construct the 8-fold-symmetric Ammann-Beenker tiling.

Choice 1: As our lattice 
Λ
𝐭
, we choose the standard integer lattice (
Λ
=
ℤ
4
) with no translation (
𝐭
=
𝟎
). 
Aut
​
(
Λ
)
 is the Coxeter group 
B
4
, whose fundamental roots 
r
i
 are the columns of the matrix

B
=
(
 1
−
1
0
0
0
1
−
1
0
0
0
1
−
1
0
0
0
1
)
.
From each 
r
i
 we construct the corresponding reflection matrix 
R
i
 from Eq. (10), and hence the corresponding Coxeter element

C
=
R
1
​
R
2
​
R
3
​
R
4
=
(
0
0
0
−
1
 1
0
0
0
0
 1
0
0
0
0
 1
0
)
.
B
4
 has Coxeter number 
h
=
8
, so 
C
8
=
1
, and 
C
’s eigenvalues are primitive 8th roots of unity; in particular

ζ
8
,
ζ
¯
8
,
ζ
8
′
,
ζ
¯
8
′
,
(32)
where 
ζ
8
=
e
2
​
π
​
i
/
8
=
(
1
+
i
)
/
2
, bar denotes complex conjugation 
i
→
−
i
, and prime denote Galois conjugation 
2
→
−
2
. The corresponding eigenvectors are

𝐯
,
𝐯
¯
,
𝐯
′
,
𝐯
¯
′
.
(33)
Choice 2: For our decomposition 
V
=
V
ph
⊕
V
in
, we choose 
V
ph
=
{
z
​
𝐯
+
z
¯
​
𝐯
¯
,
z
∈
ℂ
}
 (the real subspace spanned by 
𝐯
 and 
𝐯
¯
) and 
V
in
=
{
z
′
​
𝐯
′
+
z
¯
′
​
𝐯
¯
′
,
z
′
∈
ℂ
}
 (the real subspace spanned by 
𝐯
′
 and 
𝐯
¯
′
). This decomposition is preserved by the cyclic subgroup 
ℤ
8
 generated by 
C
 (which acts on both 
V
ph
 and 
V
in
 as the rotational symmetries of a regular octagon) and, more generally, by the non-crystallographic Coxeter group 
I
2
8
 (which acts on both 
V
ph
 and 
V
in
 as the full symmetries of a regular octagon, including both rotations and reflections). Then, from Eq. (22), we obtain the corresponding projectors

Π
ph
=
1
2
​
(
1
2
2
0
−
2
2
2
2
1
2
2
0
0
2
2
1
2
2
−
2
2
0
2
2
1
)
​
 and 
​
Π
in
=
Π
ph
′
.
Choice 3: To define the window 
𝒲
, we start with the tesseract 
γ
4
, i.e. the unit hypercube in four dimensions (centered at the origin) whose vertices are all 16 combinations of 
(
±
1
2
,
±
1
2
,
±
1
2
,
±
1
2
)
. The polytope has 32 edges, 24 faces and 8 three-dimensional cells (or facets). The projection 
Π
in
​
(
γ
4
)
 leads to the regular octagon 
𝒲
 shown in Fig. 6, which is invariant under the non-crystallographic subgroup 
G
=
I
2
8
 from Choice 2.

We show the resulting 8-fold-symmetric (
I
2
8
-symmetric) quasicrystal 
Λ
ph
𝟎
,
𝒲
 (the vertices of the Ammann-Beenker tiling) in Fig. 7 (left panel), and its Fourier transform 
Λ
^
ph
 0
,
W
 in Fig. 7 (centre panel).

III.2.3Example 2: Self-Dual Variant
Alternatively, we can replace our previous Choice 3 by:

Choice 3’: For the weighting function, we now choose

W
​
(
𝐯
in
)
=
exp
​
(
−
π
​
v
in
2
)
.
(34)
Since this satisfies 
W
​
(
𝐯
in
)
=
W
^
​
(
−
𝐯
in
)
, and we have also chosen a self-dual lattice 
Λ
=
ℤ
4
=
Λ
∗
 with no translation (
𝐭
=
0
), the resulting quasicrystal is self-dual (identical to its Fourier transform). This self-dual 8-fold-symmetric quasicrystal (the natural self-dual variant of the Ammann-Beenker quasicrystal) is given (for the first time, we believe) in Fig. 7 (right panel).

III.3Symmetries of Quasicrystals
In this section, we discuss the symmetries and transformations that naturally act on our quasicrystals.

III.3.1The torus parametrization
In Sec. III.1.1, we explained that the C&P quasicrystal 
Λ
ph
𝐭
,
W
 is determined by three choices: the lattice 
Λ
𝐭
, the decomposition 
V
=
V
ph
⊕
V
in
 (i.e. the projector 
Π
ph
), and the window 
𝒲
 (or weighting function 
W
).

Let us describe three important relationships between quasicrsytals described by different values of the paramter 
𝐭
:

• Torus parameterization [6]. First note that if we shift 
𝐭
→
𝐭
′
=
𝐭
+
𝝀
, with 
𝝀
∈
Λ
, the two quasicrystals are identical:
Λ
ph
𝐭
+
𝝀
,
W
​
(
𝐯
ph
)
=
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
(
for
​
𝝀
∈
Λ
)
.
(35)
So two parameters 
𝐭
′
 and 
𝐭
 that differ by an element 
𝝀
∈
Λ
 are equivalent, and hence the inequivalent values of 
𝐭
 form the 
d
-dimensional torus 
T
d
=
V
/
Λ
.
• Translational equivalence. Next note that if we shift 
𝐭
→
𝐭
′
=
𝐭
+
Δ
​
𝐭
, with 
Δ
​
𝐭
∈
V
ph
, the two quasicrystals are equivalent up to translation:
Λ
ph
𝐭
+
Δ
​
𝐭
,
W
​
(
𝐯
ph
)
=
Λ
ph
𝐭
,
W
​
(
𝐯
ph
+
Δ
​
𝐭
)
(
for
​
Δ
​
𝐭
∈
V
ph
)
.
(36)
• Local indistinguishability. Two quasicrystals 
Λ
ph
t
,
W
 with same 
Λ
 and 
𝒲
 (or 
W
), but different 
𝐭
 are locally indistinguishable [8, 5]5
5The term “locally indistinguishable” used here is synonymous with the earlier term “locally isomorphic” introduced in [47].
 Informally, this means that any finite patch found somewhere in one quasicrystal can also be found somewhere in the other.
More precisely, in the window scheme, it means that, for any finite region 
R
⊂
V
ph
, 
∃
 a region 
R
′
⊂
V
ph
 (a translation of 
R
) such that 
Λ
ph
𝐭
′
,
𝒲
 in region 
R
′
 is identical to 
Λ
ph
𝐭
,
𝒲
 in region 
R
; or, in other words, 
∃
 a vector 
Δ
​
𝐯
ph
∈
V
ph
 such that 
V
ph
𝐭
,
W
​
(
𝐯
ph
)
=
V
ph
𝐭
′
,
W
​
(
𝐯
ph
+
Δ
​
𝐯
ph
)
, for 
𝐯
ph
∈
R
.

And in the weighting scheme, it means that, for any finite region 
R
⊂
V
ph
, 
∃
 a vector 
Δ
​
𝐯
ph
∈
V
ph
 s.t. 
V
ph
𝐭
,
W
​
(
𝐯
ph
)
 and 
V
ph
𝐭
′
,
W
​
(
𝐯
ph
+
Δ
​
𝐯
ph
)
 are arbitrarily close (as distributions) for 
𝐯
ph
∈
R
.

Quasicrystals 
Λ
ph
t
,
W
 with the same 
Λ
 and 
𝒲
 (or 
W
), but different 
t
, are in the same local isomorphism class, and the quasicrystals in this equivalence class are in one-to-one correspondence with the points on the torus 
𝐭
∈
T
d
=
V
/
Λ
.

Note that, for the same 
Λ
 and 
𝒲
 (or 
W
), but different translation parameters 
𝐭
 and 
𝐭
′
, where 
𝐭
′
 cannot be written as 
𝐭
+
Δ
​
𝐭
+
𝝀
 (with 
Δ
​
𝐭
∈
V
ph
 and 
𝝀
∈
Λ
), the two quasicrystals 
Λ
ph
𝐭
,
W
 and 
Λ
ph
𝐭
′
,
W
 are not equal up to translation: so they are locally isomorphic but globally distinct. The local isomorophism class contains an uncountable infinity of locally isomorophic yet globally distinct quasicrystals.

III.3.2(Quasi)translational invariance
Since 
V
ph
 is totally irrational relative to 
Λ
 (i.e. 
V
ph
 does not intersect any points in 
Λ
, besides the origin), the resulting C&P pattern is aperiodic: i.e. it has no non-zero vector 
Δ
​
𝐯
ph
∈
V
ph
 s.t. 
Λ
ph
t
,
W
​
(
𝐯
ph
)
=
Λ
ph
t
,
W
​
(
𝐯
ph
+
Δ
​
𝐯
ph
)
.

However, although 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
 has no exact translational invariance, it still has a kind of quasi-translational invariance.

This means that, for any region 
R
⊂
V
ph
, 
∃
 a non-zero vector 
Δ
​
𝐯
ph
∈
V
ph
 s.t. 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
 and 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
+
Δ
​
𝐯
ph
)
 are equal (in the window scheme) or are arbitrarily close as distributions (in the weighting scheme) for 
𝐯
ph
∈
R
.

III.3.3(Quasi)orientational invariance
In the sCNP scheme (where the lattice 
Λ
 has automorphism group 
Aut
​
(
Λ
)
, while the projector 
Π
ph
 and the weighting function 
W
 are both invariant under a subgroup 
G
⊂
Aut
​
(
Λ
)
): for 
𝐭
=
𝟎
, the resulting quasicrystal 
Λ
ph
𝟎
,
W
 also has exact orientational invariance under 
G
:

Λ
ph
𝟎
,
W
​
(
𝐯
ph
)
=
Λ
ph
𝟎
,
W
​
(
g
​
𝐯
ph
)
,
∀
g
∈
G
.
(37)
For 
𝐭
≠
0
, 
Λ
ph
𝐭
,
W
 may no longer have exact 
G
-invariance; but (since it is locally indistinguishable from 
Λ
ph
𝟎
,
W
) it still has a type of quasi-orientational invariance (or quasi 
G
 invariance).

That is, for any region 
R
⊂
V
ph
 and any 
g
∈
G
, 
∃
 a vector 
Δ
​
𝐯
ph
∈
V
ph
 s.t. 
Λ
ph
𝐭
,
W
​
(
𝐯
ph
)
 and 
Λ
ph
𝐭
,
W
​
(
g
​
𝐯
ph
+
Δ
​
𝐯
ph
)
 are equal (in the window scheme) or are arbitrarily close as distributions (in the weighting scheme) for 
𝐯
ph
∈
R
.

III.3.4(Quasi)Scale invariance
Quasicrystals can have a type of discrete scale invariance that periodic crystals lack.

In particular, such symmetry arises in the following context. In the sC&P scheme, we consider the non-crystallographic subgroup 
G
⊂
Aut
​
(
Λ
)
 that preserves both the splitting 
V
=
V
ph
⊕
V
in
 (i.e. 
[
g
,
Π
ph
]
=
0
) and the window 
𝒲
=
g
​
𝒲
 or weighting function 
W
​
(
𝐯
in
)
=
W
​
(
g
​
𝐯
in
)
,
∀
g
∈
G
. But there is also a larger subgroup 
G
~

G
⊂
G
~
⊂
Aut
​
(
Λ
)
(38)
whose elements 
g
~
∈
G
~
 still preserve the splitting 
V
=
V
ph
⊕
V
in
; but they do not (necessarily) preserve the window (
g
~
​
𝒲
≠
𝒲
) or weighting function (
W
​
(
g
~
​
𝐯
in
)
≠
W
​
(
𝐯
in
)
); and instead the group 
G
~
 also includes elements 
g
~
 that act to rescale the physical and internal subspaces

g
~
​
𝐯
ph
=
λ
ph
​
𝐯
ph
(
𝐯
ph
∈
V
ph
)
(39a)
g
~
​
𝐯
in
=
λ
in
​
𝐯
in
(
𝐯
in
∈
V
in
)
.
(39b)
Since 
g
~
∈
Aut
​
(
Λ
)
⊂
O
​
(
V
)
 has determinant 
±
1
, the numbers 
λ
ph
 and 
λ
in
 satisfy 
λ
ph
d
ph
​
λ
in
d
in
=
±
1
 with 
d
ph
+
d
in
=
d
.

The special numbers 
λ
ph
 are called the scale factors associated to the sC&P scheme. These scale factors may, in turn, be written as 
λ
ph
=
±
ε
1
m
1
​
…
​
ε
r
m
r
, in terms of a finite list of 
r
 fundamental scale factors 
{
ε
1
,
…
,
ε
r
}
 (
ε
i
>
1
) raised to integer powers (
m
i
∈
ℤ
); and these fundamental scale factors are, in turn, the fundamental units of an algebraic number field 
K
′
 associated with the non-crystallographic group 
G
 (see Appendix B for more details). For example, for the 2D Ammann-Beenker tiling, there is a single fundamental scale factor – the silver ratio 
1
+
2
; and for the 2D Penrose tiling, or the 4D Elser-Sloane quasicrystal, there is again a single fundamental scale factor – the golden ratio 
(
1
+
5
)
/
2
.

Such transformations may lead to two types of scale invariance – local scale invariance (associated with the window scheme) and global scale invariance (associated with the weighting scheme). We introduce these in turn.

III.3.5Local scale invariance
Informally, local scale invariance (also known as local inflation/deflation symmetry – LIDS [5]) refers to the inflation/deflation phenomenon exhibited by self-similar aperiodic tilings like the Penrose tiling or Ammann-Beenker (AB) tiling. Using the AB tiling for illustration, we define an inflation rule, where we cut each large (purple) rhombus or square into a certain fixed pattern of smaller (pink) rhombi and squares, as shown in Fig. 8.6
6The inflation rules for the Penrose tiling are shown in Fig. 1.
 By cutting up all the tiles of any AB tiling (the “parent” AB tiling) in this way and rescaling it by the “silver ratio” 
1
+
2
, we obtain another legal AB tiling (the “offspring” AB tiling). This inflation process may be iterated arbitrarily many times.

We can also consider the inverse process, deflation, in which we glue the tiles of an offspring AB tiling into “supertiles,” again according to the pattern in Fig. 8, to recover the parent AB tiling from which it descended. In a legal AB tiling, there is a unique way to group all the tiles into supertiles in this way, so one can unambiguously determine the parent AB tiling from its offspring, and this deflation process may also be iterated indefinitely.

To introduce local scale invariance more abstractly, we first review another idea: local equivalence.

Refer to caption
Figure 8:A patch of the Ammann-Beenker tiling in purple, underlaid by its inflation in pink.
• Local equivalence. Two patterns 
P
 and 
P
′
 (which could be tilings, quasicrystals…) are locally equivalent – also called mutually locally derivable (MLD) [5] – if 
P
 can be obtained from 
P
′
 in a unique way by local rules, and vice versa, such that any symmetry of 
P
′
 is also a symmetry of 
P
, and vice versa.
For example (see Fig. 8): the Ammann-Beenker tiling (in purple) is locally equivalent to its “inflation” (in pink) [5].

• Local scale invariance. A pattern 
P
 has local scale invariance – also called local inflation/deflation symmetry (LIDS) [5] – with inflation factor 
λ
>
1
 if it is both locally equivalent to another pattern 
P
′
, and locally indistinguishable from 
λ
​
P
′
 (where 
λ
​
P
′
 means the pattern 
P
′
, expanded by the factor 
λ
). The pattern 
λ
​
P
′
 is the inflation of 
P
, and the local rule for obtaining 
P
′
 from 
P
 is the corresponding inflation rule. Or, viewed in the reverse direction, 
P
 is called the deflation of 
λ
​
P
′
, and the local rule for obtaining 
P
 from 
P
′
 is the corresponding deflation rule.
For example (see Fig. 8): the Ammann-Beenker tiling (in purple) is not only locally equivalent to its inflation (in pink), it is also locally indistinguishable from its inflation (after rescaling the pink tiling by the appropriate scale factor, 
1
+
2
). Hence it has local scale invariance.

Note that a periodic pattern cannot have local scale invariance with 
λ
>
1
. Equivalently, the contrapositive: a pattern with local scale symmetry with 
λ
>
1
 cannot be periodic. Proof: if the two crystalline patterns 
P
 and 
P
′
 are locally equivalent, they have the same fundamental domain; but then 
P
 and 
λ
​
P
′
 do not have the same fundamental domain, so are not locally indistinguishable.

To apply this to sC&P , consider two patterns, 
P
=
Λ
ph
𝐭
,
𝒲
​
(
𝐯
ph
)
 and 
P
′
=
Λ
ph
t
,
𝒲
~
​
(
𝐯
ph
)
, with 
𝒲
~
=
λ
in
​
𝒲
.

On the one hand, using Eqs. (23, 39) and the fact that 
g
~
∈
Aut
​
(
Λ
)
, it follows that

Λ
ph
𝐭
,
𝒲
~
=
λ
ph
​
Λ
ph
𝐭
~
,
𝒲
(40)
where

𝐭
~
=
𝐭
ph
λ
ph
+
𝐭
in
λ
in
.
(41)
In other words, the quasicrystal 
Λ
ph
𝐭
,
𝒲
 (obtained using the old translation 
𝐭
 and the new window 
𝒲
~
) is the same as the quasicrystal 
λ
ph
​
Λ
ph
𝐭
~
,
𝒲
 (obtained by using the old window 
𝒲
 and the new translation 
𝐭
, and then rescaling the resulting quasicrystal by 
λ
ph
). And this, in turn is locally isomorphic to the quasicrystal 
λ
ph
​
Λ
ph
𝐭
,
W
 (by replacement 
t
~
→
t
). Hence, 
P
 is locally isomorphic to 
λ
ph
​
P
′
.

On the other hand, in the window scheme, two such quasicrystals, obtained using the same 
Λ
, 
𝐭
, and 
Π
ph
, but two different windows 
𝒲
 and 
𝒲
~
, will be locally equivalent if and only if the set 
𝒲
~
 may be expressed as a finite number of unions and intersections of (translated copies of) 
𝒲
, and vice versa [7, 5]. So, iff this condition is satisfied, 
P
 is also locally equivalent to 
P
′
, and hence the quasicrystal 
Λ
ph
𝐭
,
W
 has local scale invariance.

For example, in the AB tiling, the original window 
𝒲
 is a regular octagon, while the rescaled window 
𝒲
~
 is a smaller regular octagon (scaled down by the factor 
1
+
2
). Since each of these shapes may be construct from a finite numer of unions and intersections of the other shape, it follows that the AB tiling has local scale invariance – the inflation/deflation rule illustrated in Fig. 8.

III.3.6Global scale invariance
Whereas local scale invariance is a phenomenon that can occur in the window C&P scheme, global scale invariance is a phenomenon that can occur in the weighting C&P scheme.

First consider the set 
Λ
ph
=
Π
ph
​
Λ
 obtained by projecting all points in 
Λ
 onto the physical subspace 
V
ph
. 
Λ
ph
 forms a dense, but countable set of points in 
V
ph
.

Next choose a pure-power-law weighting function

W
​
(
𝐯
in
)
∝
v
in
−
(
d
in
+
k
)
.
(42)
where 
v
in
=
|
𝐯
in
|
 is the magnitude of 
𝐯
i
​
n
, 
d
in
=
d
−
d
ph
 is the dimension of the internal space, and 
k
>
0
. Since 
W
 is non-zero everywhere in 
V
in
, the resulting quasicrystal 
Λ
ph
𝟎
,
W
 has a dense set of delta function peaks – one living over each point in 
Λ
ph
.

From Eq. (24), it follows that this quasicrystal has the following symmetry

Λ
ph
𝟎
,
W
​
(
𝐯
ph
)
=
λ
in
k
​
Λ
ph
𝟎
,
W
​
(
λ
ph
​
𝐯
ph
)
,
(43)
where we have used 
g
~
∈
Aut
​
(
Λ
)
⇒
λ
ph
d
ph
​
λ
in
d
in
=
1
.

In other words, Eq. (43) says that, as we rescale the physical space 
V
ph
→
λ
ph
​
V
ph
, the underlying dense subset 
Λ
ph
⊂
V
ph
 is mapped to itself, one-to-one; and, moreover, as we map any point 
x
ph
∈
Λ
ph
 to the new point 
x
ph
′
=
λ
ph
​
x
ph
∈
Λ
ph
, we find that the delta function peak living at the original point 
x
ph
 was higher (by a factor of 
λ
in
k
) than the delta function peak living at the new point 
x
ph
′
. We say such a quasicrystal has exact global scale invariance with weight 
k
.

So far we have focused on the case 
𝐭
=
0
, since it yields exact global scale invariance. But it is also singular since the delta function peaked at the origin (
𝐯
ph
=
0
) is multiplied by an infinite coefficient 
W
​
(
0
)
=
∞
.

If we shift from this singular (
𝐭
=
0
) case to a generic case – i.e. a value of 
𝐭
 that cannot be written as 
λ
+
𝐭
ph
 (with 
λ
∈
Λ
 and 
𝐭
ph
∈
V
ph
) – we obtain a new quasicrystal 
Λ
ph
𝐭
,
W
 that is non-singular: it does not contain any delta functions multiplied by infinite coefficients, and the mass contained in any finite region is finite.

Moreover, the non-singular quasicrystal 
Λ
ph
𝐭
,
W
 is almost locally indistinguishable from 
Λ
ph
𝟎
,
W
. By this we mean that, for any finite region 
R
 in 
V
ph
, we can find another finite region 
R
′
 in 
V
ph
 such that 
Λ
ph
𝐭
,
W
 in region 
R
 is arbitrarily close (as a measure) to 
Λ
ph
𝟎
,
W
 in 
R
′
; and, in the other direction, for any finite region 
R
 in 
V
ph
 that does not include the origin, we can find another finite region 
R
′
 in 
V
ph
 such that 
Λ
ph
𝟎
,
W
 in 
R
 is arbitrarily close (as a measure) to 
Λ
ph
𝐭
,
W
 in 
R
′
. We say that generic non-singular quasicrystal 
Λ
ph
𝐭
,
W
 has global quasi-scale invariance.

IVSpacetime Quasicrystals: Formalism, Examples
Having laid the groundwork in the previous sections, the extension to spacetime quasicrystals is now rather straightforward, and we can focus on the key novel features, and giving the first examples of such quasicrystals.

IV.1Mathematical Preliminaries
IV.1.1Lorentzian Lattices
In Sec. II.1, we introduced lattices living in Euclidean space 
V
=
ℝ
d
. To generalize the discussion, we now replace 
ℝ
d
 (with 
d
 spatial dimensions) to 
ℝ
(
s
,
t
)
 (with 
s
 spatial and 
t
 temporal dimensions). In other words, we replace the positive-definite inner product 
⟨
𝐯
,
𝐰
⟩
=
v
α
​
δ
α
​
β
​
w
β
 on 
ℝ
d
 by the non-degenerate but indefinite symmetric bilinear form 
⟨
𝐯
,
𝐰
⟩
=
v
α
​
η
α
​
β
​
w
β
 on 
ℝ
(
s
,
t
)
 where, in an orthonormal (Cartesian) basis, 
η
α
​
β
 is

η
α
​
β
=
diag
​
(
−
1
,
…
,
−
1
⏟
t
​
 times
,
+
1
​
…
,
+
1
⏟
s
​
 times 
)
.
(44)
The other definitions in Sec. II.1 remain unchanged.

As before, the even and odd self-dual lattices are of particularly high symmetry and interest. Perhaps surprisingly, the classification of such lattices is much simpler in indefinite spacetimes (i.e. when 
t
,
s
 are both 
≥
1
):

• Odd self-dual lattices: For any indefinite 
V
=
ℝ
(
s
,
t
)
 (with 
s
,
t
 both 
≥
1
), there is a unique odd self-dual lattice (denoted 
I
s
,
t
) which, in an orthonormal (Cartesian) basis, consists of all vectors 
x
∈
ℝ
(
s
,
t
)
 with integer components 
x
μ
:
I
s
,
t
=
{
x
|
x
μ
∈
ℤ
​
(
μ
=
1
,
…
,
s
+
t
)
}
.
(45a)
In the Euclidean case 
(
s
,
t
)
=
(
d
,
0
)
, this would be the usual (hyper)cubic lattice.
• Even self-dual lattices: For any indefinite 
V
=
ℝ
(
s
,
t
)
 (with 
s
,
t
 both 
≥
1
) whose signature 
σ
≡
s
−
t
 is also a multiple of 8, we also have a unique even self-dual lattice (denoted 
II
s
,
t
) which, in an orthonormal (Cartesian) basis, consists of all vectors 
x
∈
ℝ
(
s
,
t
)
 with (i) components 
x
μ
 all in 
ℤ
 or all in 
ℤ
+
1
2
; and (ii) even inner product with the vector 
n
=
(
1
,
…
,
1
):
II
s
,
t
=
{
x
|
𝑎𝑙𝑙
x
μ
∈
ℤ
or
𝑎𝑙𝑙
x
μ
∈
ℤ
+
1
2
;
(45b)
and
⟨
n
,
x
⟩
∈
2
ℤ
for
n
=
(
1
,
…
,
1
)
}
.
Note that in the Euclidean case 
(
s
,
t
)
=
(
8
,
0
)
 this also describes the usual 
E
8
 lattice.
When 
V
=
R
s
,
1
 (with a single time direction) we say spacetime is Lorentzian, and 
Λ
 is a Lorentzian lattice. We focus on this case for the rest of this paper.

IV.1.2Symmetries of Lorentzian Lattices
Refer to caption
Figure 9:The Coxeter-Dynkin diagrams describing the reflective symmetries of the odd and even self-dual lattices 
I
s
,
1
 for 
3
≤
s
+
1
≤
10
. The corresponding fundamental roots are given in Table 1.
Vinberg’s results. For a Lorentzian lattice 
Λ
, the reflection subgroup of 
Aut
​
(
Λ
)
 is a hyperbolic Coxeter group. In dimension 
s
+
1
≥
3
, the odd and even self-dual Lorentzian lattices 
I
s
,
1
 and (for 
s
−
1
=
0
 mod 8) 
II
s
,
1
 have infinite automorphism groups, with infinite reflection subgroups (which are hyperbolic Coxeter groups). Vinberg, and Vinberg and Kaplinskaja [66, 67, 68, 44] studied the symmetries of these lattices and: (i) showed that they were reflective iff 
s
+
1
≤
20
; and (ii) in these reflective cases, determined the Coxeter diagrams of the reflection subgroups (using an algorithm now known as “Vinberg’s algorithm”). Their results for the odd self-dual lattices 
I
s
,
1
 are shown in Fig. 9 for dimensions 
3
≤
s
+
1
≤
10
, and in Appendix A for dimensions 
11
≤
s
+
1
≤
20
. Their results for the even self-dual lattices 
II
s
,
1
 (i.e. 
II
9
,
1
 and 
II
17
,
1
) are given in Fig. 10.7
7Subsequently, Conway succeeded in also working out the automorphism group of the even self-dual lattice 
II
25
,
1
 and its reflection subgroup: in this case, even the number of fundamental roots is infinite and, in fact, the fundamental roots are a copy of the remarkable 24-dimensional Leech lattice [18].

Refer to caption
Figure 10:The Coxeter-Dynkin diagrams describing the reflection groups of the even self-dual lattices 
II
9
,
1
 and 
II
17
,
1
. In Cartesian coordinates, and numbered as in the figure, the fundamental roots for 
II
9
,
1
 are: 
i
:
(
0
|
0
i
,
+
1
,
−
1
,
0
7
−
i
)
 for 
0
≤
i
≤
7
; 
8
:
(
0
|
−
1
2
,
0
7
)
, 
9
:
(
1
2
|
(
1
2
)
9
)
. And the fundamental roots for 
II
17
,
1
 are: 
i
:
(
0
|
0
i
,
+
1
,
−
1
,
0
15
−
i
)
 for 
0
≤
i
≤
15
, 
16
:
(
0
|
−
1
2
,
0
15
)
, 
17
:
(
3
2
|
−
1
2
,
(
1
2
)
16
)
, 
18
:
(
1
|
0
14
,
1
3
)
.
Generalized Graphical Notation. To describe hyperbolic Coxeter groups, we must slightly generalize the graphical notation for Coxeter diagrams introduced Sec. II.2. As before, for two generators 
R
i
 and 
R
j
 with Coxeter exponent 
m
i
​
j
, the corresponding vertices 
i
 and 
j
 in the Coxeter graph are connected by an edge labelled by the integer 
m
i
​
j
 (and, as before, we use the short hand that, for an edge with 
m
i
​
j
=
2
, 
3
, 
4
 or 
6
, we draw no edge, a single edge, a double edge, or a triple edge, respectively). Geometrically, the two corresponding roots 
𝐫
i
 and 
𝐫
j
 have inner product 
⟨
𝐫
i
,
𝐫
j
⟩
(
r
i
2
​
r
j
2
)
1
/
2
=
−
cos
​
(
π
/
m
i
​
j
)
, corresponding to two 
s
-dimensional mirrors in 
ℝ
s
,
1
 intersecting at angle 
π
/
m
i
​
j
 and hence – from restricting to the intersection of these mirrors with the upper unit hyperboloid 
H
s
 in 
ℝ
s
,
1
 – two 
(
s
−
1
)
-dimensional hyperbolic mirrors in 
s
-dimensional hyperbolic space 
H
s
 (also intersecting at angle 
π
/
m
i
​
j
). For hyperbolic Coxeter groups, though, two more possibilities appear for the exponents 
m
i
​
j
. First, two roots can define mirrors that meet only asymptotically at infinity in the hyperbolic plane, corresponding to the Coxeter exponent 
m
i
​
j
=
∞
. To reflect the fact that their mirrors meet only asymptotically, we connect such nodes with a dotted line (instead of Vinberg’s notation which is to use a thick line). Second, two roots can define mirrors that do not intersect at all (even at infinity) in the hyperbolic plane. Such pairs of roots start to appear in 
ℝ
s
,
1
 with 
s
≥
18
, and we connect them with a dashed line (following Vinberg – see e.g. [68]).

Remarks. Let us add a few remarks about the symmetries of the self-dual lattices:

• For 
I
s
,
1
, the first 
s
 fundamental roots form a sub-diagram of (sphereical/finite) type 
B
s
, which corresponds to the fact that the odd Lorentzian lattices 
I
s
,
1
 are the Lorentzian analogues of the 
B
s
 Euclidean root lattice (
ℤ
s
).
• In dimension 
s
+
1
≤
10
, the lattices 
I
s
,
1
 or 
II
s
,
1
 have 
n
=
s
+
1
 fundamental roots; these fundamental roots are a (linearly-independent) basis for the lattice (or the Minkowski space 
ℝ
s
,
1
 in which it is embedded); and the fundamental domain of the corresponding hyperbolic Coxeter group is a simplex in hyperbolic space 
H
s
 (so these are among the complete list of such hyperbolic Coxeter groups given in Figs. 2&3 of Sec. 6.9 in [40]).
• By contrast, in dimension 
s
+
1
>
10
, the lattices 
I
s
,
1
 or 
II
s
,
1
 have 
n
>
s
+
1
 fundamental roots; so these fundamental roots are over-complete as a basis for the lattice (or the Minkowski space 
ℝ
s
,
1
 in which it is embedded); and the fundamental domain of the corresponding hyperbolic Coxeter group is not a simplex, but rather a shape with more codimension-one faces (bounding mirrors). Note that, for a simplex, any pair of faces intersects in the boundary of the simplex; but for a more complex fundmamental domain, a given pair of mirror faces might only intersect outside the shape (i.e. if the faces are extended beyond the shape), or else not at all (in which case the corresponding dots are connected by a dashed line in the Coxeter diagram).
IV.1.3Hyperbolic Coxeter Eigensystems, Salem Numbers, and Newman-Penrose Frames
Given a hyperbolic Coxeter group with a finite number of fundamental roots 
𝐫
i
, we can take the product (in some order) of all the fundamental 
d
×
d
 reflection matrices 
R
i
 in Minkowski space to obtain a 
d
×
d
 Coxeter element 
C
.

If the group’s Coxeter diagram is bicolorable (i.e. if the vertices in the diagram can be colored red and blue, such that no two vertices of the same color are joined by an edge), then we can define 
C
red
=
∏
i
∈
red
R
i
 as the product of all red fundamental reflections, 
C
blue
=
∏
i
∈
blue
R
i
 as the product of all blue fundamental reflections, and the Coxeter element as 
C
=
C
red
​
C
blue
.

For any hyperbolic Coxeter group whose Coxeter-Dynkin diagram has a finite number of nodes and is bicolorable, the eigensystem of 
C
 has the following properties:

• Eigenvalues: When the dimension is even (
d
=
2
​
k
), the spectrum of a hyperbolic Coxeter element [1] consists of 
k
 pairs of reciprocal eigenvalues:
λ
j
±
=
1
/
λ
j
∓
(
j
=
0
,
…
,
k
−
1
)
.
(46)
The first pair (
λ
0
+
 and 
λ
0
−
)
 are real and positive with
λ
0
+
>
1
,
λ
0
−
<
1
,
(47)
while the remaining 
k
−
1
 pairs are complex-conjugates lying on the unit circle in 
ℂ
λ
j
±
=
e
±
i
​
φ
j
,
(
j
=
1
,
…
,
k
−
1
)
.
If the dimension is odd (
d
=
2
​
k
+
1
) there is also an additional eigenvalue 
λ
2
​
k
+
1
=
−
1
.
The largest eigenvalue 
λ
0
+
 is a Salem number (a real algebraic integer 
s
>
1
 whose conjugate roots all have absolute value no greater than 1, and at least one of which has absolute value exactly 1). Salem numbers and their connections to hyperbolic Coxeter elements are of number-theoretic interest (see e.g. [49, 54]).

In particular, Lehmer’s conjecture is that the smallest real Salem number is Lehmer’s number 
λ
out
≈
1.17628
, which is the largest real eigenvalue of the Coxeter element obtained from the first non-trivial even self-dual Lorentzian lattice 
II
1
,
9
. For more about the Coxeter polynomial for 
II
9
,
1
 (Lehmer’s polynomial), see [35].

• Eigenbasis: When the dimension is even (
d
=
2
​
k
), the corresponding eigenvectors are a pair of real vectors 
{
𝐯
0
+
,
𝐯
0
−
}
 and 
k
−
1
 pairs of complex-conjugate vectors 
{
𝐯
j
+
,
𝐯
j
−
}
 with 
𝐯
j
−
=
(
𝐯
j
+
)
∗
 
(
j
=
1
,
…
,
k
−
1
)
; and when the dimension is odd (
d
=
2
​
k
+
1
), there is an additional real (in fact, rational) eigenvector 
𝐯
2
​
k
+
1
 (corresponding to eigenvalue 
λ
2
​
k
+
1
=
−
1
). (We henceforth restrict attention to the case of even dimension 
d
=
2
​
k
, as all statements have trivial extensions to the odd case.)
Any vector 
𝐰
∈
ℝ
s
,
1
 in Minkowski space may be expressed in this Coxeter eigenbasis as

𝐰
=
α
0
+
​
𝐯
0
+
+
α
0
−
​
𝐯
0
−
+
∑
j
=
1
k
−
1
(
α
j
​
𝐯
j
+
+
α
j
∗
​
𝐯
j
−
)
(48)
where the first two coefficients are real (
α
0
±
∈
ℝ
) while the other coefficients are complex (
α
j
∈
ℂ
).

It is straightforward to show that the Coxeter eigenbasis is a special type of basis called a Newman-Penrose frame [55]; that is, in terms of Minkowksi bilinear form 
⟨
𝐯
|
𝐰
⟩
=
η
μ
​
ν
​
v
μ
​
w
ν
=
v
μ
​
w
μ
, they have the following properties:

– Nullness of each eigenvector
⟨
𝐯
j
±
,
𝐯
j
±
⟩
=
0
(
j
=
0
,
…
,
k
−
1
)
,
– Normalization of each eigenvector pair:
⟨
𝐯
0
+
,
𝐯
0
−
⟩
=
−
1
⟨
𝐯
j
+
,
𝐯
j
−
⟩
=
+
1
(
j
=
1
,
…
,
k
−
1
)
,
– Orthogonality of different eigenvector pairs:
⟨
𝐯
j
±
,
𝐯
k
±
⟩
=
⟨
𝐯
j
±
,
𝐯
k
∓
⟩
=
0
(
j
≠
k
)
.
Let 
G
 denote the group generated by 
C
 (which, in the bicolorable case, is a subgroup of the group 
G
′
 generated separately by 
C
red
 and 
C
blue
). Minkowski space 
ℝ
s
,
1
 transforms as a reducible representation of 
G
 (or 
G
′
): we can split it into 
k
 different two-dimensional real irreducible representations (or 
𝟐
’s in particle physics notation) called Coxeter planes. The 
j
th Coxeter plane 
V
j
 is the plane spanned by the two real basis vectors 
𝐮
j
±
=
(
𝐯
j
+
±
𝐯
j
−
)
/
2
. The Coxeter plane 
V
0
 has an induced metric of signature 
(
1
,
1
)
, while the other Coxeter planes 
V
j
 (
j
=
1
,
…
,
k
−
1
) have induced metrics of signature 
(
2
,
0
)
, so we have

V
=
V
0
⊕
V
1
⊕
…
⊕
V
k
−
1
d
=
𝟐
⊕
𝟐
⊕
…
⊕
𝟐
s
,
1
=
(
1
,
1
)
⊕
(
2
,
0
)
⊕
…
⊕
(
2
,
0
)
.
(49)
The Coxeter element 
C
 acts as an irrational rotation on each Coxeter plane: on 
V
0
, it is a rotation by a hyperbolic angle 
ϑ
0
=
cosh
−
1
​
(
λ
0
+
+
λ
0
−
)
/
2
 (i.e. a discrete Lorentz boost); on each of the 
V
j
’s, it is an ordinary (Euclidean) discrete rotation by 
ϑ
j
=
cos
−
1
⁡
(
λ
j
+
+
λ
j
−
)
/
2
. In other words, in the basis 
{
𝐮
0
+
,
𝐮
0
−
,
…
,
𝐮
k
−
1
+
,
𝐮
k
−
1
−
}
, the Coxeter element takes the 2-by-2 block-diagonal form

C
=
[
B
​
(
ϑ
0
)
0
⋯
0
R
​
(
ϑ
1
)
⋮
⋱	
R
​
(
ϑ
k
−
1
)
]
(50)
where

B
​
(
ϑ
0
)
=
(
cosh
⁡
(
ϑ
0
)
sinh
⁡
(
ϑ
0
)
sinh
⁡
(
ϑ
0
)
cosh
⁡
(
ϑ
0
)
)
are the 2-by-2 discrete Lorentz boosts

R
​
(
ϑ
j
)
=
(
cos
⁡
(
ϑ
j
)
−
sin
⁡
(
ϑ
j
)
sin
⁡
(
ϑ
j
)
cos
⁡
(
ϑ
j
)
)
are the 2-by-2 discrete Euclidean rotations.

IV.2Spacetime C&P Scheme
In the previous section, we first introduced the ordinary cut-and-project (“C&P”) scheme, followed by the more refined Symmetric C&P scheme, in which quasiperiodicity, orientational symmetry and discrete scale symmetry (inflation/deflation symmetry) are tightly interconnected. The most interesting quasicrystals are produced by the sC&P scheme. As discussed in Sec. III.2, an sC&P quasicrystal is determined by three choices, so in this section we review these three choices (in blue), and discuss any novelties associated with generalizing each one to the Lorentzian spacetime context.

IV.2.1The Lattice 
Λ
Choice 1: a 
d
-dimensional lattice 
Λ
𝐭
 in 
V
=
ℝ
d
 with automorophism group 
Aut
​
(
Λ
)
.

Now 
Λ
 is a Lorentzian lattice in 
V
=
ℝ
s
,
1
. Whereas 
Aut
​
(
Λ
)
 for a Euclidean lattice was a finite group, 
Aut
​
(
Λ
)
 for a Lorentzian lattice in dimension 
s
+
1
≥
3
 can be an infinite group: in particular,

1. for an odd or even self-dual lattice 
I
s
,
1
 and 
I
​
I
s
,
1
 (see Figs. 9 and 10);
2. for a Lorentzian root lattices, i.e. the integer span of the fundamental roots of any of the crystallographic hyperbolic Coxeter groups enumerated in Secs. 6.7-6.9 and Figs. 2 & 3 of Ref. [40].
IV.2.2The Non-Crystallographic Symmetry
Choice 2: non-crystallographic subgroup 
G
∈
Aut
​
(
Λ
)
, and a decomposition 
V
=
V
ph
⊕
V
in
 that is invariant under 
G
: 
Π
ph
=
g
​
Π
ph
​
g
−
1
 (or, equivalently 
[
Π
ph
,
g
]
=
0
), 
∀
g
∈
G
.

Whereas for Euclidean quasicrystals, the relevant (finite/spherical) non-crystallographic subgroups have all been enumerated (see Fig. 2), for Lorentzian quasicrystals, the relevant (hyperbolic) non-crystallographic subgroups have not been (although the non-crystallographic groups with simplicial fundamental domains have been enumerated in Figs. 2&3 of Sec. 6.9 in [40]). It would be interesting, for each Lorentzian lattice 
Λ
 mentioned above, to determine the non-crystallographic subgroups of 
Aut
​
(
Λ
)
 – we leave this for future work.

In the present paper, we focus for concreteness on a particular non-crystallographic subgroup 
G
∈
Aut
​
(
Λ
)
 which can be constructed for any Lorentzian lattice 
Λ
 listed above: namely, the group 
G
 generated by a Coxeter element 
C
 of 
Λ
 (i.e. the product of the fundamental reflections corresponding to the fundamental roots of 
Λ
).

As explained in Sec. IV.1.3, the action of 
G
 splits 
V
 into 2D subspaces 
V
j
 (
j
=
0
,
…
,
k
−
1
) that transform as 2D irreducible representations of 
G
. To obtain a spacetime quasicrystal, we must take the physical subspace 
V
ph
 to consist of the subspace 
V
0
 which has Lorentzian signature 
(
1
,
1
)
, and some (but not all) of the remaining subspaces 
V
j
 with Euclidean signature 
(
2
,
0
)
.

This amounts to choosing the projector 
Π
ph
 to be

(
Π
ph
)
ν
μ
=
∑
j
=
0
k
ph
<
k
(
(
v
j
+
)
μ
​
(
v
j
−
)
ν
⟨
𝐯
j
+
,
𝐯
j
−
⟩
+
(
v
j
−
)
μ
​
(
v
j
+
)
ν
⟨
𝐯
j
−
,
𝐯
j
+
⟩
)
(51)
This induces a decomposition 
V
=
V
ph
⊕
V
in
 that is invariant under 
G
 and (in the case where the original Coxeter group is bicolorable) also under the larger subgroup 
G
′
 generated by the two separate generators 
C
red
 and 
C
blue
 (which includes 
G
 as a subgroup).

Note that this subgroup 
G
 generated by the Coxeter element (or, in the bicolorable case, the larger group 
G
′
), is the Lorentzian generalization of the group that is used in the Euclidean case to generate well-known quasicrystals like the Ammann-Beenker tiling (starting from 
Λ
=
ℤ
4
) or the Penrose tiling (starting from 
Λ
=
ℤ
5
 or 
Λ
=
A
4
).

But, whereas 
G
 (or 
G
′
) is a finite group in the Euclidean case, it is an infinite group in the Lorentzian case (since the Coxeter number 
h
 is finite for finite/spherical Coxeter groups, but infinite for hyperbolic Coxeter groups). So Lorentzian quasicrystals have infinitely more orientational symmetry than their Euclidean cousins!

IV.2.3The Window
Choice 3: a window 
𝒲
⊂
V
in
 or weighting function 
W
:
V
in
→
ℂ
 invariant under 
G
: i.e. 
𝒲
=
g
​
𝒲
 or 
W
​
(
𝐯
in
)
=
W
​
(
g
​
𝐯
in
)
, 
∀
g
∈
G
.

In the Euclidean case, since the non-crystallographic group 
G
 was a finite group, the window 
𝒲
∈
V
in
 or weighting function 
W
:
V
in
→
ℂ
 only needed to have finite/discrete rotational symmetry. For example, the 8-fold symmetric Ammann-Beenker tiling was produced by an 8-fold symmetric window 
𝒲
 (see Fig. 6).

By contrast, in the Lorentzian case, since the non-crystallographic group 
G
 has infinite order, a symmetric window 
𝒲
 or weighting function must also have a infinite rotational symmetry. This implies that, in each “internal” Coxeter plane 
V
j
 (
k
ph
<
j
≤
k
), the window must be a circularly-symmetric disk of radius 
ρ
j
, or the weighting function must be circularly-symmetric – i.e. a function of the form

W
​
(
r
(
k
ph
+
1
)
ρ
(
k
ph
+
1
)
,
…
,
r
k
ρ
k
)
(52)
where 
r
j
 is the radial coordinate in the 
j
th Coxeter plane 
V
j
 (i.e. the coordinate that measures the distance from the origin in that plane, according to the induced metric).

IV.3Other implications
Let us mention some other novel features of Lorentzian quasicrystals (compared to their Euclidean cousins).

IV.3.1Point Set, But No Tiling
So far have described the sC&P algorithm with symmetric window 
𝒲
 as a way to generate a 
G
-symmetric quasicrystalline point set (for some non-crystallographic group 
G
). But in the Eucliean case (where 
G
 is a finite group), one can often (as in the Penrose tiling, or Ammann-Beenker tiling) regard these points as the endpoints of edges; these edges as the boundaries of faces, etc, so that the 
G
-symmetric point-set is promoted to a 
G
-symmetric tiling or tessellation.

By contrast, in the Lorentzian case, one can’t promote a 
G
-symmetric Lorentzian sC&P point set to a 
G
-symmetric tiling (with a finite number of polygonal tiles). To see this, note that if the 
G
-symmetric tiling contains any tile 
T
, it must also contain the “rotated” tile 
g
​
T
 (
∀
g
∈
G
); but if 
G
 is an infinite group, this will either implies that the tile 
T
 is accompanied by an infinite number of other, differently-oriented tiles; or else, 
T
 must be invariant under a finite-index subgroup of 
G
 (in which case the tile itself is “spherically symmetric”).

IV.3.2No Preferred Window Size
In the Euclidean case, if the window 
𝒲
∈
V
in
 is chosen to have a certain natural size, it uniquely lifts to a cell 
𝒞
∈
V
 whose vertices have rational coordinates in the lattice basis, and whose 
n
-faces project onto 
V
ph
 to give the 
n
-tiles in the quasicrystalline tiling.

Is there a natural size for the spherically-symmetric window 
𝒲
 in the Lorentzian case? The answer appears to be negative: the larger the radius, the denser the projected set 
Λ
phys
​
(
𝖶
)
, but there seems to be no natural or intrinsic way to choose a particular radius as the best one. Relatedly, a spherically-symmetric window does not have a unique lift from 
V
ph
 to 
V
.

IV.3.3No Local Scale Invariance
In Section III.3.4, we explained two notions of scale invariance: local and global. And, in particular, in III.3.5 we explained that a C&P quasicrystal has local scale invariance – also known as “local inflation/deflation symmetry” (LIDS) – if and only if the inflated window 
𝒲
~
 can be obtained via a finite number of unions and intersections of translated copies of the original window 
𝒲
; and vice versa [7, 5]. For a spherically-symmetric window this is impossible (a rescaled ball cannot be expressed as a finite number of unions and intersections of translated copies of the original ball). So a 
G
-symmetric spacetime quasicrystal (with infinite noncrystallographic symmetry group 
G
) cannot have local inflation invariance.

IV.3.4Self-Duality and Global Scale-invariance
So far in Sec. IV.3 we have focused on spacetime sC&P quasicrystals produced via the window scheme; and we have seen that (in the spacetime context) there is no 
G
-invariant tiling associated with the resulting quasicrystalline point set, no preferred size of the window 
𝒲
 (and hence no preferred density of the point set), and no local inflation-deflation symmetry.

Let us turn to consider spacetime sC&P quasicrystals produced via the weighting scheme:

• If we take the weighting function 
W
 to be a Gaussian, there is a preferred width of the Gaussian – namely the width that makes the quasicrystal self-dual, just as explained in Sec. III.1.3.
• If we take the weighting function 
W
 to be a power law, we obtain a quasicrystal with global scale invariance, just as explained in Sec. III.3.6.
• In particular, if we take the particular case of a trivial power law, 
W
​
(
𝐯
in
)
=
1
, so we project each point in the lattice 
Λ
 with equal weight, we effectively obtain the dense point set 
Λ
ph
=
Π
ph
​
Λ
. This does indeed have global scale invariance: when this dense set is rescaled by certain special numbers, it is precisely mapped to itself, one-to-one. These special numbers are the real units of the algebraic number field associated with the eigenvalues of the Coxeter element.
Given all of these observations, we see that in the spacetime context, the weighting scheme is more natural than the window scheme; and the self-dual or globally-scale-invariant quasicrystals produced by the weighting scheme are most natural of all.

IV.4Examples of spacetime quasicrystals
In this section, we finally apply the machinery developed so far to construct the first examples of quasicrystals in Lorentzian spacetime.

IV.4.1Example 1: 
(
1
+
1
)
-dimensional quasicrystals from 
I
3
,
1
For simplicity, we will start with a low dimensional example: a 
(
1
+
1
)
 dimensional quasicrystal, obtained from the lattice 
I
3
,
1
. (Actually, we construct three variants of this quasicrystal: windowed, self-dual, and scale-invariant of weight one.) This low dimensional example has the advantage that we can display the resulting quasicrystals explicitly (see Fig. 11).

The Coxeter diagram for 
I
3
,
1
 is shown in Fig. 9, and the corresponding Schläfli matrix reads

S
=
(
2
−
1
0
0
−
1
2
−
2
0
0
−
2
2
−
2
0
0
−
2
2
)
.
Expressed in an orthonormal basis (Cartesian coordinates), the fundamental roots (from Table 1) are:

𝐫
1
=
(
0
,
−
1
,
1
,
0
)
,
𝐫
2
=
(
0
,
0
,
−
1
,
1
)
,
𝐫
3
=
(
0
,
0
,
0
,
−
1
)
,
𝐫
4
=
(
1
,
1
,
1
,
1
)
.
.
and the Coxeter element 
C
=
R
1
​
R
2
​
R
3
​
R
4
 is

C
=
(
2
−
1
−
1
−
1
−
1
1
1
0
1
0
−
1
−
1
1
−
1
0
−
1
)
.
Its eigenvalues (rounded to 5 digits) are

{
λ
0
±
=
1
+
17
4
±
1
2
​
17
+
1
2
≈
(
2.08102
)
±
1
,
λ
1
±
=
1
−
17
4
±
i
2
17
−
1
2
≈
−
0.78078
±
0.62481
i
}
and the corresponding projection operators are

(
Π
ph
)
ν
μ
=
(
v
0
+
)
μ
​
(
v
0
−
)
ν
⟨
𝐯
0
+
,
𝐯
0
−
⟩
+
(
v
0
−
)
μ
​
(
v
0
+
)
ν
⟨
𝐯
0
−
,
𝐯
0
+
⟩
=
+
1
17
​
(
7
+
17
2
0
−
2
−
2
0
3
+
17
2
1
−
1
2
1
−
5
+
17
2
−
1
2
−
1
−
1
−
5
+
17
2
)
,
(
Π
in
)
ν
μ
=
(
v
1
+
)
μ
​
(
v
1
−
)
ν
⟨
𝐯
1
+
,
𝐯
1
−
⟩
+
(
v
1
−
)
μ
​
(
v
1
+
)
ν
⟨
𝐯
1
−
,
𝐯
1
+
⟩
=
δ
ν
μ
−
(
Π
ph
)
ν
μ
=
−
1
17
​
(
7
−
17
2
0
−
2
−
2
0
3
−
17
2
1
−
1
2
1
−
5
−
17
2
−
1
2
−
1
−
1
−
5
−
17
2
)
.
Now, in Fig. 11 we illustrate the resulting quasicrystal that results from several natural choices of the weighting function (or window): first, the self-dual quasicrystal obtained by choosing a Gaussian weighting function 
W
​
(
𝐯
in
)
 with the self-dual width, i.e. 
W
​
(
𝐯
in
)
∝
exp
​
(
−
π
​
v
in
2
)
 with 
v
in
2
≡
⟨
𝐫
in
,
𝐫
in
⟩
 (left panel), the quasicrystal obtained by taking a circular-disk-shaped window 
𝒲
 with radius 
3
​
σ
 (middle panel) where 
σ
=
(
2
​
π
)
−
1
/
2
 is the standard deviation of the self-dual Gaussian, and the globally-scale-invariant quasicrystal of weight 
w
=
1.01
 obtained by taking a weighting function 
W
​
(
𝐯
in
)
∝
v
in
−
(
2
+
1.01
)
.

 
Refer to caption
(a)
Refer to caption
(b)
Refer to caption
(c)
Refer to caption
(d)
Figure 11:Four variants of the 
(
1
+
1
)
D spacetime quasicrystal constructed from the odd self-dual lattice 
I
3
,
1
 in Sec. IV.4.1. Upper left: A patch of the self-dual variant of the quasicrystal (i.e. based on the Gaussian weighting function 
W
​
(
𝐯
in
)
∝
exp
​
(
−
π
​
v
i
​
n
2
)
 with 
v
in
2
≡
⟨
𝐯
in
,
𝐯
in
⟩
). Upper right: The same patch in the variant based on a circular window of radius 
3
​
σ
, where 
σ
=
(
2
​
π
)
−
1
/
2
 is the standard deviation of the self-dual Gaussian weighting function. Lower left: The same patch in a variant of the quasicrystal which is scale-invariant with weight 
k
=
1.01
 (so constructed using weighting function 
W
​
(
𝐯
in
)
∝
v
i
​
n
−
(
2
+
1.01
)
). Lower right: The same patch in a variant of the quasicrystal which is scale-invariant with weight 
k
=
0.25
 (so constructed using weighting function 
W
​
(
𝐯
in
)
∝
v
i
​
n
−
(
2
+
0.25
)
). In both lower panels, a singular central peak has been removed from the origin (this singular peak would be absent if we use any shifted lattice 
Λ
𝐭
 with 
𝐭
∉
Λ
. Both of the power laws (characterized by 
k
=
1.01
 and 
k
=
0.25
) fall steeply enough to give a finite mass in a finite region; but only the first (
k
=
1.01
) satisfies the criterion for yielding a translation-bounded complex measure (see Lemma 9.5 in [5]). Note the upper left panel only includes peaks with amplitude 
>
10
−
3
, while the lower left and right panels only include peaks with amplitude 
>
10
−
6
 (since, in these three panels, if all peaks are included, they densely fill the plane, though most have negligibly tiny coefficients).
IV.4.2Example 2: 
(
3
+
1
)
-dimensional quasicrystals from 
II
9
,
1
Now we turn to a higher-dimensional example that will discuss in the following section when we speculate about its possible physical interest.

As our lattice 
Λ
, we now choose the remarkable 10-dimensional lattice 
II
9
,
1
 (the first non-trivial even unimodular lattice) and the 
E
10
 root lattice. Its Coxeter diagram is shown in Fig. 10, and the corresponding Schläfli matrix reads

S
=
(
2
−
1
0
0
0
0
0
0
0
0
−
1
2
−
1
0
0
0
0
0
−
1
0
0
−
1
2
−
1
0
0
0
0
0
0
0
0
−
1
2
−
1
0
0
0
0
0
0
0
0
−
1
2
−
1
0
0
0
0
0
0
0
0
−
1
2
−
1
0
0
0
0
0
0
0
0
−
1
2
−
1
0
0
0
0
0
0
0
0
−
1
2
0
0
0
−
1
0
0
0
0
0
0
2
−
1
0
0
0
0
0
0
0
0
−
1
2
)
.
Expressed in an orthonormal basis (Cartesian coordinates), the fundamental roots are given explicitly in the caption of Fig. 10, and the Coxeter element 
C
=
R
0
​
R
1
​
…
​
R
9
 is

C
=
1
4
​
(
5
−
1
−
1
−
1
−
1
−
1
−
1
−
1
−
1
−
1
1
−
1
−
1
−
1
−
1
−
1
−
1
−
1
−
1
3
−
1
1
−
3
1
1
1
1
1
1
1
−
1
−
3
1
1
1
1
1
1
1
1
1
−
1
−
1
3
−
1
−
1
−
1
−
1
−
1
−
1
1
−
1
−
1
−
1
3
−
1
−
1
−
1
−
1
−
1
1
−
1
−
1
−
1
−
1
3
−
1
−
1
−
1
−
1
1
−
1
−
1
−
1
−
1
−
1
3
−
1
−
1
−
1
1
−
1
−
1
−
1
−
1
−
1
−
1
3
−
1
−
1
1
−
1
−
1
−
1
−
1
−
1
−
1
−
1
3
−
1
)
.
Rounded to 5 digits, its eigenvalues are

{
λ
0
±
=
(
1.17628
)
±
1
,
λ
1
±
=
−
0.29233
±
0.95632
​
i
,
λ
2
±
=
−
0.94331
±
0.33193
​
i
,
λ
3
±
=
+
0.45687
±
0.88954
​
i
,
λ
4
±
=
−
0.73444
±
0.67868
i
}
.
To construct a 
(
3
+
1
)
 dimensional quasicrystal that is invariant under the group 
G
 generated by 
C
, we must choose the physical space to be spanned by the real pair of eigenvectors 
𝐯
0
±
 and one of the four pairs of complex conjugate eigenvectors. For example, if we choose the first pair of complex conjugate eigenvectors 
𝐯
1
±
 we obtain the projection operators

(
Π
ph
)
ν
μ
=
(
v
0
+
)
μ
​
(
v
0
−
)
ν
⟨
𝐯
0
+
,
𝐯
0
−
⟩
+
(
v
0
−
)
μ
​
(
v
0
+
)
ν
⟨
𝐯
0
−
,
𝐯
0
+
⟩
+
(
v
1
+
)
μ
​
(
v
1
−
)
ν
⟨
𝐯
1
+
,
𝐯
1
−
⟩
+
(
v
1
−
)
μ
​
(
v
1
+
)
ν
⟨
𝐯
1
−
,
𝐯
1
+
⟩
,
(
Π
in
)
ν
μ
=
δ
ν
μ
−
(
Π
ph
)
ν
μ
.
But, instead of the pair 
𝐯
1
±
, we could alternatively have chosen the pair 
𝐯
2
±
, 
𝐯
3
±
 or 
𝐯
4
±
. So there are four inequivalent 
G
-invariant ways to decompose 
V
=
ℝ
9
,
1
 into 
V
ph
=
ℝ
3
,
1
 and 
V
in
=
ℝ
6
,
0
, with each splitting giving rise to a different type of quasicrystal.

Finally, for any of these four inequivalent decompositionsl, our final choice is the weighting function: once again, the two most natural choices are the Gaussian-self-dual weighting function, or the power-law weighting function which is globally scale invariant with weight 
w
.

Although these 
(
3
+
1
)
 dimensional quasicrystals are too high dimensional to display explicitly, we can construct them numerically in exactly the same way as we did in the previous 
(
1
+
1
)
 dimensional examples.

VSpacetime Quasicrystals: Physical Speculations
So far, this paper has focused on developing the mathematical formalism necessary to construct spacetime quasicrystals, and constructing the first examples. But, in this final section, we can’t resist offering some admittedly-half-baked speculations about how such spacetime quasicrystals might relate to the real world.

V.1The Universe in a Nutshell
Superstring theory [33, 34, 59, 60] has been much-studied as a candidate unified theory; but mathematical consistency requires the superstring to live in a 
(
9
+
1
)
 dimensional target space (to cancel the worldsheet Weyl anomaly).

To reconcile this with the 
(
3
+
1
)
 dimensional universe we observe, the standard approach is to imagine (a modern variant of) the Kaluza-Klein picture in which four of the ten dimensions are large and non-compact, while the remaining six “extra” spatial dimensions are “compactified” (ı.e. curled up into an unobservably tiny 6D compact manifold). Alas, this picture so far does not have any observational evidence in its favour, and arguably creates more problems than its solves. In particular, stabilizing the six extra dimensions in a way that agrees with observations has been a notoriously difficult, and has driven theorists to consider awkwardly complex mechanisms that are often compared to Rube-Golberg machines, and lead to a vast “string landscape” of possible vacua for 4D spacetime.

Here we propose a new geometric picture for how our 4D universe might be embedded in a higher-dimensional spacetime (completely different from the usual Kaluza-Klein picture.) Although our proposal is logically independent of string theory, superstrings provides an intriguing motivation, as we now explain.

V.1.1Classical Picture: Irrational Spacetime
Refer to caption
Figure 12:Case 1: the line’s slope is a rational number 
p
/
q
, with 
p
 and 
q
 relatively prime integers. Then, if one moves 
q
 steps in the 
x
-direction and 
p
 steps in the 
y
-direction, one retursn to the same point on the torus 
ℝ
2
/
ℤ
2
. Upon compactification (identification of the red edges on the square fundamental cell for the lattice), the origin becomes identified with any other lattice point. Thus, after compactification, the rational line will eventually come back to itself. However, if the line is irrationally sloped, then no point of the lattice will belong to the line. Such a line densely fills the torus and avoids crossing itself.
The most well studied compactifications of string theory are the toroidal compactifications: here one takes 
m
 of the target-space dimensions to be curled up in an 
m
-dimensional torus 
T
m
, which is constructed by taking 
m
-dimensional flat space 
ℝ
m
 modulo an 
m
-dimensional lattice 
Λ
m
: 
T
m
=
ℝ
m
/
Λ
m
. Due to stringy effects (in particular 
T
-duality), such compactifications can have much higher symmetry than one would naively expect based on the isometry group of the compactified target spacetime. In Ref. [52], Moore studied such toroidal compactifications in generality, including the possibility of compatifying the time direction! He found that the most symmetric toroidal compactification of the superstring was obtained when all 10 dimensions of the target space were compactified on the 10D Lorentzian torus 
T
9
,
1
 constructed by taking 10D Minkowski space 
ℝ
9
,
1
 modulo the 10D even self-dual Lorentzian lattice 
Λ
9
,
1
: 
T
9
,
1
=
ℝ
9
,
1
/
II
9
,
1
.

This most-symmetric superstring compactification was assumed to be unphysical, and of purely academic interest, for two reasons: (i) first, because if all ten dimensions are compactified at an ultra-microscopic scale, then one seems to be left without any remaining noncompact directions to serve as the 
(
3
+
1
)
 macroscopic directions we observe; and (ii) second, because all directions (including time) are compactified, then the target spacetime has closed time-like curves which are usually assumed to be pathological, since they seem to be paradoxical and at odds with the causality properties of our universe.

However, the previous section’s spacetime quasicrystal construction suggests a way around this conclusion.

To see why, let us first warm up with a simplified 2D example: Consider the 2D square lattice 
Λ
2
 in the 2D Euclidean plane 
ℝ
2
; and a 1D line of slope 
σ
 cutting through the lattice. Now if we mod out 
ℝ
2
 by the 2D lattice 
Λ
2
, we obtain the torus 
T
2
=
ℝ
2
/
Λ
2
; and the 1D line in 
ℝ
2
 is mapped to a 1D curve on the torus 
T
2
 (see the blue line in Fig. 12). If the original 1D line in 
ℝ
2
 had a rational slope 
σ
=
p
/
q
 (where 
p
 and 
q
 are relatively prime integers), it is mapped to a closed curve of finite length on 
T
2
, since the curve comes back joins up with itself after wrapping 
p
 times around the 
T
2
’s hole, and 
q
 times through the 
T
2
’s hole (top panel in Fig. 12). By contrast, if the original line in 
ℝ
2
 had an irrational slope 
σ
, it is mapped to an open curve of infinite length on 
T
2
, since the curve never joins up with itself, and instead wraps around and around the 
T
2
, densely covering it (bottom panel in Fig. 12). In this case, an ant confined to the line would inhabit a 1D world of infinite extent, even thought it is embedded in a compact 2D torus of finite area!

Refer to caption
Figure 13: Upon compactification, all points along the blue line can be identified with a point within the first square, which has been turned into a 2D torus. By extension, the full infinite blue line is mapped within the square. The game resembles “Pac-Man”: whenever the line hits the boundary of the square, it restarts in the opposite edge from its equivalent point (up to edge-identification). This is depicted at the background within the zoomed-in square. Thus, the whole infinite 1D blue line can fit inside a tiny 2D torus. The no self-crossing condition follows from irrationality. Extrapolating to the idea that the blue line represents our 4D spacetime living within 10 dimensions, the whole infinite universe can fit in a tiny nutshell! Figure adapted from Hawking’s book [64].
Now return to the 10D example of interest: Consider the 10D Lorentzian lattice 
II
9
,
1
 in 10D Minkowski space 
ℝ
9
,
1
. We have seen in Sec. IV.4.2 that the Coxeter element 
C
 of 
II
9
,
1
 generates a non-crystallographic group 
G
 that group induces a decomposition 
V
=
V
ph
⊕
V
in
, where 
V
ph
=
ℝ
3
,
1
 (a copy of 4D Minkowski space) and 
V
in
=
ℝ
6
,
0
 (a copy of 6D Euclidean space) transform under two different representations (
ρ
3
,
1
 and 
ρ
6
,
0
) of 
G
. Crucially, since 
G
 is non-crystallographic, this 4D Minkowksi subspace 
V
ph
=
ℝ
3
,
1
 is completely irrational with respect to the lattice 
II
9
,
1
 (i.e. it does not intersect any points in the lattice 
II
9
,
1
, except for the origin). So now, if we mod out 
ℝ
9
,
1
 by the lattice 
II
9
,
1
, we obtain the 10D Lorentzian torus 
T
9
,
1
=
ℝ
9
,
1
/
II
9
,
1
; and the irrational 4D Minkowski subspace 
V
ph
=
ℝ
3
,
1
 is mapped to a 
(
3
+
1
)
D surface on the 
T
9
,
1
, which densely fills the torus, wrapping around and around it without ever intersecting itself (like the blue line in the lower panel of Fig. 12).

Wigner realized that different types of elementary particles are characterized by the way in which they transform under the fundamental symmetries of the theory. In particular, elementary particles that transfom as the representation 
ρ
3
,
1
 of 
G
 would be confined to the irrational 
(
3
+
1
)
-dimensional surface that transforms in the appropriate way. A being made of such particles would regard themselves as living in an infinite (non-compact) 4D Minkowski space, with no closed timelike curves, despite the fact that this 4D spacetime is embedded in a 10D torus 
T
9
,
1
 of finite volume, with all 10 dimensions compactified (including the time direction)!

In other words, this picture fits an infinite 
(
3
+
1
)
D universe in a 
(
9
+
1
)
D nutshell (see Fig. 13).

V.1.2Hierarchy Puzzles: Cartoon Picture
Now let us see how this picture might be helpful in explaining some the large hierarchies between three fundamental dimensional scales in nature: the Planck scale 
M
Pl
∼
10
18
​
GeV
, the electroweak scale 
M
EW
∼
10
3
​
GeV
 and the vacuum energy scale 
M
vac
∼
10
−
12
​
GeV
.

To set the stage, consider the action for the standard model of particle physics coupled to gravity. Written in its symmetric form, almost all of the terms have dimensionless coefficients, and only three have dimensionful coefficients. Consider these three dimensionful terms:

S
=
∫
d
4
​
x
​
−
g
​
[
M
EW
2
​
(
h
†
​
h
)
⏟
Higgs
+
M
Pl
2
​
R
⏟
Bending
−
M
vac
4
⏟
Stretching
]
(55)
namely, the quadratic self-coupling 
M
EW
2
​
(
h
†
​
h
)
 of the Higgs doublet 
h
 (responsible for the Higgs mechanism), the Einstein-Hilbert term 
M
Pl
2
​
R
 (responsible for gravity) and the vacuum energy term 
M
vac
4
 (responsible for the universe’s slowly accelerating expansion today).

Historically, gravity was discovered before the standard model of particle physics; but for motivational purposes, imagine a counterfactual history where it was the other way around. To a physicist who only knew about the standard model, it would seem that there was only one dimensionful term in the action (the Higgs term), and hence only one fundamental scale in nature: 
M
EW
.

If we then informed this physicist of the existence of gravity, and two additional dimensionful terms in the action, they would probably guess the order of magnitude of these new coefficients was set by the only scale they were aware of (
M
EW
) – i.e. they might guess the new terms would be of order 
∫
d
4
​
x
​
−
g
​
(
M
EW
2
​
R
+
M
EW
4
)
. They would be shocked to discover that, in reality, the coefficient of the Einstein-Hilbert term (proportional to the Ricci curvature 
R
) was so much larger than expected (by a factor of 
10
30
), while the coefficient of the vacuum energy term (proportional to the overall volume of spacetime) was so much smaller than expected (by a factor of 
10
60
). In other words, they would be shocked that there was such a high cost (in terms of action) for bending spacetime, and such a low cost for stretching spacetime.

From a “cartoon” standpoint, the picture presented in Sec. V.1.1 seems like it might be a promising starting point for explaining these surprising qualitative features. On the one hand, the fact that the irrationally-sloped 4D Minkowski slice 
ℝ
3
,
1
 densely fills the 10D torus 
T
9
,
1
 seems like it might explain why 
ℝ
3
,
1
 is so hard to bend (because any given portion of the 
ℝ
3
,
1
 is infinitely tightly “hemmed in” in the extra dimensions between other infinitely-close neighbouring portions of the 
ℝ
3
,
1
, like the blue curve in the lower panel of Fig. 12). On the other hand, the fact that the 
ℝ
3
,
1
 slice is infinite in extent (like the blue curve in the bottom panel of Fig. 12) rather than rejoining itself after a finite distance (like the blue curve in the top panel of Fig. 12) might explain why it is so easy to stretch (since it has no intrinsic length scale, and nothing to obstruct or “push back against” rescaling it). Moreover, we have seen that the associated C&P quasicrystals – and in particular the relevant 
(
3
+
1
)
D quasicrystals constructed in Sec. IV.4.2 – have a global discrete scale invariance (which, again, corresponds to low cost in action for rescaling spacetime).

V.1.3Hierarchy Puzzles: Seesaw Mechanism
We now attempt to go beyond the previous section’s cartoon picture, to suggest a (semi-)quantitative argument for how this picture might help explain the observed seesaw relation between 
M
vac
 and 
M
Pl
:

M
EW
2
≈
M
vac
​
M
Pl
.
(56)
The discussion in Secs. V.1.1, V.1.2 considered an idealized, classical picture, in which the 4D Minkowski slice (densely filling the 10D spacetime torus) was taken to be infinitely “thin” in the six extra dimensions. But a real object won’t be infinitely thin; it will have some finite thickness due to quantum fluctuations (see Fig. 14).

Refer to caption
Figure 14:Enter Quantum Fluctuations. Now the line is not infinitely thin so it will eventually touch a point of the higher-dimensional lattice, and hence the corresponding curve on the torus will eventually intersect/overlap itself.
To analyze the impact of such fluctuations, consider the 10D torus at some moment in time: then we have a 3D irrationally-sloped spatial slice (with 6 extra/transverse directions) densely filling a 9D spatial torus. We will refer to this 3D slice as a “3-brane” for short. And instead of assuming 6 extra dimensions from the outset, it will be instructive to initially analyze a more general picture with 
n
 extra dimensions, so the 3-brane densely fills a 
(
3
+
n
)
D spatial torus.

Quantum fluctuations effectively give the 3-brane a finite non-zero thickness in the extra dimensions. Let us imagine this transverse quantum thickness to be the Planck length 
l
p
​
l
=
M
Pl
−
1
; and hence, since the slice has 
n
 transverse dimensions, its 
n
D transverse volume 
𝒱
n
 is

𝒱
n
≈
M
Pl
−
n
.
(57)
This 3-brane lives within a 
(
3
+
n
)
D spatial torus 
T
3
+
n
 of linear size 
L
, and hence 
(
3
+
n
)
D volume

𝒱
3
+
n
≈
L
3
+
n
.
(58)
Since the 3-brane is densely packed within the torus 
T
3
+
n
, its 3-volume 
𝒱
3
 (along the 3-brane) times its 
n
D volume 
𝒱
n
 (transverse to the 3-brane) must equal the torus’s volume 
𝒱
3
+
n
:

𝒱
3
+
n
=
𝒱
3
​
𝒱
n
.
(59)
Thus, we have a seesaw relation between 
𝒱
3
 and 
𝒱
n
 (for fixed 
𝒱
3
+
n
): when the 3-brane is infinitely thin (
𝒱
n
→
0
) its 3-volume can be infinite (
𝒱
3
→
∞
) – indeed, this was our previous classical picture; but if quantum fluctuations give the 3-brane a finite non-zero thickness (
V
n
>
0
), its 3-volume must also become finite (
V
3
<
∞
) in order to still fit inside the torus’s compact volume 
V
3
+
n
; and the larger the transverse thickness 
V
6
, the smaller the spatial 3-volume 
𝒱
3
 of “our 3-brane.”

Let us now see how this “volume seesaw” (59) might be converted into the observed “mass seesaw” (56). The conversion requires two key physical inputs:

1. For starters, how should we interpret the finite 3-volume of our 3-brane? The standard 
Λ
CDM model of cosmology [53, 71] suggests a natural and intriguing answer. Since our universe is observed to have positive vacuum energy density 
M
vac
4
, Einstein’s equations imply that we are surrounded by a “de Sitter horizon” of radius 
H
d
​
s
−
1
, and hence are limited to only ever observe or communicate with a finite portion of our universe, with finite spatial 3-volume 
H
d
​
s
−
3
, where 
H
d
​
s
 is the de Sitter expansion rate, determined by the Friedmann equation
H
d
​
s
2
=
8
​
π
​
G
3
​
ρ
v
​
a
​
c
≈
M
Pl
−
2
​
M
vac
4
.
(60)
In other words, cosmological observations have led us to the surprising conclusion that our universe effectively has finite spatial 3-volume. Could this be the same as the finite spatial 3-volume 
𝒱
3
 of our 3-brane? With this identification,
𝒱
3
≈
H
d
​
s
−
3
≈
M
Pl
3
/
M
vac
6
,
(61)
and we can substitute Eqs. (57, 58, 61) into the volume seesaw (59) to obtain
L
3
+
n
≈
M
Pl
3
−
n
​
M
vac
−
6
.
(62)
2. The next crucial step is to imagine (following e.g. [4]), that – in contrast to the rest of the standard model fields – gravity is not confined to the 3-brane, so that the higher-dimensional (
4
+
n
 dimensional) Planck mass 
M
4
+
n
, with associated higher-dimensional Einstein-Hilbert term 
∫
d
4
+
n
​
x
​
−
g
4
+
n
​
M
4
+
n
2
+
n
​
R
4
+
n
 is related to the lower-dimensional (
4
 dimensional) Planck mass 
M
4
, with associated lower-dimensional Einstein-Hilbert term 
∫
d
4
​
x
​
−
g
4
​
M
4
2
​
R
4
, by integrating over the full extra-dimensional volume of the torus 
L
n
 to obtain
M
4
2
≈
M
4
+
n
2
+
n
​
L
n
.
(63)
Here 
M
4
 is the observed (4D) Planck mass 
M
Pl
, but what should we take for the higher-dimensional Planck mass 
M
4
+
n
? Again following e.g. [4], we imagine that the enormous hierarchy between the 
M
Pl
 and 
M
EW
 is a manifestation of the fact that we are confined to a lower-dimensional slice of spacetime, rather than perceiving the higher-dimensional spacetime; in other words, whereas the lower-dimensional Planck mass has an enormous hierarchy relative to the electroweak scale (
M
4
=
M
Pl
≫
M
EW
), the higher-dimensional Planck mass has no such hierachy (
M
4
+
n
≈
M
EW
). With this identification, Eq. (64) becomes
M
Pl
2
≈
M
EW
2
+
n
​
L
n
.
(64)
Finally, we can combine Eqs. (62) and (64), to eliminate 
L
 and obtain

M
vac
​
M
Pl
(
n
2
−
n
+
6
)
6
​
n
≈
M
EW
(
2
+
n
)
​
(
3
+
n
)
6
​
n
.
(65)
Strikingly, this reduces to the observed seesaw relation (56) precisely when there are 
n
=
6
 extra dimensions, just as in the scenario proposed here!

V.2Other Speculations and Suggestions
Finally, let us end by briefly mentioning some other connections of spacetime quasicrystals to physics, as interesting topics for future investigation:

• Given their discrete scale invariance, quasicrystals provide natural mathematical structures on which to discretize and study systems in which (exact or approximate) scale or conformal invariance plays an important role (e.g. QFTs near their fixed points, condensed matter systems near their critical points, or our universe near the Big Bang).
• Spacetime quasicrystals may be of interest in studying quantum gravity, as explicit, mathematically natural models for discretized spacetime, with many interesting, non-trivial, and counterintuitive properties, and a high degree of (orientational and scale) symmetry (and quasi-symmetry).
• In particular, they provide a novel class of causal sets [14, 63], very different from either Lorentzian lattices or random sets.
• Due to their discrete scale invariance, they may be especially relevant to quantum gravity approaches where spacetime has a fractal, scale-invariant character (e.g. asymptotic safety [69, 70, 56, 26]).
• There may be interesting connections between the compactification scenario we suggest in Secs. V.1.1, V.1.2, V.1.3 and the “quasicrystalline string compactifications” idea discussed in [37, 9].
• There may be interesting connections to the much-studied IKKT matrix model of Type IIB string theory (which may also be thought of as arising from D=10 super Yang-Mills theory, by compactifying all 10 dimensions of spacetime) [42, 3].
• There may be interesting connections between our compactification scenario (based on compactifying 10D spacetime using 
II
9
,
1
=
E
10
 root lattice) and other investigations of the role of 
E
10
 in string theory, cosmology and the standard model [25, 23, 24, 45, 50].
• Finally, spacetime quasicrystals may yield new insights into the recently noticed, but still incompletely understood, triangle of connections between (discrete) holography and quantum error correction [57], between quantum error correction and quasicrystals [48], and between quasicrystals and (discrete) holography [15, 16].
Acknowledgements.
We thank Nikolay Bogachev, Mikhail Belolipetsky, Richard Borcherds, Gerald Höhn, Jury Radkovski, and Kendrick Smith for helpful discussions. SM would like to thank the School of Physics and Astronomy and the Higgs Center for Theoretical Physics at the University of Edinburgh for the hospitality in the following occasions, Fall 2023, July 2024, Fall 2024, July 2025, Fall 2025, without which finishing this work would not have be possible. He would also like to thank the Savvas Chamberlain Family Foundation and the Hellenic Heritage Foundation for their continuous support through the Anaximandros Fellowship (and personally Savvas and Christine Chamberlain, Maria Harper, Tula Alexopoulos, Michael Lagopoulos and Tony Lee) and the AHEPA Foundation for the 2024/25 Mavroyiannis Scholarship. LB is supported by the STFC Consolidated Grant “Particle Physics at the Higgs Centre.” Research at Perimeter Institute is supported by the Government of Canada through Industry Canada and by the Province of Ontario through the Ministry of Economic Development and Innovation.
Appendix AReflection Symmetries of Odd Self-Dual Lorentzian Lattices 
I
s
,
1
In this appendix, we summarize the reflection symmetries of the odd self-dual lattices 
I
s
,
1
 for dimension 
s
+
1
≤
20
 (i.e. the dimensions for which the Coxeter group has a finite number of fundamental roots).

For 
3
≤
s
+
1
≤
18
, the fundamental roots and Coxeter-Dynkin diagrams for the lattices 
I
s
,
1
 and 
II
s
,
1
 were determined by Vinberg in [66, 67, 68] (see Table 4A and 4B in [68] in particular). The cases 
s
+
1
=
19
,
20
 were then treated by Vinberg and Kaplinskaja in [44] (see also [51]). And for 
s
+
1
>
20
 there are infinitely many fundamental roots [28]. For convenience, since some of these references are only available in Russian or German, or contain errors in the printed diagrams (e.g. in [68]), we have carefully re-checked their results, and present all the graphs here, along with a list of the fundamental roots, for all the case with a finite number of fundamental roots (i.e. 
s
+
1
≤
20
).

We follow Vinberg’s approach in Refs. [68, 44] with the difference that our fundamental roots are denoted by 
𝐫
i
 (instead of 
𝐞
j
), while our standard orthonormal (Cartesian) basis vectors are denoted by 
𝐞
i
 (instead of 
u
i
); and, to align with the physicists’ notation, we label the Cartesian basis in 
ℝ
s
,
1
 as 
{
𝐞
j
}
 (
j
=
0
,
…
,
s
), with 
𝐞
0
 corresponding to the temporal basis vector.

For 
3
≤
s
+
1
≤
18
, the fundamental roots for the lattices 
I
s
,
1
 are given in Table 1. For 
s
+
1
=
19
 or 
20
, the first 
s
+
8
 fundamental roots are given in Table 2; while for 
s
+
1
=
19
, the remaining fundamental roots are given in Table 3; and for 
s
+
1
=
20
, the remaining fundamental roots are given in Table 4.

Root Index 
i
 	Root Vector 
𝐫
i
⟨
𝐫
i
,
𝐫
i
⟩
for which 
s
1
≤
i
≤
s
−
1
−
𝐞
i
+
𝐞
i
+
1
2
s
≥
2
s
−
𝐞
s
1
s
≥
2
s
+
1
𝐞
0
+
𝐞
1
+
𝐞
2
1	
s
=
2
𝐞
0
+
𝐞
1
+
𝐞
2
+
𝐞
3
2	
s
≥
3
s
+
2
3
​
𝐞
0
+
𝐞
1
+
⋯
+
𝐞
10
1	
s
=
10
3
​
𝐞
0
+
𝐞
1
+
⋯
+
𝐞
11
2	
s
≥
11
s
+
3
4
​
𝐞
0
+
2
​
𝐞
1
+
𝐞
2
+
⋯
+
𝐞
14
1	
s
=
14
4
​
𝐞
0
+
2
​
𝐞
1
+
𝐞
2
+
⋯
+
𝐞
15
2	
s
≥
15
s
+
4
6
​
𝐞
0
+
2
​
(
𝐞
1
+
⋯
+
𝐞
7
)
+
(
𝐞
8
+
⋯
+
𝐞
16
)
2	
s
=
16
4
​
𝐞
0
+
𝐞
1
+
⋯
+
𝐞
17
1	
s
=
17
s
+
5
6
​
𝐞
0
+
2
​
(
𝐞
1
+
⋯
+
𝐞
7
)
+
(
𝐞
8
+
⋯
+
𝐞
17
)
2	
s
=
17
Table 1:A list of the fundamental roots for all odd self-dual lattices 
I
s
,
1
 with 
3
≤
s
+
1
≤
18
. The indices in the first column match the labelling of the roots in the Coxeter-Dynkin graphs of Figs. 9, 15, and 16. The second column expresses each root in terms of the standard Cartesian basis 
{
𝐞
0
,
…
,
𝐞
s
}
 for 
ℝ
s
,
1
, where 
𝐞
0
 is the unit vector along the timelike direction. The third column shows the root’s norm (i.e. whether it is a short or a long root). And the fourth column explains for which 
s
 (i.e. in which number of spatial dimensions) a given fundamental root exists.
Root Index 
i
 	Root Vector 
𝐫
i
⟨
𝐫
i
,
𝐫
i
⟩
1
≤
i
≤
s
−
1
−
𝐞
i
+
𝐞
i
+
1
2
s
−
𝐞
s
1
s
+
1
𝐞
0
+
𝐞
1
+
𝐞
2
+
𝐞
3
2
s
+
2
3
​
𝐞
0
+
𝐞
1
+
⋯
+
𝐞
11
2
s
+
3
4
​
𝐞
0
+
2
​
𝐞
1
+
𝐞
2
+
⋯
+
𝐞
15
2
s
+
4
4
​
𝐞
0
+
𝐞
1
+
⋯
+
𝐞
18
2
s
+
5
5
​
𝐞
0
+
3
​
𝐞
1
+
𝐞
2
+
⋯
+
𝐞
s
1,2
s
+
6
6
​
𝐞
0
+
2
​
(
𝐞
1
+
⋯
+
𝐞
7
)
+
𝐞
8
+
⋯
+
𝐞
17
2
s
+
7
7
​
𝐞
0
+
3
​
𝐞
1
+
2
​
(
𝐞
2
+
⋯
+
𝐞
9
)
+
𝐞
10
+
⋯
+
𝐞
s
1,2
s
+
8
  
9
​
𝐞
0
+
3
​
(
𝐞
1
+
⋯
+
𝐞
5
)
+
2
​
(
𝐞
6
+
⋯
+
𝐞
13
)
+
𝐞
14
+
⋯
+
𝐞
s
1,2
Table 2:A list of the first 
s
+
8
 fundamental roots for the odd self-dual lattices 
I
s
,
1
 when 
s
+
1
=
19
 or 
20
. The indices in the first column match the labelling of the roots in the Coxeter-Dynkin graphs of Fig. 17. The second column expresses each root in terms of the standard Cartesian basis 
{
𝐞
0
,
…
,
𝐞
s
}
 for 
ℝ
s
,
1
, where 
𝐞
0
 is the unit vector along the timelike direction. The third column shows the root’s norm (i.e. whether it is a short or a long root).
Using the fundamental roots in these tables, one can construct the corresponding Coxeter-Dynkin graphs for the lattice 
I
s
,
1
 in Minkowski space of dimension 
d
=
s
+
1
, with 
3
≤
d
≤
20
. In order to describe the structure of the remaining roots, we present these graphs in four batches of increasing complexity, commenting on certain properties and interesting aspects along the way. (In any dimension 
d
=
s
+
1
, the first 
s
 roots form a copy of the spherical/finite Coxeter graph of type 
B
s
.)

• Dimensions 
3
≤
d
≤
10
: see Fig. 9. For these graphs, the number of fundamental roots (the rank) equals the dimension, 
n
=
d
, so the fundamental roots form a (linearly-independent) basis for 
ℝ
s
,
1
, and define a fundamental domain in hyperbolic space 
H
s
 bounded by 
s
+
1
 mirrors (a hyperbolic simplex).
• Dimensions 
11
≤
d
≤
14
: see Fig. 15. Now the rank exceeds the dimension by one, 
n
=
d
+
1
, so the fundamental roots are over-complete, and the fundamental domain in 
H
s
 is not a simplex [68].
Refer to caption
Figure 15:The Coxeter-Dynkin diagrams for 
I
s
,
1
 for 
11
≤
s
+
1
≤
14
 (with fundamental roots given in Table 1).
Note a kind of 8-fold periodicity here: the graphs for 
11
≤
d
≤
14
 are obtained from those in dimensions 
3
≤
d
≤
6
 by ‘gluing’ them (see §4 in [19]) to a copy of 
E
~
8
=
E
9
 (i.e. the affine extension of 
E
8
).

Note a misprint in [68]: the 
I
11
,
1
 graph incorrectly has a triple (rather than double) line in its 
I
3
,
1
 component, obscuring this 8-fold periodicity.

• Dimensions 
15
≤
d
≤
18
: see Fig. 16. The rank continues to grow relative to the dimension : 
n
=
d
+
2
=
s
+
3
 in dimension 
d
=
15
,
16
; 
n
=
d
+
3
=
s
+
4
 in dimension 
d
=
17
; and 
n
=
d
+
4
=
s
+
5
 in dimension 
d
=
18
.
Note that in dimensions 
d
≥
15
, the Coxeter graphs have non-trivial symmetries (e.g. the horizontal reflection symmetry of the graph for 
I
14
,
1
), are no longer trees (as they contain closed loops), and are no longer bicolorable (except when 
d
=
16
) since they contain at least one closed loop of odd length. For 
d
≥
18
 they are also no longer planar graphs.

Refer to caption
(a)
Refer to caption
(b)
Figure 16:The Coxeter-Dynkin diagrams for 
I
s
,
1
 for 
15
≤
s
+
1
≤
18
 (with fundamental roots given in Table 1).
• Dimensions 
19
≤
d
≤
20
: These last two graphs are the most complex, and were first worked out by Vinberg and Kaplinskaja in[44].
Refer to caption
(a)
Refer to caption
(b)
Figure 17:Coxeter-Dynkin diagrams for 
I
18
,
1
 and 
I
19
,
1
.
To explain the set of fundamental roots in these two cases, first consider the 
s
+
8
 fundamental roots given in Table 2 for both 
I
18
,
1
 and 
I
19
,
1
. These are sets of 26 and 27 roots, which we call 
Σ
18
(
0
)
 and 
Σ
19
(
0
)
, respectively. Then, define the subsets

Σ
18
∗
=
{
1
,
…
,
24
}
−
{
18
,
23
}
and
Σ
19
∗
=
{
1
,
…
,
27
}
−
{
19
,
24
}
,
consisting of only the long roots (of norm 2). These subsets 
Σ
18
∗
 and 
Σ
19
∗
 form, respectively, a skeleton Coxeter-Dynkin diagram in the shape of a tetrahedron (left panel of Fig. 17(a)), or a pentagon with an inscribed star (known as the Petersen graph), left panel of Fig. 17(b)). Note that these skeleton diagrams each have non-trivial symmetries described, respectively, by the full permutation groups 
S
4
 (of order 
4
!
=
24
) and 
S
5
 (of order 
5
!
=
120
).

Now, we obtain the full set of fundamental roots (
Σ
s
) by adding ‘extra’ roots to the skeleton set (
Σ
s
∗
) in such a way that the corresponding Coxeter diagram’s (
S
4
 or 
S
5
) symmetry is maintained. In particular, the extra roots are the roots we previously excluded from 
Σ
s
0
 to obtain 
Σ
s
∗
, as well as any additional roots needed to maintain the symmetry (
S
4
 or 
S
5
, respectively) of the Coxeter-Dynkin diagram. In particular, all the extra vertices are either vertices of the 1st kind, related by (
S
4
 or 
S
5
) symmetry to the root 
𝐫
s
, or vertices of the 2nd kind, related by symmetry to the root 
𝐫
s
+
5
.

For 
Σ
18
, there are three vertices of the first kind (one of which is illustrated in the middle panel of Fig. 17(a)) and twelve vertices of the second kind (one of which is illustrated in the right panel of (Fig. 17(a)), yielding 
22
+
3
+
12
=
37
 fundamental roots in total. Finally, the full set of fundamental roots 
Σ
18
 consists of the roots 
𝐫
1
,
…
,
𝐫
26
 given in Table 2, along with the remaining fundamental roots 
𝐫
27
,
…
,
𝐫
37
 given in Table 3.

For 
Σ
19
, there are five vertices of the first kind (one of which is illustrated in the middle panel of Fig. 17(b)) and 25 vertices of the second kind (one of which is illustrated in the right panel of Fig. 17(b)), yielding 
25
+
5
+
20
=
50
 fundamental roots in total. Fundamental roots 
𝐫
1
,
…
,
𝐫
27
 are given in Table 2, while the remaining fundamental roots 
𝐫
28
,
…
,
𝐫
50
 are given in Table 4.

Root Index 
i
 	Root Vector 
𝐫
i
⟨
𝐫
i
,
𝐫
i
⟩
27	
9
​
𝐞
0
+
3
​
(
𝐞
1
+
⋯
+
𝐞
8
)
+
𝐞
9
+
⋯
+
𝐞
18
1	
28	
11
​
𝐞
0
+
3
​
(
𝐞
1
+
⋯
+
𝐞
13
)
+
𝐞
14
+
⋯
+
𝐞
18
1	
29	
15
​
𝐞
0
+
5
​
(
𝐞
1
+
⋯
+
𝐞
5
)
+
3
​
(
𝐞
6
+
⋯
+
𝐞
16
)
+
𝐞
17
+
𝐞
18
1	
30	
15
​
𝐞
0
+
5
​
(
𝐞
1
+
⋯
+
𝐞
6
)
+
3
​
(
𝐞
7
+
⋯
+
𝐞
14
)
+
𝐞
15
+
⋯
+
𝐞
18
1	
31	
17
​
𝐞
0
+
5
​
(
𝐞
1
+
⋯
+
𝐞
9
)
+
3
​
(
𝐞
10
+
⋯
+
𝐞
16
)
+
𝐞
17
+
𝐞
18
1	
32	
19
​
𝐞
0
+
7
​
(
𝐞
1
+
𝐞
2
)
+
5
​
(
𝐞
3
+
⋯
+
𝐞
10
)
+
3
​
(
𝐞
11
+
⋯
+
𝐞
17
)
+
𝐞
18
1	
33	
21
​
𝐞
0
+
7
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
5
​
(
𝐞
5
+
⋯
+
𝐞
12
)
+
3
​
(
𝐞
13
+
⋯
+
𝐞
17
)
+
𝐞
18
1	
34	   
21
​
𝐞
0
+
7
​
(
𝐞
1
+
⋯
+
𝐞
5
)
+
5
​
(
𝐞
6
+
⋯
+
𝐞
10
)
+
3
​
(
𝐞
13
+
⋯
+
𝐞
18
)
1	
35	   
23
​
𝐞
0
+
9
​
𝐞
1
+
7
​
(
𝐞
2
+
⋯
+
𝐞
6
)
+
5
​
(
𝐞
7
+
⋯
+
𝐞
12
)
+
3
​
(
𝐞
13
+
⋯
+
𝐞
18
)
1	
36	   
25
​
𝐞
0
+
9
​
(
𝐞
1
+
𝐞
2
)
+
7
​
(
𝐞
3
+
⋯
+
𝐞
8
)
+
5
​
(
𝐞
9
+
⋯
+
𝐞
13
)
+
3
​
(
𝐞
14
+
⋯
+
𝐞
18
)
1	
37	  
27
​
𝐞
0
+
9
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
7
​
(
𝐞
5
+
⋯
+
𝐞
9
)
+
5
​
(
𝐞
10
+
⋯
+
𝐞
14
)
+
3
​
(
𝐞
15
+
⋯
+
𝐞
18
)
1	
Table 3:The remaining fundamental roots for 
I
18
,
1
.
i
Root Vector 
𝐫
i
⟨
𝐫
i
,
𝐫
i
⟩
28	
6
​
𝐞
0
+
2
​
(
𝐞
1
+
⋯
+
𝐞
6
)
+
(
𝐞
7
+
⋯
+
𝐞
19
)
1
29	
9
​
𝐞
0
+
3
​
(
𝐞
1
+
⋯
+
𝐞
8
)
+
(
𝐞
9
+
⋯
+
𝐞
19
)
2
30	
11
​
𝐞
0
+
3
​
(
𝐞
1
+
⋯
+
𝐞
13
)
+
(
𝐞
14
+
⋯
+
𝐞
19
)
2
31	
8
𝐞
0
+
3
(
𝐞
1
+
𝐞
2
)
+
2
(
𝐞
3
+
⋯
+
𝐞
12
)
+
(
𝐞
13
+
⋯
+
𝐞
19
1
32	
10
𝐞
0
+
3
(
𝐞
1
+
⋯
+
𝐞
8
)
+
2
(
𝐞
9
+
⋯
+
𝐞
14
)
+
(
𝐞
15
+
⋯
+
𝐞
19
1
33	
15
​
𝐞
0
+
5
​
(
𝐞
1
+
⋯
+
𝐞
5
)
+
3
​
(
𝐞
6
+
⋯
+
𝐞
16
)
+
(
𝐞
17
+
𝐞
𝟏𝟖
+
𝐞
19
)
2
34	
15
​
𝐞
0
+
5
​
(
𝐞
1
+
⋯
+
𝐞
6
)
+
3
​
(
𝐞
7
+
⋯
+
𝐞
14
)
+
(
𝐞
15
+
⋯
+
𝐞
19
)
2
35	
12
​
𝐞
0
+
4
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
3
​
(
𝐞
5
+
⋯
+
𝐞
10
)
+
2
​
(
𝐞
11
+
⋯
+
𝐞
16
)
+
(
𝐞
17
+
𝐞
18
+
𝐞
19
)
1
36	
17
​
𝐞
0
+
5
​
(
𝐞
1
+
⋯
+
𝐞
9
)
+
3
​
(
𝐞
10
+
⋯
+
𝐞
16
)
+
(
𝐞
17
+
𝐞
18
+
𝐞
19
)
2
37	
19
​
𝐞
0
+
7
​
(
𝐞
1
+
𝐞
2
)
+
5
​
(
𝐞
3
+
⋯
+
𝐞
10
)
+
3
​
(
𝐞
11
+
⋯
+
𝐞
17
)
+
(
𝐞
18
+
𝐞
19
)
2
38	
21
​
𝐞
0
+
7
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
5
​
(
𝐞
5
+
⋯
+
𝐞
11
)
+
3
​
(
𝐞
12
+
⋯
+
𝐞
19
)
2
39	
21
​
𝐞
0
+
7
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
5
​
(
𝐞
5
+
⋯
+
𝐞
12
)
+
3
​
(
𝐞
13
+
⋯
+
𝐞
17
)
+
(
𝐞
18
+
𝐞
19
)
2
40	
21
​
𝐞
0
+
7
​
(
𝐞
1
+
⋯
+
𝐞
5
)
+
5
​
(
𝐞
6
+
⋯
+
𝐞
10
)
+
3
​
(
𝐞
11
+
⋯
+
𝐞
18
)
+
𝐞
19
2
41	   
23
​
𝐞
0
+
7
​
(
𝐞
1
+
⋯
+
𝐞
7
)
+
5
​
(
𝐞
8
+
⋯
+
𝐞
12
)
+
3
​
(
𝐞
13
+
⋯
+
𝐞
19
)
2
42	   
23
​
𝐞
0
+
9
​
𝐞
1
+
7
​
(
𝐞
2
+
⋯
+
𝐞
6
)
+
5
​
(
𝐞
7
+
⋯
+
𝐞
12
)
+
3
​
(
𝐞
13
+
⋯
+
𝐞
18
)
+
𝐞
19
2
43	   
25
​
𝐞
0
+
9
​
(
𝐞
1
+
𝐞
2
)
+
7
​
(
𝐞
3
+
⋯
+
𝐞
7
)
+
5
​
(
𝐞
8
+
⋯
+
𝐞
14
)
+
3
​
(
𝐞
15
+
⋯
+
𝐞
19
)
2
44	   
25
​
𝐞
0
+
9
​
(
𝐞
1
+
𝐞
2
)
+
7
​
(
𝐞
3
+
⋯
+
𝐞
8
)
+
5
​
(
𝐞
9
+
⋯
+
𝐞
13
)
+
3
​
(
𝐞
14
+
⋯
+
𝐞
18
)
+
𝐞
19
2
45	   
27
​
𝐞
0
+
9
​
(
𝐞
1
+
⋯
+
𝐞
3
)
+
7
​
(
𝐞
4
+
⋯
+
𝐞
10
)
+
5
​
(
𝐞
11
+
⋯
+
𝐞
14
)
+
3
​
(
𝐞
15
+
⋯
+
𝐞
19
)
2
46	   
27
​
𝐞
0
+
9
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
7
​
(
𝐞
5
+
⋯
+
𝐞
8
)
+
5
​
(
𝐞
9
+
⋯
+
𝐞
15
)
+
3
​
(
𝐞
16
+
⋯
+
𝐞
19
)
2
47	   
27
​
𝐞
0
+
9
​
(
𝐞
1
+
⋯
+
𝐞
4
)
+
7
​
(
𝐞
4
+
⋯
+
𝐞
9
)
+
5
​
(
𝐞
10
+
⋯
+
𝐞
14
)
+
3
​
(
𝐞
15
+
⋯
+
𝐞
18
)
+
𝐞
19
2
48	   
29
​
𝐞
0
+
9
​
(
𝐞
1
+
⋯
+
𝐞
6
)
+
7
​
(
𝐞
7
+
⋯
+
𝐞
10
)
+
5
​
(
𝐞
10
+
⋯
+
𝐞
15
)
+
3
​
(
𝐞
16
+
⋯
+
𝐞
19
)
2
49	   
31
​
𝐞
0
+
11
​
(
𝐞
1
+
𝐞
2
)
+
9
​
(
𝐞
3
+
⋯
+
𝐞
6
)
+
7
​
(
𝐞
7
+
⋯
+
𝐞
10
)
+
5
​
(
𝐞
11
+
⋯
+
𝐞
15
)
+
3
​
(
𝐞
16
+
⋯
+
𝐞
19
)
2
50	   
33
​
𝐞
0
+
11
​
(
𝐞
1
+
𝐞
2
+
𝐞
3
)
+
9
​
(
𝐞
4
+
⋯
+
𝐞
8
)
+
7
​
(
𝐞
9
+
⋯
+
𝐞
13
)
+
5
​
(
𝐞
14
+
⋯
+
𝐞
17
)
+
3
​
(
𝐞
16
+
⋯
+
𝐞
19
)
2
Table 4:The remaining fundamental roots for 
I
19
,
1
Appendix BScale Factors as Algebraic Numbers
In this appendix, we explain some points about how to determine a quasicrystal’s scale factors algebraically from an associated number field; and we determine this number field for the self-dual Lorentzian lattices up to dimension 
d
=
10
.

Consider an sC&P quasicrystal obtained by starting from a lattice 
Λ
, constructing its Coxeter element 
C
, and using the non-crystallographic subgroup 
G
∈
Aut
​
(
Λ
)
 generated by 
C
 to decompose 
V
 as 
V
=
V
ph
⊕
V
in
.

The characteristic polynomial of 
C
 – called the Coxeter polynomial 
χ
C
​
(
λ
)
 – is a polynomial with integer coefficients, which we take to be irreducible (i.e. not factorizable over 
ℚ
), which corresponds to the fact that 
G
 is non-crystallographic. Let 
K
 denote the splitting field of 
χ
C
​
(
λ
)
 – i.e. the smallest field extension of 
ℚ
 over which 
χ
C
​
(
λ
)
 “splits” (i.e. decomposes into linear factors). And let 
K
′
 denote the maximal real subfield of 
K
 (i.e. the largest subfield of 
K
 contained in 
ℝ
).

The (fundamental) units of 
K
′
 will be the quasicrystal’s (fundamental) inflation factors.

For example, consider the Ammann-Beenker tiling (see Sec. III.2.2): the Coxeter polynomial 
χ
C
​
(
λ
)
∈
ℤ
​
[
λ
]
 reads

χ
C
​
(
x
)
=
λ
4
+
1
=
(
λ
−
ζ
8
)
​
(
λ
−
ζ
8
∗
)
​
(
λ
−
ζ
8
3
)
​
(
λ
−
ζ
8
3
⁣
∗
)
=
(
λ
2
−
2
​
R
​
e
​
(
ζ
8
)
​
λ
+
1
)
​
(
λ
2
−
2
​
R
​
e
​
(
ζ
8
3
)
​
λ
+
1
)
.
where 
ζ
8
=
exp
​
(
2
​
π
​
i
/
8
)
. We see that 
χ
C
​
(
λ
)
 cannot be factored over 
ℚ
, can be fully factored over the splitting field 
K
=
ℚ
​
(
ζ
8
)
 (a degree four extension of 
ℚ
), and can be partly factored over its maximal real subfield 
K
′
=
ℚ
​
(
ζ
8
+
ζ
8
∗
)
=
ℚ
​
(
2
)
. The inflation factors of the corresponding quasicrystal will be the units of 
K
′
; for the Ammann-Beenker tilings, the fundamental inflation factor – i.e. the fundamental unit of 
K
′
=
ℤ
​
(
2
)
 – is the silver ratio 
ϵ
=
(
1
+
2
)
, and the general unit may be expressed as 
±
(
1
+
2
)
m
 (
m
∈
ℤ
).

In fact, for all the most well-known and widely-studied Euclidean quasicrystals, the associated real algebraic number fields 
K
′
 are also quadratic fields 
ℚ
​
(
D
)
 – and for such fields, the units always have this simple structure (that, up to a sign, they are simply all integer powers of a single fundamental unit 
λ
).

Once we turn to spacetime quasicrystals, we will (usually) no longer be dealing with quadratic field extensions, but with more complicated field extensions (of higher degree, and with more than one fundamental unit); but otherwise, the above considerations still apply.

For illustration, consider the spacetime quasicrystal obtained via sC&P from the odd self-dual lattice 
I
3
,
1
 (see Section IV.4.1). The Coxeter polynomial 
χ
C
​
(
λ
)
 is

χ
C
​
(
λ
)
=
λ
4
−
λ
3
−
2
​
λ
2
−
λ
+
1
=
(
λ
−
λ
0
+
)
​
(
λ
−
λ
0
−
)
​
(
λ
−
λ
1
+
)
​
(
λ
−
λ
1
−
)
where two of these roots (
λ
0
±
) are real, two of them (
λ
1
±
) are complex, and the larger real root 
λ
0
+
 is a Salem number. All four roots lie in the splitting field 
K
=
ℚ
​
[
λ
1
+
]
 (i.e. the smallest field containing both 
ℚ
 and one of the complex roots of 
χ
C
 – e.g. 
λ
1
+
). However, finding the exact form of 
λ
1
+
 would require solving a relatively high-order polynomial equation (in this simple example it is just a quartic equation, which is still possible to solve, but higher-dimensional examples would involve higher-order equations that are impossible to solve in closed form).

However, if we are just interested in our quasicrystal’s scale factors, then solving this higher-order equation is unnecessary since, as explained above, we don’t need the full splitting field 
K
, but rather its maximal real subfield 
K
′
. The subfield 
K
′
 is not generated by a single root (like 
λ
1
+
), but rather by the sum of a pair of such roots: 
K
′
=
ℚ
​
[
μ
j
]
 where 
μ
j
≡
λ
j
+
+
λ
j
−
; and solving for 
μ
j
=
λ
j
+
+
λ
j
−
 is easier (requires solving a lower-order polynomial) than solving for either 
λ
j
+
 or 
λ
j
−
 separately.

To see this, note that 
χ
C
​
(
λ
)
 is (i) monic, (ii) irreducible over 
ℚ
, and (iii) palindromic (i.e. its coefficients 
a
0
,
…
,
a
4
 satisfy 
a
i
=
a
n
−
i
), so we can write it as

χ
C
​
(
λ
)
=
λ
2
​
Q
​
(
μ
)
μ
≡
λ
+
1
λ
(66)
where

Q
​
(
μ
)
=
μ
2
−
μ
−
4
(67)
is a lower order polynomial with roots

μ
0
=
λ
0
+
+
1
λ
0
+
=
λ
0
+
+
λ
0
−
=
1
+
17
2
>
2
,
μ
1
=
λ
1
+
+
1
λ
1
+
=
λ
1
+
+
λ
1
−
=
1
−
17
2
<
2
.
So this quasicrystal’s fundamental scale factor is the fundamental unit of 
ℚ
​
[
17
]
 (namely, 
4
+
17
).

We can analogously identify the roots 
μ
j
 and field 
K
′
=
ℚ
​
[
μ
0
]
 for 
I
s
,
1
 up to dimensions 
s
+
1
=
10
, as summarized in Table 5. In all cases, 
μ
0
=
λ
0
+
+
λ
0
−
>
2
, while the 
μ
j
=
λ
j
+
+
λ
j
−
<
2
 for 
j
≥
1
. But as we climb up the ladder of dimensions, the relevant field extensions 
K
 and 
K
′
 become of higher and higher degree, with more and more fundamental units. We have only shown the units for the first three cases (the simplest, quadratic cases), but the units in the remaining cases, may be computed from the given information via standard methods of algebraic number theory.

Λ
χ
C
​
(
λ
)
μ
0
≡
λ
0
+
+
λ
0
−
>
2
ℚ
​
(
μ
0
)
Fund. Units
I
2
,
1
−
(
λ
+
1
)
​
(
λ
2
−
4
​
λ
+
1
)
2
+
3
≈
3.73205
ℚ
​
(
3
)
2
±
3
I
3
,
1
λ
2
​
(
μ
2
−
μ
−
4
)
1
2
​
(
1
+
17
)
≈
2.56155
ℚ
​
(
17
)
4
±
17
I
4
,
1
−
λ
2
​
(
λ
+
1
)
​
(
μ
2
−
μ
−
3
)
1
2
​
(
1
+
13
)
≈
2.30277
ℚ
​
(
13
)
1
2
​
(
3
±
13
)
I
5
,
1
λ
3
​
(
μ
3
−
4
​
μ
−
2
)
1
3
1
/
3
​
(
β
6
1
/
3
+
β
6
∗
1
/
3
)
≈
2.21432
(
β
6
=
1
3
​
(
9
+
i
​
111
)
)
⋅
⋅
I
6
,
1
−
λ
3
​
(
λ
+
1
)
​
(
μ
3
−
μ
2
−
3
​
μ
+
1
)
1
3
​
(
1
+
β
7
1
/
3
+
β
7
∗
1
/
3
)
≈
2.17009
(
β
7
=
1
+
3
​
i
​
111
)
⋅
⋅
I
7
,
1
λ
4
​
(
μ
4
−
5
​
μ
2
−
μ
+
4
)
[see below8] 
(
β
8
=
1
2
​
(
1217
+
3
​
i
​
8331
)
)
⋅
⋅
I
8
,
1
−
λ
4
​
(
λ
+
1
)
​
(
μ
4
−
μ
3
−
4
​
μ
2
+
2
​
μ
+
3
)
[see below9] 
(
β
9
=
1
2
​
(
853
+
3
​
i
​
5871
)
)
⋅
⋅
I
9
,
1
λ
5
​
(
μ
2
−
2
)
​
(
μ
3
−
4
​
μ
−
1
)
1
3
​
(
β
10
1
/
3
+
β
10
∗
1
/
3
)
≈
2.11491
,
(
β
10
=
3
2
​
(
9
+
i
​
687
)
)
⋅
⋅
II
9
,
1
λ
5
​
(
μ
5
+
μ
4
−
5
​
μ
3
−
5
​
μ
2
+
4
​
μ
+
3
)
[no closed form for the quintic] = 2.02642	
⋅
⋅
Table 5:The real field extension 
K
′
=
ℚ
​
(
μ
0
)
 for 
I
s
,
1
, up to dimension 
s
+
1
=
10
. We have only given the fundamental units for the simplest (first three) cases; the fundamental units for the remaining cases may be obtained by standard computational methods in algebraic number theory.
References
[1]
N. A’Campo (1976)Sur les valeurs propres de la transformation de coxeter.Inventiones mathematicae 33 (1), pp. 61–67.Cited by: 1st item.
[2]
R. Ammann, B. Grünbaum, and G. C. Shephard (1992)Aperiodic tiles.Discrete & Computational Geometry 8 (1), pp. 1–25.External Links: DocumentCited by: §II.2.
[3]
H. Aoki, S. Iso, H. Kawai, Y. Kitazawa, A. Tsuchiya, and T. Tada (1999)IIB matrix model.Prog. Theor. Phys. Suppl. 134, pp. 47–83.External Links: hep-th/9908038, DocumentCited by: 6th item.
[4]
N. Arkani–Hamed, S. Dimopoulos, and G. Dvali (1998)The Hierarchy Problem and New Dimensions at a Millimeter.Physics Letters B 429 (3-4), pp. 263–272.Cited by: item 2, item 2.
[5]
M. Baake and U. Grimm (2013)Aperiodic order.Vol. 1, Cambridge University Press.Cited by: §I, §II.2, 3rd item, 1st item, 1st item, 2nd item, §III.1.2, §III.1.3, §III.1, §III.3.5, §III.3.5, Figure 11, Figure 11, §IV.3.3.
[6]
M. Baake, J. Hermisson, and P. A. Pleasants (1997)The torus parametrization of quasiperiodic li-classes.Journal of Physics A: Mathematical and General 30 (9), pp. 3029.Cited by: 1st item.
[7]
M. Baake, M. Scholottmann, and P. D. Jarvis (1991)Quasiperiodic tilings with tenfold symmetry and equivalence with respect to local derivability.Journal of Physics A: Mathematical and General 24 (19), pp. 4637.Cited by: §III.3.5, §IV.3.3.
[8]
M. Baake (1999)A guide to mathematical quasicrystals.External Links: math-ph/9901014, LinkCited by: §I, 3rd item.
[9]
Z. K. Baykara, H. Tarazi, and C. Vafa (2025)Quasicrystalline string landscape.Phys. Rev. D 111 (8), pp. 086025.External Links: 2406.00129, DocumentCited by: 5th item.
[10]
F. P. M. Beenker (1982)Algebraic theory of non-periodic tilings of the plane by two simple building blocks: a square and a rhombus, eut report.EUT report 82-WSK-04, Dept. of Mathematics and Computing Science, Eindhoven University of Technology.External Links: LinkCited by: §II.2.
[11]
L. Bindi, W. Kolb, G. N. Eby, P. D. Asimow, T. C. Wallace, and P. J. Steinhardt (2021)Accidental synthesis of a previously unknown quasicrystal in the first atomic bomb test.Proceedings of the National Academy of Sciences 118 (22), pp. e2101350118.External Links: DocumentCited by: §I.
[12]
L. Bindi, M. A. Pasek, C. Ma, J. Hu, G. Cheng, N. Yao, P. D. Asimow, and P. J. Steinhardt (2023)Electrical discharge triggers quasicrystal formation in an eolian dune.Proceedings of the National Academy of Sciences 120 (1), pp. e2215484119.External Links: DocumentCited by: §I.
[13]
L. Bindi, P. J. Steinhardt, N. Yao, and P. J. Lu (2009)Natural quasicrystals.Science 324 (5932), pp. 1306–1309.External Links: DocumentCited by: §I.
[14]
L. Bombelli, J. Lee, D. Meyer, and R. Sorkin (1987)Space-Time as a Causal Set.Phys. Rev. Lett. 59, pp. 521–524.External Links: DocumentCited by: 3rd item.
[15]
L. Boyle, M. Dickens, and F. Flicker (2020)Conformal Quasicrystals and Holography.Phys. Rev. X 10 (1), pp. 011009.External Links: 1805.02665, DocumentCited by: §I, 8th item.
[16]
L. Boyle and J. Kulp (2025)Holographic foliations: Self-similar quasicrystals from hyperbolic honeycombs.Phys. Rev. D 111 (4), pp. 046001.External Links: 2408.15316, DocumentCited by: §I, 8th item.
[17]
J. W. S. Cassels, A. Fröhlich, et al. (1967)Algebraic number theory: proceedings of an instructional conference organized by the london mathematical society (a nato advanced study institute) with the support of the international mathematical union.(No Title).Cited by: §I, §II.5.
[18]
J. H. Conway (1983)The automorphism group of the 26-dimensional even unimodular lorentzian lattice.Journal of Algebra 80 (1), pp. 159–163.Cited by: footnote 7.
[19]
J. H. Conway and N. J. A. Sloane (2013)Sphere Packings, Lattices and Groups.Vol. 290, Springer Science & Business Media.Cited by: 2nd item, §I, §II.1, §II.1.
[20]
H. S. M. Coxeter (1931-04)Groups Whose Fundamental Regions Are Simplexes.Journal of the London Mathematical Society s1-6 (2), pp. 132–136.External Links: ISSN 0024-6107, Document, Link, https://academic.oup.com/jlms/article-pdf/s1-6/2/132/2379423/s1-6-2-132.pdfCited by: §I, §II.2.
[21]
H. S. M. Coxeter (1934)Discrete groups generated by reflections.Annals of Mathematics 35 (3), pp. 588–621.External Links: ISSN 0003486X, LinkCited by: §I, §II.2.
[22]
H. S. M. Coxeter (1935)The complete enumeration of finite groups of the form ri2=(rirj)kij=1.Journal of the London Mathematical Society s1-10 (1), pp. 21–25.External Links: Document, Link, https://londmathsoc.onlinelibrary.wiley.com/doi/pdf/10.1112/jlms/s1-10.37.21Cited by: §I, §II.2.
[23]
T. Damour, M. Henneaux, and H. Nicolai (2002)E(10) and a ’small tension expansion’ of M theory.Phys. Rev. Lett. 89, pp. 221601.External Links: hep-th/0207267, DocumentCited by: 7th item.
[24]
T. Damour, M. Henneaux, and H. Nicolai (2003)Cosmological billiards.Class. Quant. Grav. 20, pp. R145–R200.External Links: hep-th/0212256, DocumentCited by: 7th item.
[25]
T. Damour and M. Henneaux (2001)E(10), BE(10) and arithmetical chaos in superstring cosmology.Phys. Rev. Lett. 86, pp. 4749–4752.External Links: hep-th/0012172, DocumentCited by: 7th item.
[26]
N. Dupuis, L. Canet, A. Eichhorn, W. Metzner, J. M. Pawlowski, M. Tissier, and N. Wschebor (2021)The nonperturbative functional renormalization group and its applications.Phys. Rept. 910, pp. 1–114.External Links: 2006.04853, DocumentCited by: 4th item.
[27]
V. Elser and N. J. Sloane (1987)A highly symmetric four-dimensional quasicrystal.Journal of Physics A: Mathematical and General 20 (18), pp. 6161.Cited by: §II.2.
[28]
F. Esselmann (1996)Über die maximale dimension von lorentz–gittern mit coendlicher spiegelungsgruppe.Journal of Number Theory 61 (1), pp. 103–144.External Links: ISSN 0022-314X, Document, LinkCited by: Appendix A.
[29]
F. Flicker (2018)Time Quasilattices in Dissipative Dynamical Systems.SciPost Phys. 5 (1), pp. 001.External Links: 1707.09371, DocumentCited by: footnote 1.
[30]
L. Friedland and A. Shagalov (2024)Spacetime quasicrystals in bose-einstein condensates.Physical Review Research 6 (2), pp. 023054.Cited by: footnote 1.
[31]
M. Gardner (1977)Extraordinary nonperiodic tiling that enriches the theory of tiles.Scientific American 236 (1), pp. 110–121.Cited by: Figure 1, Figure 1, §I.
[32]
M. Gardner (1997)Penrose tiles to trapdoor ciphers: and the return of dr matrix.Cambridge University Press.Cited by: §II.2.
[33]
M. B. Green, J. H. Schwarz, and E. Witten (1988-07)Superstring Theory Vol. 1: Introduction.Cambridge Monographs on Mathematical Physics, Cambridge University Press.External Links: ISBN 978-0-521-35752-4Cited by: §V.1.
[34]
M. B. Green, J. H. Schwarz, and E. Witten (1988-07)Superstring Theory Vol. 2: Loop Amplitudes, Anomalies and Phenomenology.Cambridge University Press.External Links: ISBN 978-0-521-35753-1Cited by: §V.1.
[35]
B. H. Gross, E. Hironaka, and C. T. McMullen (2009)Cyclotomic Factors of Coxeter Polynomials.Journal of Number Theory 129 (5), pp. 1034–1043.External Links: ISSN 0022-314X, Document, LinkCited by: 1st item.
[36]
B. Grünbaum and G. C. Shephard (1987)Tilings and patterns.Courier Dover Publications.Cited by: §I.
[37]
J. A. Harvey, G. W. Moore, and C. Vafa (1988)QUASICRYSTALLINE COMPACTIFICATION.Nucl. Phys. B 304, pp. 269–290.External Links: DocumentCited by: 5th item.
[38]
G. He, B. Ye, R. Gong, C. Yao, Z. Liu, K. W. Murch, N. Y. Yao, and C. Zu (2025)Experimental realization of discrete time quasicrystals.Physical Review X 15 (1), pp. 011055.Cited by: footnote 1.
[39]
L. S. Hollister, L. Bindi, N. Yao, G. R. Poirier, C. L. Andronicos, G. J. MacPherson, C. Lin, V. V. Distler, M. P. Eddy, A. Kostin, et al. (2014)Impact-induced shock and the formation of natural quasicrystals in the early solar system.Nature Communications 5 (1), pp. 4040.External Links: DocumentCited by: §I.
[40]
J. E. Humphreys (1990)Reflection groups and coxeter groups.Cambridge Studies in Advanced Mathematics, Cambridge University Press.External Links: DocumentCited by: §I, §II.2, §II.2, §II.2, §II.4, 2nd item, item 2, §IV.2.2.
[41]
J. E. Humphreys (2013)Introduction to lie algebras and representation theory.Graduate Texts in Mathematics, Vol. 290, Springer New York, NY.Cited by: footnote 3.
[42]
N. Ishibashi, H. Kawai, Y. Kitazawa, and A. Tsuchiya (1997)A Large N reduced model as superstring.Nucl. Phys. B 498, pp. 467–491.External Links: hep-th/9612115, DocumentCited by: 6th item.
[43]
V. G. Kac (1990)Infinite-dimensional lie algebras.Cambridge university press.Cited by: footnote 3.
[44]
I. Kaplinskaja and E. Vinberg (1978)On the groups o18, 1 (z) and o19, 1 (z).Doklady Akademii Nauk SSSR 238, pp. 1273–1275.Cited by: 4th item, Appendix A, Appendix A, §IV.1.2.
[45]
A. Kleinschmidt and H. Nicolai (2015)Standard model fermions and K (E10).Phys. Lett. B 747, pp. 251–254.External Links: 1504.01586, DocumentCited by: 7th item.
[46]
S. Lang (1994)Algebraic number theory.Vol. 110, Springer Graduate Texts In Mathematics.Cited by: §I, §II.5.
[47]
D. Levine and P. J. Steinhardt (1986-07)Quasicrystals. i. definition and structure.Phys. Rev. B 34, pp. 596–616.External Links: Document, LinkCited by: footnote 5.
[48]
Z. Li and L. Boyle (2024)The penrose tiling is a quantum error-correcting code.External Links: 2311.13040, LinkCited by: §I, 8th item.
[49]
C. T. McMullen (2002)Coxeter Groups, Salem Numbers and the Hilbert Metric.Publications Mathématiques de l’IHÉS 95, pp. 151–183.Cited by: §II.2, §II.2, 1st item.
[50]
K. A. Meissner and H. Nicolai (2025)Standard model symmetries and K(E10).JHEP 08, pp. 054.External Links: 2503.13155, DocumentCited by: 7th item.
[51]
J. Meyer (1977)Präsentation der einheitengruppe der quadratischen formf (x)=- x 0 2+ x 1 2+…+ x 18 2.Archiv der Mathematik 29 (1), pp. 261–266.Cited by: Appendix A.
[52]
G. Moore (1993)Finite in all directions.External Links: hep-th/9305139, LinkCited by: §I, §V.1.1.
[53]
V. Mukhanov (2005)Physical foundations of cosmology.Cambridge university press.Cited by: item 1.
[54]
K. Mukunda (2007)Pisot and Salem Numbers from Polynomials of Height One.Ph.D. Thesis, Dept. of Mathematics-Simon Fraser University.Cited by: 1st item.
[55]
E. Newman and R. Penrose (1962)An Approach to gravitational radiation by a method of spin coefficients.J. Math. Phys. 3, pp. 566–578.External Links: DocumentCited by: 2nd item.
[56]
M. Niedermaier and M. Reuter (2006)The Asymptotic Safety Scenario in Quantum Gravity.Living Rev. Rel. 9, pp. 5–173.External Links: DocumentCited by: 4th item.
[57]
F. Pastawski, B. Yoshida, D. Harlow, and J. Preskill (2015)Holographic quantum error-correcting codes: Toy models for the bulk/boundary correspondence.JHEP 06, pp. 149.External Links: 1503.06237, DocumentCited by: 8th item.
[58]
R. Penrose (1974)The role of aesthetics in pure and applied mathematical research.Bull. Inst. Math. Appl. 10, pp. 266–271.Cited by: Figure 1, Figure 1, §I, §II.2.
[59]
J. Polchinski (2007-12)String theory. Vol. 1: An introduction to the bosonic string.Cambridge Monographs on Mathematical Physics, Cambridge University Press.External Links: Document, ISBN 978-0-511-25227-3, 978-0-521-67227-6, 978-0-521-63303-1Cited by: §V.1.
[60]
J. Polchinski (2007-12)String theory. Vol. 2: Superstring theory and beyond.Cambridge Monographs on Mathematical Physics, Cambridge University Press.External Links: Document, ISBN 978-0-511-25228-0, 978-0-521-63304-8, 978-0-521-67228-3Cited by: §V.1.
[61]
J. Serre (1973)A course in arithmetic.Vol. 7, Springer-Verlag.Cited by: §I, §II.5.
[62]
D. Shechtman, I. Blech, D. Gratias, and J. W. Cahn (1984-11)Metallic phase with long-range orientational order and no translational symmetry.Phys. Rev. Lett. 53, pp. 1951–1953.External Links: Document, LinkCited by: §I.
[63]
S. Surya (2019)The causal set approach to quantum gravity.Living Rev. Rel. 22 (1), pp. 5.External Links: 1903.11544, DocumentCited by: 3rd item.
[64]
(. taken from) S. W. Hawking (2001)The universe in a nutshell.Cited by: Figure 13, Figure 13.
[65]
S. I. Vacaru (2018)Space-time quasicrystal structures and inflationary and late time evolution dynamics in accelerating cosmology.Classical and Quantum Gravity 35 (24), pp. 245009.Cited by: footnote 1.
[66]
É. B. Vinberg (1967)Discrete Groups Generated by Reflections in Lobachevsky Spaces.Mathematics of the USSR-Sbornik 1 (3), pp. 429.Cited by: Appendix A, §IV.1.2.
[67]
È. B. Vinberg (1972)On Groups of Unit Elements of Certain Quadratic Forms.Mathematics of the USSR-Sbornik 16 (1), pp. 17.Cited by: Appendix A, §IV.1.2.
[68]
É. B. Vinberg (1975)Some Arithmetical Discrete Groups in Lobachevsky Spaces.Discrete subgroups of Lie groups and applications to moduli, pp. 328–348.Cited by: 2nd item, 2nd item, Appendix A, Appendix A, §IV.1.2, §IV.1.2.
[69]
S. Weinberg (1976-08)Critical Phenomena for Field Theorists.In 14th International School of Subnuclear Physics: Understanding the Fundamental Constitutents of Matter,External Links: DocumentCited by: 4th item.
[70]
S. Weinberg (1980)Ultraviolet Divergences in Quantum Theories of Gravitation.In General Relativity: An Einstein Centenary Survey,pp. 790–831.Cited by: 4th item.
[71]
S. Weinberg (2008)Cosmology.OUP Oxford.Cited by: item 1.
