## **Spacetime Quasicrystals** 

Latham Boyle 

_Higgs Centre for Theoretical Physics, University of Edinburgh, UK Perimeter Institute for Theoretical Physics, Waterloo, Ontario, Canada_ 

Sotirios Mygdalas 

_Perimeter Institute for Theoretical Physics, Waterloo, Ontario, Canada Department of Physics & Astronomy, University of Waterloo, Waterloo, Ontario, Canada_ (Dated: February 13, 2026) 

Self-similar quasicrystals (like the famous Penrose and Ammann-Beenker tilings) are exceptional geometric structures in which long-range order, quasi-periodicity, non-crystallographic orientational symmetry, and discrete scale invariance are tightly interwoven in a beautiful way. In this paper, we show how such structures may be generalized from Euclidean space to Minkowski spacetime. We construct the first examples of such _Lorentzian quasicrystals_ (the spacetime analogues of the Penrose or Ammann-Beenker tilings), and point out key novel features of these structures (compared to their Euclidean cousins). We end with some (speculative) ideas about how such spacetime quasicrystals might relate to reality. This includes an intriguing scenario in which our infinite (3 + 1)D universe is embedded (like one of our spacetime quasicrystal examples) in a particularly symmetric (9 + 1)D torus _T_[9] _[,]_[1] (which was previously found to yield the most symmetric toroidal compactification of the superstring). We suggest how this picture might help explain the mysterious seesaw relationship _M_ Pl _M_ vac _≈ M_ EW[2][between][the][Planck,][vacuum][energy,][and][electroweak][scales][(] _[M]_[Pl][,] _[M]_[vac][,] _[M]_[EW][).] 

||**CONTENTS**||1. The Lattice Λ|19|
|---|---|---|---|---|
||||2. The Non-Crystallographic Symmetry|19|
|I.|Introduction|1|3. The Window|19|
||||C. Other implications|20|
|II.|Background Material|3|1. Point Set, But No Tiling|20|
||A. Lattices|3|2. No Preferred Window Size|20|
||B. Coxeter Theory|4|3. No Local Scale Invariance|20|
||C. Symmetries of Lattices|7|4. Self-Duality and Global Scale-invariance|20|
||D. Coxeter Elements|8|D. Examples of Spacetime Quasicrystals|20|
||E. Algebraic Number Theory|8|1. Example 1: (1 + 1)-dimensional||
||||Quasicrystals from I3_,_1|20|
|III.|Quasicrystals in Euclidean Space|9|2. Example 2: (3 + 1)-dimensional||
||A. The Cut and Project (“C&P”) Scheme|9|Quasicrystals from II9_,_1|21|
||1. Construction|9|||
||2. Difraction Pattern|10|V. Spacetime Quasicrystals: Physical Speculations|23|
||3. Self-Dual Quasicrystals|11|A. The Universe in a Nutshell|23|
||B. The Symmetric C&P (“sC&P”) Scheme|11|1. Classical Picture: Irrational Spacetime|23|
||1. Construction|11|2. Hierarchy Puzzles: Cartoon Picture|24|
||2. Example 1: Ammann-Beenker Tiling|12|3. Hierarchy Puzzles: Seesaw Mechanism|25|
||3. Example 2: Self-Dual Variant|13|B. Other Speculations and Suggestions|26|
||C. Symmetries of Quasicrystals|13|||
||1. The Torus Parametrization|13|Acknowledgments|27|
||2. (Quasi-)Translational Invariance<br>3. (Quasi-)Orientational Invariance|13<br>13|A. Refection Symmetries of Odd Self-Dual||
||4. (Quasi-)Scale Invariance|14|Lorentzian Lattices _Is,_1|27|
||5. Local Scale Invariance|14|||
||6. Global Scale Invariance|15|B. Scale Factors as Algebraic Numbers|29|
|IV.|Spacetime Quasicrystals: Formalism, Examples|16|References|32|
||A. Mathematical Preliminaries|16|||
||1. Lorentzian Lattices|16|||
||2. Symmetries of Lorentzian Lattices|16|**I.**<br>**INTRODUCTION**||
||3. Hyperbolic Coxeter Eigensystems, Salem||||
||Numbers, and Newman-Penrose Frames|17|Self-similar quasicrystals (like the Penrose tiling [1,|2]|
||B. Spacetime C&P Scheme|19|in Fig. 1) are mathematical structures whose beautiful||



Self-similar quasicrystals (like the Penrose tiling [1, 2] in Fig. 1) are mathematical structures whose beautiful 

2 

**==> picture [41 x 35] intentionally omitted <==**

**==> picture [87 x 258] intentionally omitted <==**

FIG. 1: Left: a patch of the Penrose tiling [1] given by rhombs in purple, underlaid by its “inflation” in pink. Right top: the thin (red) and thick (blue) Penrose rhombs, along with their edge-matching rules and inflation rules. Right bottom: Conway’s version of the tiles: “darts” (red) and “kites” (blue) are given with their inflation rules. The two versions are equivalent since tilings built from kites and darts are mutually locally derivable from tilings by rhombs. For an introduction to the Penrose tiling, see Ref. [2]. 

and unexpected properties have fascinated mathematicians since their discovery in the 1970s [2–5]. Among many other fascinating features, they: (i) are intrinsically non-periodic, yet perfectly long-range ordered (with a pure-point diffraction spectrum, like a crystal); (ii) have a “non-crystallographic” orientational symmetry – too large to be compatible with any periodic pattern; and (iii) embody a kind of discrete scale-invariance or selfsimilarity that is also impossible in a periodic pattern. Moreover, these three features are tightly intertwined – a manifestation of the deep connections between the geometry of lattices [6], Coxeter’s theory of reflection symmetry [7–10], and algebraic number theory [11–13]. 

Such patterns were initially of interest to mathematicians, but beautiful mathematical ideas often manage to find a place in the real world! In the 1980s, these patterns turned out to be the blueprints for a new class of materials (quasicrystals), first discovered in the lab [14], and later found to also occur naturally [15] (forming _e.g._ in the birth of the Solar System [16], in lightning strikes [17], and in the first atomic bomb test [18]). More recently, they have also appeared in other, completely different situations: as the blueprints for quantum error correcting codes [19], and in the context of discretizing scale-invariant/conformally-invariant systems and “discrete holography” [20, 21], all of which suggests a possible connection to quantum gravity. 

Motivated both by these physical connections, and also by pure mathematical interest, in this paper we show how self-similar quasicrystals may be naturally generalized from Euclidean _space_ to Minkowski _spacetime_ ; and we construct the first examples of such _Lorentzian quasicrystals_ (essentially the spacetime analogues of Euclidean quasicrystals like the Penrose tiling or the AmmannBeenker tiling).[1] We point out key novel features of these objects (compared to their Euclidean cousins), and end with some (speculative) ideas about how such spacetime quasicrystals might relate to reality. 

A summary of the paper is as follows: 

In Sec. II, we introduce some background about lattices and their symmetries, Coxeter’s general theory of reflection groups, and algebraic number theory. 

In Sec. III, as a warm-up for spacetime, we first develop the theory of quasicrystals in ordinary Euclidean space. After reviewing the standard “cut-and-project” (C&P) scheme (for constructing a quasicrystal by taking 

> 1 We draw the reader’s attention to previous references [22–25] that have studied dynamical/physical models that they dub “time quasicrystals” or “spacetime quasicrystals.” These are something different from the spacetime patterns constructed in present paper, in which quasi-periodicity, non-crystallographic orientational symmetry, and discrete self-similarity are intrinsically knit together as in the Penrose or Ammann-Beenker tilings. 

3 

an irrationally-sloped “ _cut_ ” through a higher-dimensional lattice, and _projecting_ nearby lattice points onto the cut), we describe a variant of particular interest, which we call the “ _symmetric_ cut-and-project” (sC&P) scheme, in which quasi-periodicity, non-crystallographic symmetry, and discrete scale-invariance are intrinsically interwoven in the desired fashion (as in the Penrose or Ammann-Beenker tilings). Whereas the most standard C&P scheme uses a “window” to choose lattice points near the cut, we also discuss a more general C&P scheme based on a “weighting function” (which weights different points differently, according to their distance from the cut), and this allows us to define “self-dual” and “globally-scale-invariant” quasicrystals (this will be important when we turn to Lorentzian quasicrystals.) To illustrate all of this, we use sC&P to construct the standard Ammann-Beenker tiling, as well as its self-dual variant (see Fig. 7). We end by discussing the types of (quasi)symmetries/dualities that sC&P quasicrystals have, and delineating two distinct types of scale invariance (“local” and “global”). 

This section is mainly a review, although the reader may find certain aspects of our formulation novel or helpful, as it has been designed (i) to clarify the logical connection between quasi-periodicity, non-crystallographic symmetry and discrete self-similarity or scale-invariance; and (ii) relatedly, to make the generalization from Euclidean to Lorentzian spacetime simple and natural (and, to our knowledge, our notions of self-dual and globallyscale-invariant quasicrystals are also new.) 

In Sec. IV, we are finally ready to extend our discussion to spacetime. First, in Sec. IV A, we introduce Lorentzian lattices ( _i.e._ lattices in Minkowski spacetime) and their reflection symmetries, focusing on the key novel features compared to lattices in Euclidean space. Then in Sec. IV B, we explain how the sC&P algorithm may be naturally extended to spacetime. Crucially, the quasicrystal’s non-crystallographic orientational symmetry is now a dramatically larger (in fact infinite!) group, and consequently, the sC&P window (or weighting function) must also be much more symmetric. In Sec. IV C, we discuss further consequences of this fact: spacetime quasicrystals are a symmetric point set without an associated symmetric tiling; and they do not have local scale invariance, but instead can have global scale invariance or self-duality. Then, in Sec. IV D, we construct the first two examples of such spacetime quasicrystals: (i) the 1 + 1 dimensional (self-dual or globally-scale-invariant) spacetime quasicrystal obtained from the (3 + 1) dimensional odd self-dual Lorentzian lattice I3 _,_ 1, and (ii) the four particularly interesting 3 + 1 dimensional (self-dual or globally-scale-invariant) spacetime quasicrystals obtained from the remarkable (9+1) dimensional even selfdual Lorentzian lattice II9 _,_ 1. 

In Sec. V, we present some (speculative) ideas about how such spacetime quasicrystals might relate to reality. 

Sec. V A is devoted to one such speculation: In Ref. [26], Moore pointed out that the most symmetric 

toroidal compactification of the superstring was obtained by curling all 10 dimensions of spacetime (including time) into a particularly symmetric torus _T_[9] _[,]_[1] obtained by modding out (9+1)D Minkowski space by the remarkable (9+1)D even self-dual lattice II9 _,_ 1: _T_[9] _[,]_[1] = R[9] _[,]_[1] _/_ II9 _,_ 1. At the time, it seemed that this 10D torus couldn’t have anything to do with the real world and was of purely academic interest (as it seemed to have closed time like curves, and lack our 3+1 macroscopic dimensions). However, we explain how the quasicrystal construction in Sec. IV D 2 suggests a potential way around this conclusion: the most symmetric embeddings of (3 + 1)D Minkowski spacetime R[3] _[,]_[1] in the 10D torus _T_[9] _[,]_[1] are _irrationally-sloped_ with respect to the torus, so that R[3] _[,]_[1] wraps around and around the torus, densely filling it, without ever intersecting itself. An observer confined to this R[3] _[,]_[1] would regard themselves as living in infinite 4D Minkowski spacetime, despite the fact that this spacetime is embedded in the completely compactified 10D spacetime torus _T_[9] _[,]_[1] (the universe in a nutshell!). Moreover, we explain some (very tentative) arguments suggesting that this scenario might even be a helpful starting point for explaining the mysteriously large hierarchies between the Planck scale _M_ Pl, the electroweak scale _M_ EW and the vacuum energy scale _M_ vac ( _M_ Pl _≫ M_ EW _≫ M_ vac), as well as the seesaw relationship they are observed to obey ( _M_ Pl _M_ vac _≈ M_ EW[2][).] 

Sec. V B points out various other speculations and suggestions for why spacetime quasicrystals may be useful as a tool for discretizing/studying a variety of (nearly) scaleinvariant physical systems of interest; and how they may connect to (or be useful in) other approaches to studying quantum gravity. 

Finally, two appendices contain more technical results: 

Appendix A summarizes Vinberg’s analysis of the reflection symmetries of self-dual Lorentzian lattices (since some of Vinberg’s relevant papers are hard to obtain, have not been translated into English, and also contain potentially-confusing typos in their Coxeter-Dynkin diagrams, which we correct). 

Appendix B explains how the scale factors characterizing the discrete scale invariance of a quasicrystal are related to the units of an associated algebraic number field, and tabulates these number fields for the self-dual Lorentzian lattices up to dimension 10. 

## **II. BACKGROUND MATERIAL** 

We begin in this section by reviewing some useful background material about mathematical lattices, Coxeter’s theory of reflection groups, and algebraic number theory. 

## **A. Lattices** 

In this subsection we give a brief summary of some of the key properties of mathematical lattices we will need 

4 

in this paper. For more details see [6]. 

Let _{_ **b** _i}_ ( _i_ = 1 _, . . . , d_ ) be a basis for _V_ = R _[d]_ . The Z-span of _{_ **b** _i}_ is a _d_ -dimensional **lattice** Λ _∈ V_ , _i.e._ Λ is the set of points in R _[d]_ given by 

**==> picture [181 x 31] intentionally omitted <==**

Note that the choice of lattice basis _{_ **b** _i}_ is not unique: another basis _{_ **b** _[′] i[}]_[generates][the][same][lattice][Λ][if][and] only if it is related to _{_ **b** _i}_ by **b** _[′] i_[=] _[ M][ij]_ **[b]** _[j]_[,][where] _[M][ij][∈]_ GL( _d,_ Z) is an integer _d × d_ matrix with determinant _±_ 1. We let Λ **[t]** denote the same lattice Λ translated (relative to the origin of R _[d]_ ) by the vector **t** _∈_ R _[d]_ : 

**==> picture [191 x 31] intentionally omitted <==**

The _d_ -dimensional parallelotope _τ_ with edges **b** _i_ 

**==> picture [185 x 31] intentionally omitted <==**

is called a **unit cell** for the lattice (since every point in the lattice is related to a unique point in the fundamental domain by translation by an integer linear combination of the basis vectors). In other words, _τ_ = R _[d] /_ Λ. 

We will regard R _[d]_ as a _d_ -dimensional vector space _V_ equipped with a real-valued inner product _⟨·, ·⟩_ .[2] Since the inner product is positive definite, we can choose an orthonormal basis (or “Cartesian basis”) _{_ **e** _α}_ for _V_ with 

**==> picture [199 x 13] intentionally omitted <==**

where _δαβ_ is the Kronecker delta. 

Given any Λ, we can define its **dual lattice** Λ _[∗]_ as the set of all vectors that have integer inner product with any point in Λ: 

**==> picture [202 x 11] intentionally omitted <==**

We say Λ is an **integer lattice** if the inner product of any two vectors in the lattice is an integer 

**==> picture [180 x 12] intentionally omitted <==**

Note that if Λ is an integer lattice it is a subset of its dual lattice (Λ _⊆_ Λ _∗_ ). 

We say Λ is a **unimodular lattice** if its unit cell _τ_ has unit volume; or, in other words, if the _d × d_ matrix whose columns are the basis vectors **b** _i_ has: 

**==> picture [155 x 11] intentionally omitted <==**

> 2 In Sec. IV, in order to pass from space to spacetime, we will generalize _⟨·, ·⟩_ from a (positive definite) inner product to a (indefinite) non-degenerate bilinear form. 

We say Λ is **self-dual** if it is the same as its dual lattice 

**==> picture [141 x 11] intentionally omitted <==**

Λ is self-dual if and only if it is integer and unimodular. 

A self-dual lattice Λ is **even** or **Type II** if the inner product of any two points in Λ is an _even_ integer; otherwise, it is **odd** or **Type I** . 

Self-dual lattices are relatively rare: Euclidean selfdual lattices have been classified up to dimension _d_ = 25 and are summarized in Table 2.2 in [6]. Type I lattices exist in all dimensions: up to _d_ = 8, the only Type I lattice is the hypercubic lattice Z _[d]_ ; for _d ≥_ 9 a second lattice _E_ 8 _⊗_ Z _[d]_ appears; in _d_ = 12 there is a third lattice _D_ 12[+][;][and][the][number][increases][in][higher][dimensions.] 

Type II lattices have especially remarkable properties and are even rarer: they only occur when the dimension _d_ is a multiple of 8. In the lowest dimension ( _d_ = 8) the unique Type II lattice the _E_ 8 root lattice. Next, in _d_ = 16, there are two such lattices: _E_ 8 _⊕ E_ 8 and the _SO_ (16) root lattice _D_ 16[+][.] Then, in _d_ = 24, there are 24 such lattices, including one particularly remarkable lattice with no roots (the Leech lattice). And in higher dimensions ( _d_ = 32 _,_ 40 _, . . ._ ) the number grows rapidly. 

In Sec. IV, we will see there is a much simpler classification of self-dual lattices in spacetime and, more generally, in spaces with indefinite signature ( _p, q_ ). 

## **B. Coxeter Theory** 

In this subsection, we briefly summarize some basic notions of Coxeter’s theory of reflection groups [7–10, 27]. 

Consider the vector space _V_ = R _[d]_ equipped with the (positive-definite) inner product _⟨·, ·⟩_ . In the basis _{_ **v** _µ}_ ( _µ_ = 1 _, . . . , d_ ), the metric is a symmetric, positivedefinite matrix _gµν_ = _⟨_ **v** _µ|_ **v** _ν⟩_ . 

Now consider a codimension-one hyperplane through the origin in _V_ (a mirror _M_ ), with normal vector **r** = _r[µ]_ **v** _µ_ (its root). Reflection through _M_ corresponds to the linear map 

**==> picture [163 x 25] intentionally omitted <==**

In the basis _{_ **v** _µ}_ , this is described by _x[µ] → R[µ] ν[x][ν]_[with] the reflection matrix 

**==> picture [166 x 21] intentionally omitted <==**

where, throughout this paper, we use the standard physics notation where Greek indices are lowered and raised using the metric _gµν_ and its inverse _g[µν]_ , respectively, the “Einstein summation convention” in which a pair of repeated indices (one up and one down) are implicitly summed from 1 to _d_ , and _r_[2] _≡⟨_ **r** _,_ **r** _⟩_ = _r[µ] rµ_ . Note that the matrix _R[µ] ν_[squares][to][the][identity][matrix] 

**==> picture [141 x 13] intentionally omitted <==**

5 

**==> picture [91 x 103] intentionally omitted <==**

**==> picture [107 x 96] intentionally omitted <==**

**==> picture [93 x 97] intentionally omitted <==**

**==> picture [107 x 96] intentionally omitted <==**

FIG. 2: The Coxeter-Dynkin diagrams for the irreducible Coxeter groups of finite/spherical type (left panel) and affine/planar type (right panel). The non-crystallographic cases ( _H_ 4, _H_ 3 and _I_ 2 _[n]_[)][are][grouped][in][the][box][at][lower] left. Each affine diagram (at right) may be obtained by adding a single “extending root” to the corresponding finite crystallographic diagram (at left); or, alternatively, by removing a single extending node (any of the black nodes) from any affine diagram (at right) we obtain the corresponding finite crystallographic diagram (at left). 

If two different mirrors _Mi_ and _Mj_ meet at an angle _π/mij_ ( _mij ∈_ Z[+] ), so that their roots **r** _i_ and **r** _j_ satisfy 

**==> picture [171 x 26] intentionally omitted <==**

the corresponding reflection matrices _Ri_ and _Rj_ satisfy 

**==> picture [157 x 11] intentionally omitted <==**

A group that is generated by successive reflections in such mirrors is a **reflection group** . 

A **Coxeter group** _G_ is an abstraction and generalization of a reflection group: it is a group generated by _n_ generators _S_ = _{R_ 1 _, . . . , Rn}_ , subject to the relations ( _RiRj_ ) _[m][ij]_ = 1, where _mij_ is a symmetric integer _n × n_ matrix ( _mij_ = _mji, mij ∈_ Z), with _mii_ = 1 along the diagonal, and _mij >_ 1 off the diagonal ( _i.e._ when _i ̸_ = _j_ ). The pair ( _G, S_ ) is called a **Coxeter system** . The matrix _mij_ is called the **Coxeter matrix** , and the corresponding reflections _Ri_ , mirrors _Mi_ , and roots **r** _i_ ( _i_ = 1 _, . . . , n_ ) are called the **fundamental reflections** , **fundamental mirrors** , and **fundamental roots** , respectively. The number _n_ of fundamental roots is called the **rank** of _G_ . 

So a Coxeter group is specified entirely by its Coxeter matrix _mij_ , which is conveniently summarized by a **Coxeter diagram** (or **Coxeter-Dynkin diagram** ) in which we draw _n_ dots – one for each fundamental reflection (or mirror, or root) – and then draw a line between each pair of distinct dots _i_ and _j_ , labelled by the corresponding integer _mij_ . For convenience, we then adopt the further standard conventions: if _mij_ = 2 we omit both the line and its integer label; if _mij_ = 3 we draw a single line and suppress the label; if _mij_ = 4 we draw a double line and suppress the label; and if the line connects a long root to a short root, we indicate this by adding an arrow to the line pointing to the short root. 

A Coxeter group is **irreducible** (resp. **reducible** ) if its Coxeter diagram is _connected_ (resp. _disconnected_ ). Any reducible Coxeter group naturally decomposes into a product of irreducible Coxeter groups (corresponding to the connected pieces of its Coxeter diagram). 

A Coxeter group has an associated **geometric representation** in the vector space _V_ = R _[n]_ spanned by the fundamental roots _{_ **r** 1 _, . . . ,_ **r** _n}_ : if we take _V_ to have a symmetric bilinear form _B_ ( **v** _,_ **w** ) such that 

**==> picture [170 x 22] intentionally omitted <==**

then the generator _Ri_ is represented by the reflection 

**==> picture [177 x 11] intentionally omitted <==**

(Note that vector **r** _i_ is reversed by _Ri_ , while the hyperplane orthogonal to **r** _i_ is fixed pointwise by _Ri_ .) The _n × n_ **Schläfli matrix** _Sij_ is twice the bilinear form _B_ , expressed in the root basis: 

**==> picture [161 x 21] intentionally omitted <==**

Let _Sij_ have _p_ positive and _q_ negative eigenvalues: we say it has signature _{p, q}_ . (Note that _p_ + _q ≤ n_ since _Sij_ may also have some zero eigenvalues.) 

Using the terminology conventions in [27], irreducible Coxeter groups may be classified into one of four types according to the signature of _Sij_ 

- **Spherical** : if _{p, q}_ = _{n,_ 0 _}_ ( _i.e._ if all eigenvalues of _Sij_ are positive); 

- **Affine** : if _{p, q}_ = _{n −_ 1 _,_ 0 _}_ ( _i.e._ if all eigenvalues of _Sij_ are positive, except one which vanishes); 

- **Hyperbolic** : if _{p, q}_ = _{p,_ 1 _}_ ( _i.e._ if exactly one eigenvalue of _Sij_ is negative); 

- **Higher-rank** : if _q ≥_ 2 ( _i.e._ if at least two eigenvalues of _Sij_ are negative). 

From a geometrical perspective, we can think about the spherical, affine, and hyperbolic Coxeter groups as reflection groups in the _k_ -dimensional maximallysymmetric space _Y[k]_ of positive, zero or negative curvature, respectively – _i.e._ the _k_ -dimensional sphere _S[k]_ , 

6 

**==> picture [155 x 155] intentionally omitted <==**

**==> picture [155 x 154] intentionally omitted <==**

**==> picture [163 x 163] intentionally omitted <==**

FIG. 3: The “Coxeter complex” showing mirrors (geodesic curves) and images of the fundamental domain (triangular regions) for various Coxeter groups: left: the spherical (finite) [5 _,_ 3] (icosahedral) group; center: the affine (planar) [6 _,_ 3] group; right: the hyperbolic [6 _,_ 4] group. 

_k_ -dimensional Euclidean space _E[k]_ , or _k_ -dimensional hyperbolic space _H[k]_ , respectively (see Fig. 3: left, center and right panels, respectively). For spherical and affine Coxeter groups, we have _k_ = _n −_ 1. In the spherical case, we can think of the _k_ -dimensional sphere _S[k]_ as embedded as the surface ( _X_[0] )[2] + ( _X_[1] )[2] + _. . ._ + ( _X[k]_ )[2] = 1 in Euclidean space _E[k]_[+1] ; and the mirrors as _k_ -dimensional hyperplanes passing through the origin of _E[k]_[+1] and intersecting the _S[k]_ along “great” ( _k −_ 1)-dimensional spheres _S[k][−]_[1] , so that the reflections across these hyperplanes in _E[k]_[+1] naturally induce corresponding reflections across the ( _k −_ 1)-spheres _S[k][−]_[1] in _S[k]_ . For hyperbolic Coxeter groups, we have _k_ = _p_ . We can think of the _k_ - dimensional hyperbolic space _H[k]_ as the upper ( _X_[0] _>_ 0) sheet of the hyperboloid _−_ ( _X_[0] )[2] +( _X_[1] )[2] + _. . ._ +( _X[k]_ )[2] = _−_ 1 in Minkowski space _M[k]_[+1] ; and the mirrors as _n_ - dimensional hyperplanes passing through the origin of _M[k]_[+1] and intersecting the _H[k]_ along ( _k −_ 1)-dimensional hyperbolic spaces _H[k][−]_[1] , so that the reflections across these hyperplanes in _M[k]_[+1] naturally induce corresponding reflections across the _H[k][−]_[1] in _H[k]_ (see Sec. IV). 

If we draw all the mirrors in a given reflection group _G_ , they divide up the space _Y[k]_ into a set of congruent convex **fundamental domains** , which together form a tessellation _T_ of _Y[k]_ . If we pick one such fundamental domain (or **Coxeter polytope** ) Γ, the fundamental roots are the outward pointing normal vectors to its bounding mirror “faces” (or the hyperplanes defining them). So the corresponding Coxeter diagram specifies the shape of the fundamental domain Γ: the number of its faces, and the angle at which each pair of faces meets (see Fig. 3). And the symmetries of the Coxeter diagram reflect symmetries of the Coxeter polytope itself: _e.g._ the Z2 symmetry of the _An_ , _Dn_ and _E_ 6 graphs, or the larger _S_ 3 symmetry of the _D_ 4 graph which gives rise to the famous **triality symmetry** of the so(8) Lie algebra. Given a choice of fundamental domain Γ, successive reflections through its faces can map it to any other copy of Γ in the tessella- 

tion _T_ of _Y[k]_ , so that the “tiles” in _T_ are in one-to-one correspondence with the elements in the group _G_ . 

The spherical Coxeter groups have been completely classified (see the left panel of Fig. 2); and, moreover, Coxeter showed that these are precisely the _finite_ Coxeter groups. The affine Coxeter groups have also been completely classified (see the right panel of Fig. 2). The hyperbolic Coxeter groups have not been classified, although the hyperbolic reflection groups whose fundamental domains are simplices _have_ been classified (see Secs. 6.8 & 6.9 and Figs. 2 & 3 in [10]). Vinberg found additional hyperbolic reflection groups (with non-simplicial fundamental domains) by studying the reflection symmetries of Lorentzian lattices (see Sec. IV and App. A). 

A Coxeter group is **crystallographic** if its geometric representation in _V_ = R _[n]_ (the space spanned by the fundamental roots) can stabilize a lattice Λ in _V_ ( _i.e._ the Z-span of some basis of _V_ ). Otherwise it is **noncrystallographic** . A necessary and sufficient condition for a Coxeter group to be crystallographic is that: (i) all of the edges in its Coxeter diagram are labelled by 2, 3, 4, 6, or _∞_ ; and (ii) for each circuit (closed loop) in the Coxeter diagram, the number of edges labelled 4 (resp. 6) around the circuit is even (see Sec. 6.6 in [10]). 

The _crystallographic_ finite/spherical groups are closely related to affine groups: each affine diagram may be obtained by adding a single “extending node” to one of the crystallographic finite groups (see Fig. 2). The affine diagrams describe the full reflection symmetries of some periodic pattern in Euclidean space R _[n]_ , while the _crystallographic_ finite/spherical diagrams arise as the point subgroups of those periodic patterns that fix a point where _n −_ 1 of the mirrors cross.[3] 

> 3 The crystallographic finite Coxeter groups (and their associated Coxeter-Dynkin diagrams) also play a fundamental role in the 

7 

By contrast, the _non-crystallographic_ finite/spherical groups are those that _do not_ arise as the point groups within a larger periodic pattern. From Fig. 2, the only finite irreducible non-crystallographic Coxeter groups occur in two dimensions ( _I_ 2 _[n]_[,][the][symmetries][of][a][regu-] lar _n_ -gon, with _n_ = 2 _,_ 3 _,_ 4 _,_ 6), three dimensions ( _H_ 3, the symmetries of the icosahedron) or four dimensions ( _H_ 4, the symmetries of the 600-cell, the four-dimensional analogue of the icosahedron). These non-crystallographic groups play an important role in the theory of quasiperiodic tilings and quasicrystals, where they govern the orientational symmetries of such structures: _e.g._ the 2D Penrose tiling (with decagonal orientational symmetry _I_ 2[10][)][[][1][,][30][],][the][2D][Ammann-Beenker][tiling][(with][octag-] onal symmetry _I_ 2[8][)][[][31][,][32][],][various][3D][quasicrystals][and] tilings (with icosahedral symmetry _H_ 3) [5], and the 4D Elser-Sloane quasicrystal (with symmetry _H_ 4) [33]. 

One way to obtain a non-crystallographic Coxeter subgroup _H_ of a Coxeter group _G_ is by **folding** its Dynkin diagram. This is a process where we partition the fundamental generators of _G_ into subsets, where all the generators in a given subset commute with one another; and then, for each subset, we take the product of all the generators in that subset, and regard that product as a new fundamental generator (see also [34]). For example (see the upper left of Fig. 4), if we partition the 8 generators _{R_ 1 _, . . . , R_ 8 _}_ of _E_ 8 into four subsets; _{R_ 4 _, R_ 8 _}_ , _{R_ 3 _, R_ 5 _}_ , _{R_ 2 _, R_ 6 _}_ , _{R_ 1 _, R_ 7 _}_ , and use these subsets to define the new generators _ρ_ 1 = _R_ 4 _R_ 8, _ρ_ 2 = _R_ 3 _R_ 5, _ρ_ 3 = _R_ 2 _R_ 6 and _ρ_ 4 = _R_ 1 _R_ 7, we find that the _ρi_ ’s obey the Coxeter relations of non-crystallographic Coxeter subgroup _H_ 4 _∈ E_ 8. Fig. 4 illustrates some important examples in which finite Coxeter groups are folded to obtain their non-crystallographic subgroups. These are the most important foldings from the standpoint of constructing ordinary Euclidean quasicrystals. All foldings that lead to the 2D non-crystallographic _I_ 2 _[n]_[arise][from][grouping][all] blue and red generators together to form _ρB_ and _ρR_ , and correspond geometrically to a projection onto the 2D Coxeter planes (see Subsections II D and IV A 3). 

## **C. Symmetries of Lattices** 

Given a lattice Λ in vector space _V_ with inner product _⟨ , ⟩_ , the **automorphism group** of Λ, Aut(Λ), is the group of linear transformations from _V → V_ that map Λ to itself and preserve the inner product between vectors. It is a discrete subgroup of the orthogonal group _O_ ( _V_ ). 

classification of the finite-dimensional semi-simple Lie algebras (and their associated Lie groups) [28]. Thus, the list of finite crystallographic Coxeter-Dynkin diagrams in Fig. 2 (namely _An_ , _Bn_ , _Cn_ , _Dn_ , _E_ 6, _E_ 7, _E_ 8, _F_ 4 and _G_ 2) is also famous as the list of simple finite-dimensional Lie algebras. More general crystallographic Coxeter-Dynkin diagrams (including affine, hyperbolic and indefinite diagrams) play an analogous role in the classification of Kac-Moody algebras [29]. 

**==> picture [233 x 418] intentionally omitted <==**

FIG. 4: Obtaining non-crystallographic subgroups of finite Coxeter groups by folding. Top row: the foldings yielding the _H_ 4 and _I_ 2[30] subgroups of _E_ 8. Middle row: the foldings yielding the _H_ 3 and _I_ 2[10] subgroups of _D_ 6. Bottom row: the foldings yielding the _I_ 2[5][,] _[I]_ 2[8][and] _[I]_ 2[12] subgroups of _A_ 4, _B_ 4 and _F_ 4 respectively. 

A **root** of the lattice Λ is a vector **r** of positive norm _N_ ( **r** ) = _⟨_ **r** _,_ **r** _⟩ >_ 0 for which the associated reflection is a symmetry of Λ. If Λ is self-dual, its roots are just the lattice vectors **r** _∈_ Λ whose norm _N_ ( **r** ) equals 1 or 2. In particular, the lattice vectors with _N_ ( **r** ) = 1 or _N_ ( **r** ) = 2 are called the **short roots** and **long roots** , respectively. 

The group generated by reflections in the mirrors corresponding to these roots is the **reflection subgroup** Γ of Aut(Λ). An important subclass of lattices are **reflective lattices** – these are lattices for which the reflection subgroup Γ has finite index in Aut(Λ). In other words, in a reflective lattice, nearly all of the automorphisms are generated by reflections in mirrors. 

8 

## **D. Coxeter Elements** 

The product of all of a Coxeter group’s fundamental reflections (in any order) gives a special type of element in the group called a **Coxeter element** _C_ : 

**==> picture [162 x 11] intentionally omitted <==**

If the Coxeter-Dynkin graph is a tree or a forest of trees (i.e. no closed loops, as is always the case for finite and affine Coxeter groups) – the different Coxeter elements (obtained by multiplying the fundamental roots in different orders) are all equivalent up to symmetry ( _i.e._ in the same conjugacy class in the Coxeter group [10]), so we may speak of _the_ Coxeter element. However, we will later see that for some hyperbolic Coxeter groups, the diagrams do have closed loops, and the various Coxeter elements are _not_ equivalent to one another ( _e.g._ they have different eigenvalues). 

The order _h_ of a Coxeter element, _i.e._ the smallest positive integer _h_ such that 

**==> picture [141 x 12] intentionally omitted <==**

is called the **Coxeter number** , and will be finite (resp. infinite) for a finite (resp. infinite) Coxeter group. 

For finite _G_ , the eigenvalues of _C_ are the **primitive** _h_ **-th roots of unity** _ζh[m][i]_[,][where] _[ζ][h][≡]_[exp(2] _[πi/h]_[)][,][and] _mi_ runs over the **totatives** of _h_ (i.e. the positive integers less than _h_ and coprime to _h_ ). These eigenvalues occur in complex conjugate pairs _ζh[m][i]_ and ( _ζh[m][i]_[)] _[∗]_[=] _[ζ] h[h][−][m][i]_ . Letting **z** _mi,_ **z** _[∗] mi_[be][the][corresponding][pair][of][complex-] conjugate eigenvectors of _C_ , combinations of the form _α_ **z** _mi_ + _α[∗]_ **z** _[∗] mi_[span][a][real,][two-dimensional][eigenspace] called a **Coxeter plane** , and the Coxeter element rotates this plane by an angle equal to 2 _πm/h_ . 

Since the Coxeter elements _C_ are the highest-order elements in _G_ , these Coxeter planes are particularly symmetric ( _i.e._ they are the planes preserved by the largest subgroup of _G_ ), and hence can be used to construct particularly symmetrical quasicrystals. 

## **E. Algebraic Number Theory** 

Here we briefly introduce a few basic definitions, ideas and results in **algebraic number theory** , which will be useful below. For more details, see Refs. [11–13] for standard introductions to algebraic number theory. 

A **field** is a commutative ring in which the additive identity 0 and the multiplicative identity 1 are distinct, and any non-zero element has a multiplicative inverse. Classic examples are the rational numbers Q, the real numbers R, and the complex numbers C. 

An **algebraic number field** _K_ is a field that is also a finite dimensional vector space over Q. In particular, if the _K_ is a _d_ -dimensional vector space over Q, we say that the **field extension** _K/_ Q has **degree** _d_ . For example, the field Q[ _√D_ ] (of all numbers of the form 

_a_ + _b√D_ , where _a_ and _b_ are rational numbers, and _D_ is some fixed square-free integer) may be regarded as a two-dimensional vector space over Q (with basis vectors 1 and _√D_ ), and hence is an algebraic number field of degree two. Algebraic number fields of degree two are particularly simple, and are also known as **quadratic fields** . Q[ _√D_ ] is a **real quadratic field** when _D >_ 0 and an **imaginary quadratic field** when _D <_ 0. 

A **monic polynomial** _P_ ( _x_ ) is a polynomial in _x_ whose leading coefficient is 1. To any element _α_ in the algebraic number field _K_ is associated a **minimal polynomial** _Pα,_ Q( _x_ ), which is the lowest-order monic polynomial with coefficients in Q, having _α_ as a root. The roots of _Pα,_ Q( _x_ ) are called the **algebraic conjugates** (or just **conjugates** ) of _α_ .[4] 

An **algebraic integer** is a complex number that is the root of a monic polynomial _P_ ( _x_ ) with integer coefficients. Let _OK_ denote the **ring of algebraic integers** in _K_ . An element of _OK_ whose multiplicative inverse is also in _OK_ is called a **unit** of _K_ . The units of _K_ form a group under multiplication: the **unit group** _OK[×]_[.] 

If we regard _K_ as a finite-dimensional vector space over Q, then multiplication by any element _α ∈ K_ defines a linear transformation _mα_ : _K → K_ , _mα_ ( _x_ ) = _αx_ . The determinant of this linear transformation is called the **field norm** (or just **norm** ) of _α_ , denoted _NK/_ Q( _α_ ). The element _α ∈ K_ is a unit of _K_ if and only if its norm is a unit in Q, _i.e._ iff _NK/_ Q( _α_ ) = _±_ 1. 

An algebraic number field _K_ of degree _d_ = [ _K_ : Q)] may be embedded in C in _d_ different ways: _r_ 1 of these are real embeddings (of _K_ in R), while the remaining embeddings come in _r_ 2 complex-conjugate pairs, so 

**==> picture [152 x 11] intentionally omitted <==**

One way to determine the numbers _r_ 1 and _r_ 2 is as follows: if _K_ is Q[ _α_ ] (defined as the smallest field containing both Q and _α_ ), and _Pα,_ Q( _x_ ) is the minimal polynomial of _α_ over Q, then _r_ 1 is the number of its roots that are real, and 2 _r_ 2 is the number that are complex. 

**Dirichlet’s Unit Theorem** then tells us that the unit group _OK[×]_[of][the][number][field] _[K]_[contains][exactly] _[r]_[=] _r_ 1 + _r_ 2 _−_ 1 generators _{εi}i_ =1 _,...,r_ , such that any unit can be written uniquely in the form 

**==> picture [150 x 11] intentionally omitted <==**

with _mi ∈_ Z, and _ζ_ a root of unity in _OK[×]_[.][As an abstract] group, _OK[×][≃][µ]_[(] _[O]_[)] _[×]_[Z] _[r]_[;] _[ r]_[ is called the] **[ rank]**[ of] _[ O][K]_[,] _[ µ]_[(] _[O]_[)] is called the **torsion group** and the set _{εi}i_ =1 _,...,r_ are the **fundamental units** of _K_ . 

> 4 If the extension _K/_ Q is _normal_ , one can equivalently say the conjugates of _α_ are the images of _α_ under the field automorphisms of _K_ that fix the elements of Q – a key idea in Galois theory. 

9 

## **III. QUASICRYSTALS IN EUCLIDEAN SPACE** 

**Quasicrystals** are aperiodic patterns that nevertheless have a pure-point Fourier transform (diffraction pattern), like a periodic crystal. And for particularly interesting quasicrystals (like the Penrose tiling or AmmannBeenker tiling), these properties (along with a type of discrete scale invariance or self-similarity) follow from the quasicrystal’s underlying orientational symmetry. 

In this section we introduce the cut-and project (C&P) scheme for constructing quasicrystals – first the ordinary C&P scheme in Sec. III A, and then the symmetric C&P (sC&P) scheme in Sec. III B – before discussing the symmetries of these quasicrystals in Sec. III C. 

First, let us introduce some terminology: Given a _d_ - dimensional lattice Λ _∈_ R _[d]_ , and a _k_ -dimensional subspace _W ⊂ V_ , we say that _W_ is: 

- **rational** if _W ∩_ Λ has rank _ρ_ = _k_ . 

- **partially irrational** if _W ∩_ Λ has rank 0 _< ρ < k_ , 

- **totally irrational** if _W ∩_ Λ has rank 0. 

In other words, the subspace _W_ is totally irrational if it intersects the origin of Λ, but no other points in Λ. 

## **A. The Cut and Project (“C&P”) Scheme** 

We first review the non-symmetric cut-and-project (C&P) algorithm. (Note that C&P quasicrystals are also referred to as **model sets** in the mathematical literature [5]). For more details, see Ch. 7 in [5]. 

## _1. Construction_ 

To construct a specific quasicrystal via C&P, we first make three choices: 

- **Choice 1** : a _d_ -dimensional lattice Λ **[t]** in _V_ = R _[d]_ . 

- **Choice 2** : a totally irrational subspace _V_ ph _⊂ V_ of dimension 0 _< d_ ph _< d_ , with totally irrational orthogonal complement _V_ in, so that _V_ = _V_ ph _⊕ V_ in. We call _V_ ph and _V_ in the “ **physical space** ” and “ **internal space** ,” respectively. 

- **Choice 3** : a subset _W_ of _V_ in (called the “ **window** ”) or a function _W_ : _V_ in _→_ C (called the “ **weighting function”** ). 

It is convenient to let Πph and Πin denote the projection operators onto the physical and internal subspaces, respectively ( _V_ ph = Πph _V_ and _V_ in = Πin _V_ ); so we have Π[2] ph[=][Π][ph][,][Π][2] in[=][Π][in][,][Π][ph][Π][in][=][Π][in][Π][ph][=][0][and] Πph + Πin = 1. More explicitly, we can always choose 

a basis _{_ **u** _i}_ for _V_ that is orthogonal ( _⟨_ **u** _i,_ **u** _j⟩_ = 0 for _i ̸_ = _j_ ) and adapted to the decomposition _V_ = _V_ ph _⊕ V_ in: 

**==> picture [190 x 28] intentionally omitted <==**

In an arbitrary basis _{_ **v** _µ}_ , where **u** _i_ = _u[µ] i_ **[v]** _[µ]_[,][ Π][ph][is then] 

**==> picture [172 x 31] intentionally omitted <==**

In general, we will use the subscripts “ph” and “in” to denote quantities that have been projected onto the physical or internal subspaces, respectively. 

Given these three choices, we construct the corresponding quasicrystal using one of the following two schemes (as appropriate): 

- **The window scheme.** If (in Choice 3) we choose the window _W ⊂ V_ in, then the corresponding quasicrystal Λ **[t]** ph _[,][W]_ is a _subset_ of _V_ ph, given by 

**==> picture [190 x 15] intentionally omitted <==**

In other words, for each lattice point **x** _∈_ Λ **[t]** , if its _internal_ position **x** in = Πin **x** lies in the window _W_ , we include its _physical_ position **x** ph = Πph **x** as a point in the quasicrystal Λph (see Fig. 5a). 

- **The weighting scheme.** If we instead choose the weighting function _W_ : _V_ in _→_ C, the corresponding quasicrystal Λ **[t]** ph _[,W]_ is a _distribution_ on _V_ ph given by 

**==> picture [208 x 24] intentionally omitted <==**

In other words, for each lattice point **x** _∈_ Λ **[t]** , we add a delta function at the corresponding _physical_ position **x** ph = Πph **x** , with an amplitude given by the weighting function _W_ evaluated at the _internal_ position **x** in = Πin **x** . 

The window scheme is essentially the special case of the weighting scheme where the weighting function _W_ is the “indicator function” for region _W_ : 

**==> picture [186 x 25] intentionally omitted <==**

In the window scheme, the average _number density n_ ¯ph (indensity _V_ ph) _n_ ¯of(inpoints _V_ ) of inpointΛ **[t]** ph _[,][W]_ in Λequals, timesthetheaveragevolumenumber _VW_ (in _V_ in) of _W_ : 

**==> picture [150 x 12] intentionally omitted <==**

Hence, to obtain a quasicrystal with a finite density of points, we must have a window _W_ of finite volume. 

10 

**==> picture [245 x 246] intentionally omitted <==**

**==> picture [245 x 246] intentionally omitted <==**

**==> picture [416 x 14] intentionally omitted <==**

**----- Start of picture text -----**<br>
(a) C&P Method: Pattern Λ [t] ph [,][W] (b) C&P Method: Amplitude Pattern Λ [�] ph [t] [,W] [(] [p] [ph][)]<br>**----- End of picture text -----**<br>


FIG. 5: An illustration of the C&P scheme explained in Sec. III A. Left panel: constructing the quasicrystal Λ **[t]** ph _[,W]_[.] For each point **x** _∈_ Λ **[t]** , if the “internal” point **x** in = Πin **x** lies inside the window _W_ , we include the “physical” point **x** ph = Πph **x** in the quasicrystal Λ **[t]** ph _[,][W]_ (see Sec. Sec. III A 1 for details, included the weighted variant of the C&P scheme). Right panel: The corresponding Fourier transform Λ[�] **[t]** ph _[,W]_ is produced by a closely analogous C&P scheme: for each point **p** _∈_ Λ _∗_ (the dual lattice), the Fourier transform includes a delta function located at the “physical” momentum **p** ph = Πph **p** , with a coefficient given by _W_[�] ( _−_ **p** _in_ ), where _W_[�] is the Fourier transform of the “top-hat” or “indicator” function in the shape of the window _W_ , which is evaluated at the “internal” momentum **p** in = Πin **p** . As a display convention, one can represent the “height” of the delta function at **p** ph by a circular disk centered at **p** ph, with area proportional to the coefficient _W_[�] ( _−_ **p** in), as indicated by the red circles in the right panel. 

In the weighting scheme, if the weighting function _W_ is non-zero over the entirety of _V_ in, the resulting distribution Λ **[t]** ph _[,W]_ will have delta function “peaks” living over a dense set of points in _V_ ph. In such a situation, it is less useful to talk about the number density of such delta function peaks (which is infinite); but rather, we can think about each unit delta function as the mass density distribution of a unit point mass, and talk about thewhole.averageIn particular, _mass density_ the ofaveragethe distributionmass densityΛ **[t]** ph _[,W] ρ_ ¯phas(ina _V_ ph) of points in Λ **[t]** ph _[,W]_ equals the average mass density _ρ_ ¯ (in _V_ ) of point in Λ, times the integral of the weighting function _W_ (vin) over _V_ in: 

**==> picture [193 x 55] intentionally omitted <==**

Hence, to obtain a quasicrystal with finite average mass density, the integral of _W_ ( **v** in) over _V_ in must be finite. 

## _2. Diffraction Pattern_ 

Let us now compute the diffraction pattern (Fourier transform) of the quasicrystal Λ **[t]** ph _[,W]_[(] **[v]**[ph][)][.] 

In our Fourier conventions, a function _f_ ( **v** ) and its Fourier transform _f_[�] ( **k** ) are related by 

**==> picture [190 x 49] intentionally omitted <==**

The Fourier transform of Λ **[t]** ph _[,W]_[(] **[v]**[ph][)][is][then][given][by] 

**==> picture [246 x 100] intentionally omitted <==**

11 

where, in (29b) we have substituted (24) and used the delta function _δ_ ( **v** ph _−_ **x** ph) to evaluate the **v** ph integral, and in (29c) we have used the Poisson summation formula � **x** _∈_ Λ _[f]_[(] **[x]**[)=] Vol(1 _V/_ Λ) � **p** _∈_ Λ _∗[f]_[�][(] **[p]**[)][ [][5][] and then simplified] using _d_ **x** = _d_ **x** ph _d_ **x** in and _⟨_ **k** _,_ **x** _⟩_ = _⟨_ **k** ph _,_ **x** ph _⟩_ + _⟨_ **k** in _,_ **x** in _⟩_ . In other words, (29c) says that Λ[�] ph **[t]** _[,W]_[(] **[k]**[ph][)][is][a][pure-] point diffraction spectrum that, apart from the pre-factor 1[is][given][by][a][C&P][procedure][closely] Vol( _V/_ Λ)[e] _[−]_[2] _[πi][⟨]_ **[k]**[ph] _[,]_ **[t]** _[⟩]_[,] analogous to the one for Λ **[t]** ph _[,W]_[(] **[v]**[ph][)][:][for][each][dual lattice] point **p** _∈_ Λ _∗_ , we add a delta function at the corresponding _physical_ momentum **p** ph = Πph **p** , with an amplitude determined by the _internal_ momentum **p** in and given, in particular, by e _[−]_[2] _[πi][⟨]_ **[p]**[in] _[,]_ **[t]** _[⟩] W_[�] ( _−_ **p** in) (see Fig. 5b). 

## _3. Self-Dual Quasicrystals_ 

First, consider periodic crystals. By the Poisson summation formula, the distribution 

**==> picture [168 x 23] intentionally omitted <==**

has Fourier transform 

**==> picture [171 x 24] intentionally omitted <==**

So if the lattice Λ is self-dual (Λ = Λ _∗_ ), the distribution _γ_ is also self-dual in the sense of invariance under Fourier � transform ( _γ_ = _γ_ ). We say that such a distribution _γ_ is a **self-dual crystal** . 

Analogously, if the C&P quasicrystal Λ **[t]** ph _[,W]_ is invariant under Fourier transform (Λ **[t]** ph _[,W]_ = Λ[�] ph **[t]** _[,W]_[)][we][say][it] is a **self-dual quasicrystal** . Comparing Eqs. (24) and (29c), we see this happens when the higher dimensional lattice Λ is self-dual (Λ = Λ _∗_ ), untranslated ( **t** = 0 or, more generally **t** _∈_ Λ), and the weighting function is invariant under Fourier transform combined with inversion through the origin ( _W_ ( **x** ) = _W_[�] ( _−_ **x** )). 

Note that this _linear_ definition of self-duality is stronger than the _quadratic_ one defined in Section §9.5.2 of [5]: _i.e._ whereas our linear condition (invariance of the distribution under Fourier transform) implies the quadratic condition (equality of the autocorrelation and the diffraction measure, both of which are quadratic in the weighting function _W_ ), the converse is not true (since the quadratic condition discards all phase information). 

Also note that the _window_ scheme, where _W_ is the indicator function (25) for some compact window _W_ , does _not_ yield a self-dual quasicrystal. In particular, _W_ is nonvanishing on a compact region in _V_ in, implying that Λ **[t]** ph _[,W]_ has delta functions on a finite-density (non-dense) set of points in _V_ ph; while _W_[�] is non-vanishing on a non-compact region of _V_ in, implying that Λ[�] **[t]** ph _[,W]_ has delta functions on a dense set of points in _V_ ph ( _i.e._ there are delta functions arbitrarily close to any point in _V_ ph). By contrast, in a 

**==> picture [148 x 148] intentionally omitted <==**

FIG. 6: The projection of the 4D unit hypercube _γ_ 4 onto the internal space _V_ in. The convex hull (blue octagon) defines the window _WAB_ used to generate the 8-foldsymmetric Ammann Beenker tiling shown in Fig. 7. 

self-dual quasicrystal, _W_ and _W_[�] are both non-vanishing onΛ�phys **[t]** _[,W]_ a non-compact[both][have][delta] region[functions] of _V_ in, implying[on][a][dense] that[set] Λ[of] **[t]** phys _[,W]_[points][and] in _V_ ph. For illustration, we present examples of both types (the 8-fold symmetric Ammann-Beenker tiling and its self-dual variant) in Sec. III B 2 and Fig. 7. 

## **B. The Symmetric C&P (“sC&P”) Scheme** 

In the general C&P scheme of Sec. III A, a particular quasicrystal is specified by making three choices. But the most interesting quasicrystals ( _e.g._ the Penrose tiling or the Ammann-Beenker tiling) are produced by a more refined version of this scheme (which we will call the “symmetric cut-and-project” or “sC&P” scheme). 

## _1. Construction_ 

In the sC&P scheme, we again make three choices: 

- **Choice 1** : a _d_ -dimensional lattice Λ **[t]** in _V_ = R _[d]_ with automorphism group Aut(Λ). 

- **Choice 2** : a non-crystallographic subgroup _G ⊂_ Aut(Λ), and a decomposition _V_ = _V_ ph _⊕ V_ in that is invariant under _G_ : Πph = _g_ Πph _g[−]_[1] (or equivalently [Πph _, g_ ] = 0), _∀g ∈ G_ . 

- **Choice 3** : a window _W ⊂ V_ in or weighting function _W_ : _V_ in _→_ C invariant under _G_ : _i.e. W_ = _gW_ or _W_ ( **v** in) = _W_ ( _g_ **v** in), _∀g ∈ G_ . 

This produces a quasicrystal with orientational symmetry _G_ (in the sense discussed below, Sec. III C). Note that the total irrationality of _V_ ph and _V_ in now follows from the fact that _G_ is non-crystallographic. 

12 

**==> picture [484 x 153] intentionally omitted <==**

**==> picture [344 x 10] intentionally omitted <==**

**----- Start of picture text -----**<br>
(a) (b) (c)<br>**----- End of picture text -----**<br>


FIG. 7: Illustrating the symmetric cut-and-project (“sC&P”) scheme (Sec. III B) for Euclidean quasicrystals with 8-fold orientational symmetry. Left: a patch of the Ammann-Beenker tiling, obtained via sC&P as explained in Sec. III B 2. Middle: a corresponding patch of its Fourier transform. Right: the self-dual variant of the AmmannBeenker quasicrystal (which is the same as its Fourier transform) – see Sec. III B 3. In the middle and right panels, each circle’s area represents the coefficient of the delta function located at its center; purple (pink) circles indicate positive (negative) amplitudes; and only amplitudes with absolute value _>_ 10 _[−]_[1] _[.]_[4] of the central peak’s amplitude are shown (since, if all peaks are included, they densely fill the plane, but most have tiny coefficients). Note that all three patches/panels are 8-fold symmetric; and are "the same patch" (but with different weightings/coefficients assigned to the points in the patch). 

## _2. Example 1: Ammann-Beenker Tiling_ 

As a first example of this procedure, we construct the 8-fold-symmetric Ammann-Beenker tiling. 

**Choice 1** : As our lattice Λ **[t]** , we choose the standard integer lattice (Λ = Z[4] ) with no translation ( **t** = **0** ). Aut(Λ) is the Coxeter group _B_ 4, whose fundamental roots **r** _i_ are the columns of the matrix 

**==> picture [113 x 43] intentionally omitted <==**

From each **r** _i_ we construct the corresponding reflection matrix _Ri_ from Eq. (10), and hence the corresponding Coxeter element 

**==> picture [162 x 43] intentionally omitted <==**

_B_ 4 has Coxeter number _h_ = 8, so _C_[8] = 1, and _C_ ’s eigenvalues are primitive 8th roots of unity; in particular 

**==> picture [154 x 12] intentionally omitted <==**

where _ζ_ 8 = e[2] _[πi/]_[8] = (1 + _i_ ) _/√_ 2, bar denotes complex conjugation _i →−i_ , and prime denote Galois conjugation _√_ 2 _→−√_ 2. The corresponding eigenvectors are 

**==> picture [147 x 12] intentionally omitted <==**

chooseby **Choice v** and _V_ ph **v** ¯) and **2** =: _{_ For _z_ **v** _V_ +¯inour _z_ **v** =¯ _, z {_ decomposition _z∈[′]_ **v** C _[′]_ + ¯ _}_ (the real subspace spanned _z[′]_ **v** ¯ _[′] , z[′] ∈V_ C= _}_ (the real sub- _V_ ph _⊕ V_ in, we space spanned by **v** _[′]_ and **v** ¯ _[′]_ ). This decomposition is preserved by the cyclic subgroup Z8 generated by _C_ (which acts on both _V_ ph and _V_ in as the rotational symmetries of a regular octagon) and, more generally, by the noncrystallographic Coxeter group _I_ 2[8][(which][acts][on][both] _V_ ph and _V_ in as the full symmetries of a regular octagon, including both rotations and reflections). Then, from Eq. (22), we obtain the corresponding projectors 

**==> picture [215 x 56] intentionally omitted <==**

**Choice 3** : To define the window _W_ , we start with the tesseract _γ_ 4, _i.e._ the unit hypercube in four dimensions (centered at the origin) whose vertices are all 16 combinations of � _±_[1] 2 _[,][ ±]_[1] 2 _[,][ ±]_[1] 2 _[,][ ±]_[1] 2 �. The polytope has 32 edges, 24 faces and 8 three-dimensional cells (or _facets_ ). The projection Πin( _γ_ 4) leads to the regular octagon _W_ shown in Fig. 6, which is invariant under the noncrystallographic subgroup _G_ = _I_ 2[8][from][Choice][2.] 

We show the resulting 8-fold-symmetric ( _I_ 2[8][-] symmetric) quasicrystal Λ **[0]** ph _[,][W]_ (the vertices of the Ammann-Beenker tiling) in Fig. 7 (left panel), and its Fourier transform Λ[�] ph **[0]** _[,W]_ in Fig. 7 (centre panel). 

13 

_3. Example 2: Self-Dual Variant_ 

Alternatively, we can replace our previous Choice 3 by: **Choice 3’** : For the weighting function, we now choose 

**==> picture [173 x 13] intentionally omitted <==**

Since this satisfies _W_ ( **v** in) = _W_[�] ( _−_ **v** in), and we have also chosen a self-dual lattice Λ = Z[4] = Λ _∗_ with no translation ( **t** = 0), the resulting quasicrystal is self-dual (identical to its Fourier transform). This self-dual 8-foldsymmetric quasicrystal (the natural self-dual variant of the Ammann-Beenker quasicrystal) is given (for the first time, we believe) in Fig. 7 (right panel). 

## **C. Symmetries of Quasicrystals** 

In this section, we discuss the symmetries and transformations that naturally act on our quasicrystals. 

## _1. The Torus Parametrization_ 

In Sec. III A 1, we explained that the C&P quasicrystal Λ **[t]** ph _[,W]_ is determined by three choices: the lattice Λ **[t]** , the decomposition _V_ = _V_ ph _⊕ V_ in ( _i.e._ the projector Πph), and the window _W_ (or weighting function _W_ ). 

Let us describe three important relationships between quasicrystals described by different values of the parameter **t** : 

- **Torus parametrization [35].** First note that if we shift **t** _→_ **t** _[′]_ = **t** + _**λ**_ , with _**λ** ∈_ Λ, the two quasicrystals are _identical_ : 

**==> picture [226 x 15] intentionally omitted <==**

So two parameters **t** _[′]_ and **t** that differ by an element _**λ** ∈_ Λ are equivalent, and hence the inequivalent values of **t** form the _d_ -dimensional torus _T[d]_ = _V/_ Λ. 

   - **Translational equivalence.** Next note that if we shift **t** _→_ **t** _[′]_ = **t** + ∆ **t** , with ∆ **t** _∈ V_ ph, the two quasicrystals are _equivalent up to translation_ : 

- Λ **[t]** ph[+∆] **[t]** _[,W]_ ( **v** ph) = Λ **[t]** ph _[,W]_[(] **[v]**[ph][ +∆] **[t]**[)] (for ∆ **t** _∈ V_ ph) _._ (36) 

   - **Local indistinguishability.** Two quasicrystals Λ **[t]** ph _[,W]_ with same Λ and _W_ (or _W_ ), but different **t** are _locally indistinguishable_ [4, 5][5] Informally, this means that any finite patch found somewhere in one quasicrystal can also be found somewhere in the other. 

More precisely, in the window scheme, it means that, for any finite region _R ⊂ V_ ph, _∃_ a region _R[′] ⊂ V_ ph (a translation of _R_ ) such that Λ **[t]** ph _[′][,][W]_ in region _R[′]_ is identical to Λ **[t]** ph _[,][W]_ in region _R_ ; or, in other words, _∃_ a vector ∆ **v** ph _∈ V_ ph such that _V_ ph **[t]** _[,W]_ ( **v** ph) = _V_ ph **[t]** _[′][,W]_ ( **v** ph + ∆ **v** ph), for **v** ph _∈ R_ . And in the weighting scheme, it means that, for any finite region _R ⊂ V_ ph, _∃_ a vector ∆ **v** ph _∈ V_ ph s.t. _V_ ph **[t]** _[,W]_ ( **v** ph) and _V_ ph **[t]** _[′][,W]_ ( **v** ph +∆ **v** ph) are arbitrarily close (as distributions) for **v** ph _∈ R_ . Quasicrystals Λ **[t]** ph _[,W]_ with the same Λ and _W_ (or _W_ ), but different **t** , are in the same **local isomorphism class** , and the quasicrystals in this equivalence class are in one-to-one correspondence with the points on the torus **t** _∈ T[d]_ = _V/_ Λ. 

Note that, for the same Λ and _W_ (or _W_ ), but different translation parameters **t** and **t** _[′]_ , where **t** _[′] cannot_ be written as **t** + ∆ **t** + _**λ**_ (with ∆ **t** _∈ V_ ph and _**λ** ∈_ Λ), the two quasicrystals Λ **[t]** ph _[,W]_ and Λ **[t]** ph _[′][,W]_ are _not_ equal up to translation: so they are _locally_ isomorphic but **globally distinct** . The local isomorphism class contains an uncountable infinity of locally isomorphic yet globally distinct quasicrystals. 

## _2. (Quasi-)Translational Invariance_ 

Since _V_ ph is totally irrational relative to Λ ( _i.e. V_ ph does not intersect any points in Λ, besides the origin), the resulting C&P pattern is _aperiodic_ : _i.e._ it has no non-zero vector ∆ **v** ph _∈ V_ ph s.t. Λ **[t]** ph _[,W]_[(] **[v]**[ph][) = Λ] **[t]** ph _[,W]_[(] **[v]**[ph][ + ∆] **[v]**[ph][)][.] However, although Λ **[t]** ph _[,W]_[(] **[v]**[ph][)][has][no] _[exact]_[trans-] lational invariance, it still has a kind of **quasitranslational invariance** . This means that, for any region _R ⊂ V_ ph, _∃_ a non-zero vector ∆ **v** ph _∈ V_ ph s.t. Λ **[t]** ph _[,W]_[(] **[v]**[ph][)][ and][ Λ] **[t]** ph _[,W]_[(] **[v]**[ph][ +∆] **[v]**[ph][)] are equal (in the window scheme) or are arbitrarily close as distributions (in the weighting scheme) for **v** ph _∈ R_ . 

## _3. (Quasi-)Orientational Invariance_ 

In the sC&P scheme (where the lattice Λ has automorphism group Aut(Λ), while the projector Πph and the weighting function _W_ are both invariant under a subgroup _G ⊂_ Aut(Λ)): for **t** = **0** , the resulting quasicrystal Λ **[0]** _[,W]_ also has _exact_ orientational invariance under _G_ : ph 

**==> picture [203 x 15] intentionally omitted <==**

> 5 The term “locally indistinguishable" used here is synonymous with the earlier term “locally isomorphic" introduced in [36]. 

For **t** _̸_ = 0, Λ **[t]** ph _[,W]_ may no longer have _exact G_ -invariance; but (since it is locally indistinguishable from Λ **[0]** ph _[,W]_[) it still] 

14 

has a type of **quasi-orientational invariance** (or **quasi** _G_ **invariance** ). 

That is, for any region _R ⊂ V_ ph and any _g ∈ G_ , _∃_ a vector ∆ **v** ph _∈ V_ ph s.t. Λ **[t]** ph _[,W]_[(] **[v]**[ph][)][ and][ Λ] **[t]** ph _[,W]_[(] _[g]_ **[v]**[ph][+∆] **[v]**[ph][)] are equal (in the window scheme) or are arbitrarily close as distributions (in the weighting scheme) for **v** ph _∈ R_ . 

## _4. (Quasi-)Scale Invariance_ 

Quasicrystals can have a type of discrete scale invariance that periodic crystals lack. 

In particular, such symmetry arises in the following context. In the sC&P scheme, we consider the noncrystallographic subgroup _G ⊂_ Aut(Λ) that preserves both the splitting _V_ = _V_ ph _⊕ V_ in ( _i.e._ [ _g,_ Πph] = 0) and the window _W_ = _gW_ or weighting function _W_ ( **v** in) = _W_ ( _g_ **v** in) _, ∀g ∈ G_ . But there is also a larger subgroup _G_[�] 

**==> picture [161 x 13] intentionally omitted <==**

whose elements _g_ ˜ _∈ G_[�] still preserve the splitting _V_ = _V_ windowph _⊕ V_ in( _g_ ˜; _W_ but= they _W_ ) ordoweighting _not_ (necessarily)function preserve( _W_ (˜ _g_ **v** in)the= _W_ ( **v** in)); and instead the group _G_[�] also includes elements _g_ ˜ that act to rescale the physical and internal subspaces 

**==> picture [196 x 26] intentionally omitted <==**

Since _g_ ˜ _∈_ Aut(Λ) _⊂ O_ ( _V_ ) has determinant _±_ 1, the numbers _λ_ ph and _λ_ in satisfy _λ[d]_ ph[ph] _[λ]_ in _[d]_[in][=] _[ ±]_[1][ with] _[ d]_[ph][+] _[d]_[in][=] _[ d]_[.] The special numbers _λ_ ph are called the **scale factors** associated to the sC&P scheme. These scale factors may, in turn, be written as _λ_ ph = _±ε[m]_ 1[1] _. . . ε[m] r[r]_[,][in][terms][of][a] finite list of _r_ **fundamental scale factors** _{ε_ 1 _, . . . , εr}_ ( _εi >_ 1) raised to integer powers ( _mi ∈_ Z); and these fundamental scale factors are, in turn, the **fundamental units** of an **algebraic number field** _K[′]_ associated with the non-crystallographic group _G_ (see Appendix B for more details). For example, for the 2D Ammann-Beenker tiling, there is a single fundamental scale factor – the **silver ratio** 1 + _√_ 2; and for the 2D Penrose tiling, or the 4D Elser-Sloane quasicrystal, there is again a single fundamental scale factor – the **golden ratio** (1+ _√_ 5) _/_ 2. 

Such transformations may lead to two types of scale invariance – local scale invariance (associated with the window scheme) and global scale invariance (associated with the weighting scheme). We introduce these in turn. 

## _5. Local Scale Invariance_ 

Informally, local scale invariance (also known as local inflation/deflation symmetry – LIDS [5]) refers to the inflation/deflation phenomenon exhibited by self-similar aperiodic tilings like the Penrose tiling or AmmannBeenker (AB) tiling. Using the AB tiling for illustration, 

**==> picture [233 x 233] intentionally omitted <==**

FIG. 8: A patch of the Ammann-Beenker tiling in purple, underlaid by its inflation in pink. 

we define an **inflation rule** , where we cut each large (purple) rhombus or square into a certain fixed pattern of smaller (pink) rhombi and squares, as shown in Fig. 8.[6] By cutting up all the tiles of any AB tiling (the “parent” AB tiling) in this way and rescaling it by the “silver ratio” 1+ _√_ 2, we obtain another legal AB tiling (the “offspring” AB tiling). This inflation process may be iterated arbitrarily many times. 

We can also consider the inverse process, **deflation** , in which we glue the tiles of an offspring AB tiling into “supertiles,” again according to the pattern in Fig. 8, to recover the parent AB tiling from which it descended. In a legal AB tiling, there is a _unique_ way to group all the tiles into supertiles in this way, so one can unambiguously determine the parent AB tiling from its offspring, and this deflation process may _also_ be iterated indefinitely. 

To introduce local scale invariance more abstractly, we first review another idea: local equivalence. 

- **Local equivalence.** Two patterns _P_ and _P[′]_ (which could be tilings, quasicrystals. . . ) are _locally equivalent_ – also called _mutually locally derivable_ (MLD) [5] – if _P_ can be obtained from _P[′]_ in a unique way by local rules, and vice versa, such that any symmetry of _P[′]_ is also a symmetry of _P_ , and vice versa. 

- For example (see Fig. 8): the Ammann-Beenker tiling (in purple) is locally equivalent to its “inflation” (in pink) [5]. 

> 6 The inflation rules for the Penrose tiling are shown in Fig. 1. 

15 

- **Local scale invariance.** A pattern _P_ has local scale invariance – also called local inflation/deflation symmetry (LIDS) [5] – with **inflation factor** _λ >_ 1 if it is both locally equivalent to another pattern _P[′]_ , _and_ locally indistinguishable from _λP[′]_ (where _λP[′]_ means the pattern _P[′]_ , expanded by the factor _λ_ ). The pattern _λP[′]_ is the **inflation** of _P_ , and the local rule for obtaining _P[′]_ from _P_ is the corresponding **inflation rule** . Or, viewed in the reverse direction, _P_ is called the **deflation** of _λP[′]_ , and the local rule for obtaining _P_ from _P[′]_ is the corresponding **deflation rule** . 

- For example (see Fig. 8): the Ammann-Beenker tiling (in purple) is not only locally equivalent to its inflation (in pink), it is also locally indistinguishable from its inflation (after rescaling the pink tiling by the appropriate scale factor, 1 + _√_ 2). Hence it has local scale invariance. 

- Note that a periodic pattern _cannot_ have local scale invariance with _λ >_ 1. Equivalently, the contrapositive: a pattern with local scale symmetry with _λ >_ 1 cannot be periodic. Proof: if the two crystalline patterns _P_ and _P[′]_ are locally equivalent, they have the same fundamental domain; but then _P_ and _λP[′]_ do _not_ have the same fundamental domain, so are not locally indistinguishable. 

To apply this to sC&P , consider two patterns, _P_ = _W_ Λ **[t]** ph _[,][W]_[(] **[v]**[ph][)][and] _[P][ ′]_[= Λ] **[t]** ph _[,]_[�][(] **[v]**[ph][)][,][with] _W_[�] = _λ_ in _W_ . On the one hand, using Eqs. (23, 39) and the fact that _g_ ˜ _∈_ Aut(Λ), it follows that 

**==> picture [160 x 18] intentionally omitted <==**

where 

**==> picture [157 x 23] intentionally omitted <==**

In other words, the quasicrystal Λ **[t]** ph _[,][W]_ (obtained using the oldthe quasicrystaltranslation **t** _λ_ andphΛ� **t** phthe _,W_ new(obtained by using the old win-window _W_[�] ) is the _same_ as dow _W_ and the new translation **t** , and then rescaling the resulting quasicrystal by _λ_ ph). And this, in turn is locally �isomorphic to the quasicrystal _λ_ phΛ **[t]** ph _[,W]_ (by replacement **t** _→_ **t** ). Hence, _P_ is locally isomorphic to _λ_ ph _P[′]_ . 

On the other hand, in the window scheme, two such quasicrystals, obtained using the same Λ, **t** , and Πph, but two different windows _W_ and _W_[�] , will be locally equivalent if and only if the set _W_[�] may be expressed as a finite number of unions and intersections of (translated copies of) _W_ , and vice versa [5, 37]. So, iff this condition is satisfied, _P_ is _also_ locally equivalent to _P[′]_ , and hence the quasicrystal Λ **[t]** ph _[,W]_ has local scale invariance. 

For example, in the AB tiling, the original window _W_ is a regular octagon, while the rescaled window _W_[�] 

is a smaller regular octagon (scaled down by the factor 1+ _√_ 2). Since each of these shapes may be construct from a finite number of unions and intersections of the other shape, it follows that the AB tiling has local scale invariance – the inflation/deflation rule illustrated in Fig. 8. 

## _6. Global Scale Invariance_ 

Whereas _local_ scale invariance is a phenomenon that can occur in the _window_ C&P scheme, _global_ scale invariance is a phenomenon that can occur in the _weighting_ C&P scheme. 

First consider the set Λph = ΠphΛ obtained by projecting all points in Λ onto the physical subspace _V_ ph. Λph forms a dense, but countable set of points in _V_ ph. 

Next choose a pure-power-law weighting function 

**==> picture [167 x 14] intentionally omitted <==**

where _v_ in = _|_ **v** in _|_ is the magnitude of **v** _in_ , _d_ in = _d − d_ ph is the dimension of the internal space, and _k >_ 0. Since _W_ is non-zero everywhere in _V_ in, the resulting quasicrystal Λ **[0]** ph _[,W]_ has a dense set of delta function peaks – one living over each point in Λph. 

From Eq. (24), it follows that this quasicrystal has the following symmetry 

**==> picture [198 x 15] intentionally omitted <==**

where we have used _g_ ˜ _∈_ Aut(Λ) _⇒ λ[d]_ ph[ph] _[λ]_ in _[d]_[in][= 1][.] 

In other words, Eq. (43) says that, as we rescale the physical space _V_ ph _→ λ_ ph _V_ ph, the underlying dense subset Λph _⊂ V_ ph is mapped to itself, one-to-one; and, moreover, as we map any point **x** ph _∈_ Λph to the new point **x** _[′]_ ph[=] _[ λ]_[ph] **[x]**[ph] _[∈]_[Λ][ph][, we find that the delta function peak] living at the original point **x** ph was higher (by a factor of _λ[k]_ in[)][than][the][delta][function][peak][living][at][the][new][point] **x** _[′]_[We][say][such][a][quasicrystal][has] **[exact][global][scale]** ph[.] **invariance with weight** _k_ . 

So far we have focused on the case **t** = 0, since it yields exact global scale invariance. But it is also singular since the delta function peaked at the origin ( **v** ph = 0) is multiplied by an infinite coefficient _W_ ( **0** ) = _∞_ . 

If we shift from this singular ( **t** = 0) case to a generic case – _i.e._ a value of **t** that _cannot_ be written as _λ_ + **t** ph (with _λ ∈_ Λ and **t** ph _∈ V_ ph) – we obtain a new quasicrystal Λ **[t]** ph _[,W]_ that is non-singular: it does not contain any delta functions multiplied by infinite coefficients, and the mass contained in any finite region is finite. 

Moreover, the non-singular quasicrystal Λ **[t]** ph _[,W]_ is _almost_ **locally indistinguishable** from Λ **[0]** ph _[,W]_[.][By this we mean] that, for any finite region _R_ in _V_ ph, we can find another finite region _R[′]_ in _V_ ph such that Λ **[t]** ph _[,W]_ in region _R_ is arbitrarily close (as a measure) to Λ **[0]** ph _[,W]_ in _R[′]_ ; and, in the other direction, for any finite region _R_ in _V_ ph _that does not include the origin_ , we can find another finite region 

16 

_R[′]_ in _V_ ph such that Λ **[0]** ph _[,W]_ in _R_ is arbitrarily close (as a measure) to Λ **[t]** ph _[,W]_ in _R[′]_ . We say that generic non-singular quasicrystal Λ **[t]** ph _[,W]_ has **global quasi-scale invariance** . 

## **IV. SPACETIME QUASICRYSTALS: FORMALISM, EXAMPLES** 

Having laid the groundwork in the previous sections, the extension to _spacetime_ quasicrystals is now rather straightforward, and we can focus on the key novel features, and giving the first examples of such quasicrystals. 

## **A. Mathematical Preliminaries** 

## _1. Lorentzian Lattices_ 

In Sec. II A, we introduced lattices living in Euclidean space _V_ = R _[d]_ . To generalize the discussion, we now replace R _[d]_ (with _d_ spatial dimensions) to R _[s,t]_ (with _s_ spatial and _t_ temporal dimensions). In other words, we replace the positive-definite inner product _⟨_ **v** _,_ **w** _⟩_ = _v[α] δαβw[β]_ on R _[d]_ by the non-degenerate but indefinite symmetric bilinear form _⟨_ **v** _,_ **w** _⟩_ = _v[α] ηαβw[β]_ on R _[s,t]_ where, in an orthonormal (Cartesian) basis, _ηαβ_ is 

**==> picture [205 x 23] intentionally omitted <==**

**==> picture [243 x 288] intentionally omitted <==**

FIG. 9: The Coxeter-Dynkin diagrams describing the reflective symmetries of the odd and even self-dual lattices I _s,_ 1 for 3 _≤ s_ + 1 _≤_ 10. The corresponding fundamental roots are given in Table I. 

The other definitions in Sec. II A remain unchanged. 

As before, the even and odd self-dual lattices are of particularly high symmetry and interest. Perhaps surprisingly, the classification of such lattices is much simpler in _indefinite_ spacetimes ( _i.e._ when _t, s_ are both _≥_ 1): 

- **Odd self-dual lattices** : for any indefinite _V_ = R _[s,t]_ (with _s, t_ both _≥_ 1), there is a unique _odd_ selfdual lattice (denoted _Is,t_ ) which, in an orthonormal (Cartesian) basis, consists of all vectors **x** _∈_ R _[s,t]_ with integer components _x[µ]_ : 

Note that in the Euclidean case ( _s, t_ ) = (8 _,_ 0) this also describes the usual _E_ 8 lattice. 

When _V_ = R _[s,]_[1] (with a single time direction) we say spacetime is **Lorentzian** , and Λ is a **Lorentzian lattice** . We focus on this case for the rest of this paper. 

## _2. Symmetries of Lorentzian Lattices_ 

**==> picture [213 x 12] intentionally omitted <==**

In the Euclidean case ( _s, t_ ) = ( _d,_ 0), this would be the usual (hyper)cubic lattice. 

- **Even self-dual lattices** : for any indefinite _V_ = R _[s,t]_ (with _s, t_ both _≥_ 1) whose **signature** _σ ≡ s−t_ is also a multiple of 8, we also have a unique _even_ self-dual lattice (denoted II _s,t_ ) which, in an orthonormal (Cartesian) basis, consists of all vectors **x** _∈_ R _[s,t]_ with (i) components _x[µ]_ all in Z or all in Z +[1] 2[;][and][(ii)] _[even]_[inner][product][with][the][vector] _n_ = (1 _, . . . ,_ 1): 

**==> picture [223 x 36] intentionally omitted <==**

**Vinberg’s results.** For a Lorentzian lattice Λ, the reflection subgroup of Aut(Λ) is a hyperbolic Coxeter group. In dimension _s_ +1 _≥_ 3, the odd and even self-dual Lorentzian lattices _Is,_ 1 and (for _s −_ 1 = 0 mod 8) II _s,_ 1 have infinite automorphism groups, with infinite reflection subgroups (which are hyperbolic Coxeter groups). Vinberg, and Vinberg and Kaplinskaja [38–41] studied the symmetries of these lattices and: (i) showed that they were reflective iff _s_ + 1 _≤_ 20; and (ii) in these reflective cases, determined the Coxeter diagrams of the reflection subgroups (using an algorithm now known as “Vinberg’s algorithm”). Their results for the odd self-dual lattices I _s,_ 1 are shown in Fig. 9 for dimensions 3 _≤ s_ + 1 _≤_ 10, and in Appendix A for dimensions 11 _≤ s_ +1 _≤_ 20. Their results for the even self-dual lattices II _s,_ 1 ( _i.e._ II9 _,_ 1 and 

17 

**==> picture [233 x 244] intentionally omitted <==**

FIG. 10: The Coxeter-Dynkin diagrams describing the reflection groups of the even self-dual lattices II9 _,_ 1 and II17 _,_ 1. In Cartesian coordinates, and numbered as in the figure, the fundamental roots for II9 _,_ 1 are: _i_ : (0 _|_ 0 _[i] ,_ +1 _, −_ 1 _,_ 0[7] _[−][i]_ ) for 0 _≤ i ≤_ 7; 8 : (0 _| −_ 1[2] _,_ 0[7] ), 9 : ( 2[1] _[|]_[(][1] 2[)][9][)][.][And][the][fundamental][roots][for][II][17] _[,]_[1][are:] _i_ : (0 _|_ 0 _[i] ,_ +1 _, −_ 1 _,_ 0[15] _[−][i]_ ) for 0 _≤ i ≤_ 15, 16 : (0 _| −_ 1[2] _,_ 0[15] ), 17 : ([3] 2 _[| −]_[1] 2 _[,]_[ (][1] 2[)][16][)][,][18 : (1] _[|]_[0][14] _[,]_[ 1][3][)][.] 

## II17 _,_ 1) are given in Fig. 10.[7] 

**Generalized Graphical Notation** . To describe hyperbolic Coxeter groups, we must slightly generalize the graphical notation for Coxeter diagrams introduced Sec. II B. As before, for two generators _Ri_ and _Rj_ with Coxeter exponent _mij_ , the corresponding vertices _i_ and _j_ in the Coxeter graph are connected by an edge labelled by the integer _mij_ (and, as before, we use the short hand that, for an edge with _mij_ = 2, 3, 4 or 6, we draw no edge, a single edge, a double edge, or a triple edge, respectively). Geometrically, the two corresponding roots **r** _i_ and **r** _j_ have inner product ( _r⟨i_[2] **r** _[r] ij_[2] _,_ **r**[)] _j_[1] _⟩[/]_[2][=] _[−]_[cos(] _[π/m][ij]_[)][,] corresponding to two _s_ -dimensional mirrors in R _[s,]_[1] intersecting at angle _π/mij_ and hence – from restricting to the intersection of these mirrors with the upper unit hyperboloid _Hs_ in R _[s,]_[1] – two ( _s−_ 1)-dimensional hyperbolic mirrors in _s_ -dimensional hyperbolic space _Hs_ (also intersecting at angle _π/mij_ ). For hyperbolic Coxeter groups, 

> 7 Subsequently, Conway succeeded in also working out the automorphism group of the even self-dual lattice II25 _,_ 1 and its reflection subgroup: in this case, even the number of _fundamental_ roots is infinite and, in fact, the fundamental roots are a copy of the remarkable 24-dimensional Leech lattice [42]. 

though, two more possibilities appear for the exponents _mij_ . First, two roots can define mirrors that _meet only asymptotically at infinity_ in the hyperbolic plane, corresponding to the Coxeter exponent _mij_ = _∞_ . To reflect the fact that their mirrors meet only asymptotically, we connect such nodes with a **dotted line** (instead of Vinberg’s notation which is to use a thick line). Second, two roots can define mirrors that _do not intersect at all_ (even at infinity) in the hyperbolic plane. Such pairs of roots start to appear in R _[s,]_[1] with _s ≥_ 18, and we connect them with a **dashed line** (following Vinberg – see _e.g._ [40]). 

**Remarks.** Let us add a few remarks about the symmetries of the self-dual lattices: 

- For I _s,_ 1, the first _s_ fundamental roots form a subdiagram of (spherical/finite) type _Bs_ , which corresponds to the fact that the odd Lorentzian lattices I _s,_ 1 are the Lorentzian analogues of the _Bs_ Euclidean root lattice, which is isomorphic to the hypercubic lattice Z _[s]_ . 

- In dimension _s_ + 1 _≤_ 10, the lattices I _s,_ 1 or II _s,_ 1 have _n_ = _s_ + 1 fundamental roots; these fundamental roots are a (linearly-independent) basis for the lattice (or the Minkowski space R _[s,]_[1] in which it is embedded); and the fundamental domain of the corresponding hyperbolic Coxeter group is a _simplex_ in hyperbolic space _H[s]_ (so these are among the complete list of such hyperbolic Coxeter groups given in Figs. 2&3 of Sec. 6.9 in [10]). 

- By contrast, in dimension _s_ + 1 _>_ 10, the lattices I _s,_ 1 or II _s,_ 1 have _n > s_ + 1 fundamental roots; so these fundamental roots are _over-complete_ as a basis for the lattice (or the Minkowski space R _[s,]_[1] in which it is embedded); and the fundamental domain of the corresponding hyperbolic Coxeter group is _not_ a simplex, but rather a shape with more codimension-one faces (bounding mirrors). Note that, for a simplex, any pair of faces intersects in the boundary of the simplex; but for a more complex fundmamental domain, a given pair of mirror faces might only intersect _outside_ the shape ( _i.e._ if the faces are extended beyond the shape), or else not at all (in which case the corresponding dots are connected by a dashed line in the Coxeter diagram). 

## _3. Hyperbolic Coxeter Eigensystems, Salem Numbers, and Newman-Penrose Frames_ 

Given a hyperbolic Coxeter group with a finite number of fundamental roots **r** _i_ , we can take the product (in some order) of all the fundamental _d × d_ reflection matrices _Ri_ in Minkowski space to obtain a _d × d_ Coxeter element _C_ . 

If the group’s Coxeter diagram is **bicolorable** ( _i.e._ if the vertices in the diagram can be colored red and blue, such that no two vertices of the same color are joined by 

18 

an edge; see Fig. 4), then we can define _C_ red =[�] _i∈_ red _[R][i]_ as the product of all red fundamental reflections, _C_ blue = � _i∈_ blue _[R][i]_[as][the][product][of][all][blue][fundamental][reflec-] tions, and the Coxeter element as _C_ = _C_ red _C_ blue. 

For any hyperbolic Coxeter group whose CoxeterDynkin diagram has a finite number of nodes and is bicolorable, the eigensystem of _C_ has the following properties: 

- **Eigenvalues:** When the dimension is even ( _d_ = 2 _k_ ), the spectrum of a hyperbolic Coxeter element [43] consists of _k_ pairs of reciprocal eigenvalues: 

**==> picture [192 x 14] intentionally omitted <==**

The first pair ( _λ_[+] 0[and] _[λ][−]_ 0[)][are][real][and][positive] with 

**==> picture [163 x 12] intentionally omitted <==**

while the remaining _k −_ 1 pairs are complexconjugates lying on the unit circle in C 

**==> picture [143 x 14] intentionally omitted <==**

If the dimension is odd ( _d_ = 2 _k_ + 1) there is also an additional eigenvalue _λ_ 2 _k_ +1 = _−_ 1. 

The largest eigenvalue _λ_[+] 0[is][a] **[Salem][number]**[(a] real algebraic integer _s >_ 1 whose conjugate roots all have absolute value no greater than 1, and at least one of which has absolute value exactly 1). Salem numbers and their connections to hyperbolic Coxeter elements are of number-theoretic interest (see _e.g._ [27, 44]). 

In particular, **Lehmer’s conjecture** is that the _smallest_ real Salem number is **Lehmer’s number** _λ_ out _≈_ 1 _._ 17628, which is the largest real eigenvalue of the Coxeter element obtained from the first non-trivial even self-dual Lorentzian lattice II1 _,_ 9. For more about the Coxeter polynomial for II9 _,_ 1 ( **Lehmer’s polynomial** ), see [45]. 

- **Eigenbasis:** When the dimension is even ( _d_ = 2 _k_ ), the corresponding eigenvectors are a pair of real vectors _{_ **v** 0[+] _[,]_ **[ v]** 0 _[−][}]_[and] _[k][ −]_[1][pairs][of][complex-] conjugate vectors _{_ **v** _j_[+] _[,]_ **[ v]** _j[−][}]_[with] **[v]** _j[−]_[=][(] **[v]** _j_[+][)] _[∗]_[(] _[j]_[=] 1 _, . . . , k −_ 1); and when the dimension is odd ( _d_ = 2 _k_ + 1), there is an additional real (in fact, rational) eigenvector **v** 2 _k_ +1 (corresponding to eigenvalue _λ_ 2 _k_ +1 = _−_ 1). (We henceforth restrict attention to the case of even dimension _d_ = 2 _k_ , as all statements have trivial extensions to the odd case.) 

Any vector **w** _∈_ R _[s,]_[1] in Minkowski space may be expressed in this Coxeter eigenbasis as 

**==> picture [223 x 32] intentionally omitted <==**

where the first two coefficients are real ( _α_ 0 _[±][∈]_[R][)] while the other coefficients are complex ( _αj ∈_ C). 

It is straightforward to show that the Coxeter eigenbasis is a special type of basis called a **Newman-Penrose frame** [46]; that is, in terms of Minkowksi bilinear form _⟨_ **v** _|_ **w** _⟩_ = _ηµνv[µ] w[ν]_ = _v[µ] wµ_ , they have the following properties: 

**==> picture [133 x 10] intentionally omitted <==**

**==> picture [145 x 14] intentionally omitted <==**

**==> picture [182 x 10] intentionally omitted <==**

**==> picture [159 x 28] intentionally omitted <==**

**==> picture [200 x 11] intentionally omitted <==**

**==> picture [153 x 14] intentionally omitted <==**

Let _G_ denote the group generated by _C_ (which, in the bicolorable case, is a subgroup of the group _G[′]_ generated separately by _C_ red and _C_ blue). Minkowski space R _[s,]_[1] transforms as a reducible representation of _G_ (or _G[′]_ ): we can split it into _k_ different two-dimensional real irreducible representations (or **2** ’s in particle physics notation) called **Coxeter planes** . The _j_ th Coxeter plane _Vj_ is the plane spanned by the two real basis vectors **u** _[±] j_[= (] **[v]** _j_[+] _[±]_ **[v]** _j[−]_[)] _[/] √_ 2. The Coxeter plane _V_ 0 has an induced metric of signature (1 _,_ 1), while the other Coxeter planes _Vj_ ( _j_ = 1 _, . . . , k −_ 1) have induced metrics of signature (2 _,_ 0), so we have 

**==> picture [224 x 33] intentionally omitted <==**

The Coxeter element _C_ acts as an _irrational rotation_ on each Coxeter plane: on _V_ 0, it is a rotation by a hyperbolic angle _ϑ_ 0 = cosh _[−]_[1] ( _λ_[+] 0[+] _[λ][−]_ 0[)] _[/]_[2] (i.e. _a discrete Lorentz boost_ ); on each of the _Vj_ ’s, it is an ordinary (Euclidean) discrete rotation by _ϑj_ = cos _[−]_[1] ( _λ_[+] _j_[+] _[ λ][−] j_[)] _[/]_[2][.][In other words, in the ba-] sis _{_ **u**[+] 0 _[,]_ **[ u]** _[−]_ 0 _[, . . . ,]_ **[ u]**[+] _k−_ 1 _[,]_ **[ u]** _[−] k−_ 1 _[}]_[,][the][Coxeter][element] takes the 2-by-2 block-diagonal form 

**==> picture [209 x 145] intentionally omitted <==**

where 

19 

are the 2-by-2 discrete Lorentz boosts 

**==> picture [137 x 31] intentionally omitted <==**

are the 2-by-2 discrete Euclidean rotations. 

## **B. Spacetime C&P Scheme** 

In the previous section, we first introduced the ordinary cut-and-project (“C&P”) scheme, followed by the more refined Symmetric C&P scheme, in which quasiperiodicity, orientational symmetry and discrete scale symmetry (inflation/deflation symmetry) are tightly interconnected. The most interesting quasicrystals are produced by the sC&P scheme. As discussed in Sec. III B, an sC&P quasicrystal is determined by three choices, so in this section we review these three choices (in blue), and discuss any novelties associated with generalizing each one to the Lorentzian spacetime context. 

## _1. The Lattice_ Λ 

**Choice 1:** a _d_ -dimensional lattice Λ **[t]** in _V_ = R _[d]_ with automorophism group Aut(Λ). 

Now Λ is a _Lorentzian_ lattice in _V_ = R _[s,]_[1] . Whereas Aut(Λ) for a Euclidean lattice was a _finite_ group, Aut(Λ) for a Lorentzian lattice in dimension _s_ + 1 _≥_ 3 can be an _infinite_ group: in particular, 

1. for an odd or even self-dual lattice _Is,_ 1 and _IIs,_ 1 (see Figs. 9 and 10); 

2. for a **Lorentzian root lattices** , _i.e._ the integer span of the fundamental roots of any of the crystallographic hyperbolic Coxeter groups enumerated in Secs. 6.7-6.9 and Figs. 2 & 3 of Ref. [10]. 

## _2. The Non-Crystallographic Symmetry_ 

**Choice 2:** non-crystallographic subgroup _G ∈_ Aut(Λ), and a decomposition _V_ = _V_ ph _⊕ V_ in that is invariant under _G_ : Πph = _g_ Πph _g[−]_[1] (or, equivalently [Πph _, g_ ] = 0), _∀g ∈ G_ . 

Whereas for Euclidean quasicrystals, the relevant (finite/spherical) non-crystallographic subgroups have all been enumerated (see Fig. 2), for Lorentzian quasicrystals, the relevant (hyperbolic) non-crystallographic subgroups have not been (although the non-crystallographic groups with simplicial fundamental domains _have_ been enumerated in Figs. 2&3 of Sec. 6.9 in [10]). It would be interesting, for each Lorentzian lattice Λ mentioned above, to determine the non-crystallographic subgroups of Aut(Λ) – we leave this for future work. 

In the present paper, we focus for concreteness on a particular non-crystallographic subgroup _G ∈_ Aut(Λ) 

which can be constructed for any Lorentzian lattice Λ listed above: namely, the group _G_ generated by a Coxeter element _C_ of Λ ( _i.e._ the product of the fundamental reflections corresponding to the fundamental roots of Λ). 

As explained in Sec. IV A 3, the action of _G_ splits _V_ into 2D subspaces _Vj_ ( _j_ = 0 _, . . . , k −_ 1) that transform as 2D irreducible representations of _G_ . To obtain a _spacetime_ quasicrystal, we must take the physical subspace _V_ ph to consist of the subspace _V_ 0 which has Lorentzian signature (1 _,_ 1), and some (but not all) of the remaining subspaces _Vj_ with Euclidean signature (2 _,_ 0). 

This amounts to choosing the projector Πph to be 

**==> picture [229 x 32] intentionally omitted <==**

This induces a decomposition _V_ = _V_ ph _⊕V_ in that is invariant under _G_ and (in the case where the original Coxeter group is bicolorable) also under the larger subgroup _G[′]_ generated by the two separate generators _C_ red and _C_ blue (which includes _G_ as a subgroup). 

Note that this subgroup _G_ generated by the Coxeter element (or, in the bicolorable case, the larger group _G[′]_ ), is the Lorentzian generalization of the group that is used in the Euclidean case to generate well-known quasicrystals like the Ammann-Beenker tiling (starting from Λ = Z[4] ) or the Penrose tiling (starting from Λ = Z[5] or Λ = _A_ 4). 

But, whereas _G_ (or _G[′]_ ) is a _finite_ group in the Euclidean case, it is an _infinite_ group in the Lorentzian case (since the Coxeter number _h_ is finite for finite/spherical Coxeter groups, but infinite for hyperbolic Coxeter groups). So Lorentzian quasicrystals have infinitely more orientational symmetry than their Euclidean cousins! 

## _3. The Window_ 

**Choice 3** : a window _W ⊂ V_ in or weighting function _W_ : _V_ in _→_ C invariant under _G_ : _i.e. W_ = _gW_ or _W_ ( **v** in) = _W_ ( _g_ **v** in), _∀g ∈ G_ . 

In the Euclidean case, since the non-crystallographic group _G_ was a _finite_ group, the window _W ∈ V_ in or weighting function _W_ : _V_ in _→_ C only needed to have finite/discrete rotational symmetry. For example, the 8- fold symmetric Ammann-Beenker tiling was produced by an 8-fold symmetric window _W_ (see Fig. 6). 

By contrast, in the Lorentzian case, since the noncrystallographic group _G_ has infinite order, a symmetric window _W_ or weighting function must also have a infinite rotational symmetry. This implies that, in each “internal” Coxeter plane _Vj_ ( _k_ ph _< j ≤ k_ ), the window must be a _circularly-symmetric disk_ of radius _ρj_ , or the weighting function must be circularly-symmetric – _i.e._ a function of the form 

**==> picture [174 x 31] intentionally omitted <==**

20 

where _rj_ is the radial coordinate in the _j_ th Coxeter plane _Vj_ ( _i.e._ the coordinate that measures the distance from the origin in that plane, according to the induced metric). 

## **C. Other implications** 

Let us mention some other novel features of Lorentzian quasicrystals (compared to their Euclidean cousins). 

be obtained via a finite number of unions and intersections of translated copies of the original window _W_ ; and vice versa [5, 37]. For a spherically-symmetric window this is impossible (a rescaled ball cannot be expressed as a finite number of unions and intersections of translated copies of the original ball). So a _G_ -symmetric spacetime quasicrystal (with infinite non-crystallographic symmetry group _G_ ) cannot have local inflation invariance. 

## _4. Self-Duality and Global Scale-invariance_ 

## _1. Point Set, But No Tiling_ 

So far have described the sC&P algorithm with symmetric window _W_ as a way to generate a _G_ -symmetric quasi-crystalline point set (for some non-crystallographic group _G_ ). But in the Euclidean case (where _G_ is a finite group), one can often (as in the Penrose tiling, or Ammann-Beenker tiling) regard these points as the endpoints of edges; these edges as the boundaries of faces, etc, so that the _G_ -symmetric point-set is promoted to a _G_ -symmetric _tiling_ or _tessellation_ . 

By contrast, in the Lorentzian case, one can’t promote a _G_ -symmetric Lorentzian sC&P point set to a _G_ -symmetric tiling (with a finite number of polygonal tiles). To see this, note that if the _G_ -symmetric tiling contains any tile _T_ , it must also contain the “rotated” tile _gT_ ( _∀g ∈ G_ ); but if _G_ is an infinite group, this will either imply that the tile _T_ is accompanied by an infinite number of other, differently-oriented tiles; or else, _T_ must be invariant under a finite-index subgroup of _G_ (in which case the tile itself is “spherically symmetric”). 

## _2. No Preferred Window Size_ 

In the Euclidean case, if the window _W ∈ V_ in is chosen to have a certain natural size, it uniquely lifts to a cell _C ∈ V_ whose vertices have rational coordinates in the lattice basis, and whose _n_ -faces project onto _V_ ph to give the _n_ -tiles in the quasi-crystalline tiling. 

Is there a natural size for the spherically-symmetric window _W_ in the Lorentzian case? The answer appears to be negative: the larger the radius, the denser the projected set Λphys(W), but there seems to be no natural or intrinsic way to choose a particular radius as the best one. Relatedly, a spherically-symmetric window does not have a unique lift from _V_ ph to _V_ . 

## _3. No Local Scale Invariance_ 

In Section III C 4, we explained two notions of scale invariance: local and global. And, in particular, in III C 5 we explained that a C&P quasicrystal has local scale invariance – also known as “local inflation/deflation symmetry” (LIDS) – if and only if the inflated window _W_[�] can 

So far in Sec. IV C we have focused on spacetime sC&P quasicrystals produced via the _window_ scheme; and we have seen that (in the spacetime context) there is no _G_ - invariant tiling associated with the resulting quasicrystalline point set, no preferred size of the window _W_ (and hence no preferred density of the point set), and no local inflation-deflation symmetry. 

Let us turn to consider spacetime sC&P quasicrystals produced via the _weighting_ scheme: 

- If we take the weighting function _W_ to be a Gaussian, there _is_ a preferred width of the Gaussian – namely the width that makes the quasicrystal selfdual, just as explained in Sec. III A 3. 

- If we take the weighting function _W_ to be a power law, we obtain a quasicrystal with global scale invariance, just as explained in Sec. III C 6. 

- In particular, if we take the particular case of a trivial power law, _W_ ( **v** in) = 1, so we project each point in the lattice Λ with equal weight, we effectively obtain the dense point set Λph = ΠphΛ. This does indeed have global scale invariance: when this dense set is rescaled by certain special numbers, it is precisely mapped to itself, one-to-one. These special numbers are the real units of the algebraic number field associated with the eigenvalues of the Coxeter element. 

Given all of these observations, we see that in the spacetime context, the weighting scheme is more natural than the window scheme; and the self-dual or globally-scaleinvariant quasicrystals produced by the weighting scheme are most natural of all. 

## **D. Examples of Spacetime Quasicrystals** 

In this section, we finally apply the machinery developed so far to construct the first examples of quasicrystals in Lorentzian spacetime. 

_1. Example 1:_ (1 + 1) _-dimensional Quasicrystals from_ I3 _,_ 1 

For simplicity, we will start with a low dimensional example: a (1 + 1) dimensional quasicrystal, obtained 

21 

from the lattice I3 _,_ 1. (Actually, we construct three variants of this quasicrystal: windowed, self-dual, and scaleinvariant of weight one.) This low dimensional example has the advantage that we can display the resulting quasicrystals explicitly (see Fig. 11). 

The Coxeter diagram for I3 _,_ 1 is shown in Fig. 9, and the corresponding Schläfli matrix reads 

**==> picture [137 x 49] intentionally omitted <==**

Expressed in an orthonormal basis (Cartesian coordinates), the fundamental roots (from Table I) are: 

**==> picture [163 x 25] intentionally omitted <==**

and the Coxeter element _C_ = _R_ 1 _R_ 2 _R_ 3 _R_ 4 is 

**==> picture [119 x 44] intentionally omitted <==**

Its eigenvalues (rounded to 5 digits) are 

**==> picture [246 x 65] intentionally omitted <==**

radius 3 _σ_ (top right panel) where _σ_ = (2 _π_ ) _[−]_[1] _[/]_[2] is the standard deviation of the self-dual Gaussian, and two globally-scale-invariant quasicrystals (bottom panel) of weight _k_ = 1 _._ 01 (left) and _k_ = 0 _._ 25 (right), obtained by taking a weighting function _W_ ( **v** in) _∝ v_ in _[−]_[(2+] _[k]_[)] for these two values of _k_ . 

## _2. Example 2:_ (3 + 1) _-dimensional Quasicrystals from_ II9 _,_ 1 

Now we turn to a higher-dimensional example that will discuss in the following section when we speculate about its possible physical interest. 

As our lattice Λ, we now choose the remarkable 10dimensional lattice II9 _,_ 1 (the first non-trivial even unimodular lattice) and the _E_ 10 root lattice. Its Coxeter diagram is shown in Fig. 10, and the corresponding Schläfli matrix reads 

**==> picture [224 x 115] intentionally omitted <==**

Expressed in an orthonormal basis (Cartesian coordinates), the fundamental roots are given explicitly in the caption of Fig. 10, and the Coxeter element _C_ = _R_ 0 _R_ 1 _. . . R_ 9 is 

and the corresponding projection operators are 

**==> picture [506 x 184] intentionally omitted <==**

**==> picture [137 x 73] intentionally omitted <==**

Now, in Fig. 11 we illustrate the resulting quasicrystal that results from several natural choices of the weighting function (or window): first, the self-dual quasicrystal obtained by choosing a Gaussian weighting function _W_ ( **v** in) with the self-dual width, _i.e. W_ ( **v** in) _∝_ exp( _−πv_ in[2][)][with] _v_ in[2] _[≡⟨]_ **[v]**[in] _[,]_ **[ v]**[in] _[⟩]_[(top][left][panel),][the][quasicrystal][ob-] tained by taking a circular-disk-shaped window _W_ with 

To construct a (3 + 1)-dimensional quasicrystal that is invariant under the group _G_ generated by _C_ , we must choose the physical space to be spanned by the real pair of eigenvectors **v** 0 _[±]_[and][one][of][the][four][pairs][of][complex] 

22 

**==> picture [430 x 209] intentionally omitted <==**

**==> picture [430 x 251] intentionally omitted <==**

**----- Start of picture text -----**<br>
(a) (b)<br>(c) (d)<br>**----- End of picture text -----**<br>


FIG. 11: Four variants of the (1 + 1)D spacetime quasicrystal constructed from the odd self-dual lattice I3 _,_ 1 in Sec. IV D 1. Upper left: A patch of the self-dual variant of the quasicrystal ( _i.e._ based on the Gaussian weighting function _W_ ( **v** in) _∝_ exp( _−πvin_[2][)][with] _[v]_ in[2] _[≡⟨]_ **[v]**[in] _[,]_ **[ v]**[in] _[⟩]_[).][Upper][right:][The][same][patch][in][the][variant][based][on][a][circular] window of radius 3 _σ_ , where _σ_ = (2 _π_ ) _[−]_[1] _[/]_[2] is the standard deviation of the self-dual Gaussian weighting function. Lower left: The same patch in a variant of the quasicrystal which is scale-invariant with weight _k_ = 1 _._ 01 (so constructed using weighting function _W_ ( **v** in) _∝ vin[−]_[(2+1] _[.]_[01)] ). Lower right: The same patch in a variant of the quasicrystal which is scale-invariant with weight _k_ = 0 _._ 25 (so constructed using weighting function _W_ ( **v** in) _∝ vin[−]_[(2+0] _[.]_[25)] ). In both lower panels, a singular central peak has been removed from the origin (this singular peak would be absent if we use any shifted lattice Λ **[t]** with **t** _∈/_ Λ. Both of the power laws (characterized by _k_ = 1 _._ 01 and _k_ = 0 _._ 25) fall steeply enough to give a finite mass in a finite region; but only the first ( _k_ = 1 _._ 01) satisfies the criterion for yielding a translationbounded complex measure (see Lemma 9.5 in [5]). Note the upper left panel only includes peaks with amplitude _>_ 10 _[−]_[3] , while the lower left and right panels only include peaks with amplitude _>_ 10 _[−]_[6] (since, in these three panels, if all peaks are included, they densely fill the plane, though most have negligibly tiny coefficients). 

23 

conjugate eigenvectors. For example, if we choose the first pair of complex conjugate eigenvectors **v** 1 _[±]_[we obtain] the projection operators 

**==> picture [173 x 71] intentionally omitted <==**

But, instead of the pair **v** 1 _[±]_[,][we][could][alternatively][have] chosen the pair **v** 2 _[±]_[,] **[v]** 3 _[±]_[or] **[v]** 4 _[±]_[.] So there are four inequivalent _G_ -invariant ways to decompose _V_ = R[9] _[,]_[1] into _V_ ph = R[3] _[,]_[1] and _V_ in = R[6] _[,]_[0] , with each splitting giving rise to a different type of quasicrystal. 

Here we propose a new geometric picture for how our 4D universe might be embedded in a higher-dimensional spacetime (completely different from the usual KaluzaKlein picture.) Although our proposal is logically independent of string theory, superstrings provides an intriguing motivation, as we now explain. 

## _1. Classical Picture: Irrational Spacetime_ 

**==> picture [20 x 10] intentionally omitted <==**

**----- Start of picture text -----**<br>
( q,p)<br>**----- End of picture text -----**<br>


Finally, for any of these four inequivalent decompositions, our final choice is the weighting function: once again, the two most natural choices are the Gaussianself-dual weighting function, or the power-law weighting function which is globally scale invariant with weight _w_ . 

Although these (3 + 1) dimensional quasicrystals are too high dimensional to display explicitly, we can construct them numerically in exactly the same way as we did in the previous (1 + 1) dimensional examples. 

## **V. SPACETIME QUASICRYSTALS: PHYSICAL SPECULATIONS** 

So far, this paper has focused on developing the mathematical formalism necessary to construct spacetime quasicrystals, and constructing the first examples. But, in this final section, we can’t resist offering some admittedly-half-baked speculations about how such spacetime quasicrystals might relate to the real world. 

## **A. The Universe in a Nutshell** 

Superstring theory [47–50] has been much-studied as a candidate unified theory; but mathematical consistency requires the superstring to live in a (9 + 1) dimensional target space (to cancel the worldsheet Weyl anomaly). 

To reconcile this with the (3 + 1) dimensional universe we observe, the standard approach is to imagine (a modern variant of) the Kaluza-Klein picture in which four of the ten dimensions are large and non-compact, while the remaining six “extra” spatial dimensions are “compactified” (ı.e. curled up into an unobservably tiny 6D compact manifold). Alas, this picture so far does not have any observational evidence in its favour, and arguably creates more problems than its solves. In particular, stabilizing the six extra dimensions in a way that agrees with observations has been a notoriously difficult, and has driven theorists to consider awkwardly complex mechanisms that are often compared to Rube-Goldberg machines, and lead to a vast “string landscape” of possible vacua for 4D spacetime. 

FIG. 12: Case I: the line’s slope is a rational number _p/q_ , with _p_ and _q_ relatively prime integers. Then, if one moves _q_ steps in the _x_ -direction and _p_ steps in the _y_ -direction, one returns to the same point on the torus R[2] _/_ Z[2] . Upon compactification (identification of the red edges on the square fundamental cell for the lattice), the origin becomes identified with any other lattice point. Thus, after compactification, the rational line will eventually come back to itself. However, if the line is irrationally sloped (case II), then no point of the lattice will belong to the line. Such a line densely fills the torus, extends indefinitely on it and avoids ever crossing itself as it wraps around the torus. 

The most well studied compactifications of string theory are the _toroidal_ compactifications: here one takes _m_ of the target-space dimensions to be curled up in an _m_ - dimensional torus _T[m]_ , which is constructed by taking _m_ -dimensional flat space R _[m]_ modulo an _m_ -dimensional lattice Λ _m_ : _T[m]_ = R _[m] /_ Λ _m_ . Due to stringy effects (in particular _T_ -duality), such compactifications can have much higher symmetry than one would naively expect based on the isometry group of the compactified target spacetime. In Ref. [26], Moore studied such toroidal compactifications in generality, including the possibility of compactifying the time direction! He found that the _most symmetric_ toroidal compactification of the superstring was obtained when _all 10 dimensions_ of the target space were compactified on the 10D Lorentzian torus 

24 

_T_[9] _[,]_[1] constructed by taking 10D Minkowski space R[9] _[,]_[1] modulo the 10D even self-dual Lorentzian lattice Λ9 _,_ 1: _T_[9] _[,]_[1] = R[9] _[,]_[1] _/_ II9 _,_ 1. 

This most-symmetric superstring compactification was assumed to be unphysical, and of purely academic interest, for two reasons: (i) first, because if all ten dimensions are compactified at an ultra-microscopic scale, then one seems to be left without any remaining non-compact directions to serve as the (3+1) macroscopic directions we observe; and (ii) second, because all directions (including time) are compactified, then the target spacetime has closed time-like curves which are usually assumed to be pathological, since they seem to be paradoxical and at odds with the causality properties of our universe. 

However, the previous section’s spacetime quasicrystal construction suggests a way around this conclusion. 

To see why, let us first warm up with a simplified 2D example: Consider the 2D square lattice Λ2 in the 2D Euclidean plane R[2] ; and a 1D line of slope _σ_ cutting through the lattice. Now if we mod out R[2] by the 2D lattice Λ2, we obtain the torus _T_[2] = R[2] _/_ Λ2; and the 1D line in R[2] is mapped to a 1D curve on the torus _T_[2] (see the blue line in Fig. 12). If the original 1D line in R[2] had a _rational_ slope _σ_ = _p/q_ (where _p_ and _q_ are relatively prime integers), it is mapped to a _closed_ curve of _finite_ length on _T_[2] , since the curve comes back joins up with itself after wrapping _p_ times _around_ the _T_[2] ’s hole, and _q_ times _through_ the _T_[2] ’s hole (top panel in Fig. 12). By contrast, if the original line in R[2] had an _irrational_ slope _σ_ , it is mapped to an _open_ curve of _infinite_ length on _T_[2] , since the curve never joins up with itself, and instead wraps around and around the _T_[2] , densely covering it (bottom panel in Fig. 12). In this case, an ant confined to the line would inhabit a 1D world of infinite extent, even though it is embedded in a compact 2D torus of finite area! 

Now return to the 10D example of interest: consider the 10D Lorentzian lattice II9 _,_ 1 in 10D Minkowski space R[9] _[,]_[1] . We have seen in Sec. IV D 2 that the Coxeter element _C_ of II9 _,_ 1 generates a non-crystallographic group _G_ that group induces a decomposition _V_ = _V_ ph _⊕ V_ in, where _V_ ph = R[3] _[,]_[1] (a copy of 4D Minkowski space) and _V_ in = R[6] _[,]_[0] (a copy of 6D Euclidean space) transform under two different representations ( _ρ_ 3 _,_ 1 and _ρ_ 6 _,_ 0) of _G_ . Crucially, since _G_ is non-crystallographic, this 4D Minkowski subspace _V_ ph = R[3] _[,]_[1] is _completely irrational_ with respect to the lattice II9 _,_ 1 ( _i.e._ it does not intersect any points in the lattice II9 _,_ 1, except for the origin). So now, if we mod out R[9] _[,]_[1] by the lattice II9 _,_ 1, we obtain the 10D Lorentzian torus _T_[9] _[,]_[1] = R[9] _[,]_[1] _/_ II9 _,_ 1; and the irrational 4D Minkowski subspace _V_ ph = R[3] _[,]_[1] is mapped to a (3+1)D surface on the _T_[9] _[,]_[1] , which densely fills the torus, wrapping around and around it without ever intersecting itself (like the blue line in the lower panel of Fig. 12). 

Wigner realized that different types of elementary particles are characterized by the way in which they transform under the fundamental symmetries of the theory. In particular, elementary particles that transform as the 

**==> picture [209 x 201] intentionally omitted <==**

FIG. 13: Upon compactification, all points along the blue line can be identified with a point within the first square, which has been turned into a 2D torus. By extension, the full infinite blue line is mapped within the square. The game resembles “Pac-Man”: whenever the line hits the boundary of the square, it restarts in the opposite edge from its equivalent point (up to edgeidentification). This is depicted at the background within the zoomed-in square. Thus, the whole infinite 1D blue line can fit inside a tiny 2D torus. The no self-crossing condition follows from irrationality. Extrapolating to the idea that the blue line represents our 4D spacetime living within 10 dimensions, the whole infinite universe can fit in a tiny nutshell! Figure adapted from Hawking’s [51]. 

representation _ρ_ 3 _,_ 1 of _G_ would be confined to the irrational (3 + 1)-dimensional surface that transforms in the appropriate way. A being made of such particles would regard themselves as living in an _infinite_ (non-compact) 4D Minkowski space, with _no closed timelike curves_ , despite the fact that this 4D spacetime is embedded in a 10D torus _T_[9] _[,]_[1] of finite volume, with all 10 dimensions compactified (including the time direction)! 

In other words, this picture fits an infinite (3 + 1)D universe in a (9 + 1)D nutshell (see Fig. 13). 

## _2. Hierarchy Puzzles: Cartoon Picture_ 

Now let us see how this picture might be helpful in explaining some of the large hierarchies between three fundamental dimensional scales in Nature: the Planck scale _M_ Pl _∼_ 10[18] GeV, the electroweak scale _M_ EW _∼_ 10[3] GeV and the vacuum energy scale _M_ vac _∼_ 10 _[−]_[12] GeV. 

To set the stage, consider the action for the standard model of particle physics coupled to gravity. Written in its symmetric form, almost all of the terms have dimension _less_ coefficients, and only three have dimension _ful_ co- 

25 

efficients. Consider these three dimensionful terms: 

**==> picture [235 x 54] intentionally omitted <==**

namely, the quadratic self-coupling _M_ EW[2][(] _[h][†][h]_[)][of][the] Higgs doublet _h_ (responsible for the Higgs mechanism), the Einstein-Hilbert term _M_ Pl[2] _[R]_[ (responsible for gravity)] and the vacuum energy term _M_ vac[4][(responsible][for][the] universe’s slowly accelerating expansion today). 

Historically, gravity was discovered before the standard model of particle physics; but for motivational purposes, imagine a counterfactual history where it was the other way around. To a physicist who only knew about the standard model, it would seem that there was only _one_ dimensionful term in the action (the Higgs term), and hence only _one_ fundamental scale in nature: _M_ EW. 

If we then informed this physicist of the existence of gravity, and two additional dimensionful terms in the action, they would probably guess the order of magnitude of these new coefficients was set by the only scale they were aware of ( _M_ EW) – _i.e._ they might guess the new terms would be of order � _d_[4] _x[√] −g_ ( _M_ EW[2] _[R]_[+] _[M]_[ 4] EW[)][.] They would be shocked to discover that, in reality, the coefficient of the Einstein-Hilbert term (proportional to the Ricci curvature _R_ ) was so much _larger_ than expected (by a factor of 10[30] ), while the coefficient of the vacuum energy term (proportional to the overall volume of spacetime) was so much _smaller_ than expected (by a factor of 10[60] ). In other words, they would be shocked that there was such a _high cost_ (in terms of action) for _bending_ spacetime, and such a _low cost_ for _stretching_ spacetime. 

From a “cartoon” standpoint, the picture presented in Sec. V A 1 seems like it might be a promising starting point for explaining these surprising qualitative features. On the one hand, the fact that the irrationallysloped 4D Minkowski slice R[3] _[,]_[1] _densely_ fills the 10D torus _T_[9] _[,]_[1] seems like it might explain why R[3] _[,]_[1] is so _hard_ to bend (because any given portion of the R[3] _[,]_[1] is infinitely tightly “hemmed in” in the extra dimensions between other infinitely-close neighbouring portions of the R[3] _[,]_[1] , like the blue curve in the lower panel of Fig. 12). On the other hand, the fact that the R[3] _[,]_[1] slice is infinite in extent (like the blue curve in the bottom panel of Fig. 12) rather than rejoining itself after a finite distance (like the blue curve in the top panel of Fig. 12) might explain why it is so _easy_ to stretch (since it has no intrinsic length scale, and nothing to obstruct or “push back against” rescaling it). Moreover, we have seen that the associated C&P quasicrystals – and in particular the relevant (3 + 1)D quasicrystals constructed in Sec. IV D 2 – have a global discrete scale invariance (which, again, corresponds to low cost in action for rescaling spacetime). 

**==> picture [209 x 201] intentionally omitted <==**

FIG. 14: Enter Quantum Fluctuations. Now the line is not infinitely thin so it will eventually touch a point of the higher-dimensional lattice, and hence the corresponding curve on the torus will eventually intersect/overlap itself. 

## _3. Hierarchy Puzzles: Seesaw Mechanism_ 

We now attempt to go beyond the previous section’s cartoon picture, to suggest a (semi-)quantitative argument for how this picture might help explain the observed seesaw relation between _M_ vac and _M_ Pl: 

**==> picture [163 x 13] intentionally omitted <==**

The discussion in Secs. V A 1, V A 2 considered an idealized, classical picture, in which the 4D Minkowski slice (densely filling the 10D spacetime torus) was taken to be infinitely “thin” in the six extra dimensions. But a real object won’t be infinitely thin; it will have some finite thickness due to quantum fluctuations (see Fig. 14). 

To analyze the impact of such fluctuations, consider the 10D torus at some moment in time: then we have a 3D irrationally-sloped spatial slice (with 6 extra/transverse directions) densely filling a 9D spatial torus. We will refer to this 3D slice as a “3-brane” for short. And instead of assuming 6 extra dimensions from the outset, it will be instructive to initially analyze a more general picture with _n_ extra dimensions, so the 3-brane densely fills a (3 + _n_ )D spatial torus. 

Quantum fluctuations effectively give the 3-brane a finite non-zero thickness in the extra dimensions. Let us imagine this transverse quantum thickness to be the Planck length _lpl_ = _M_ Pl _[−]_[1][;][and][hence,][since][the][slice][has] _n_ transverse dimensions, its _n_ D transverse volume _Vn_ is 

**==> picture [149 x 12] intentionally omitted <==**

This 3-brane lives within a (3 + _n_ )D spatial torus _T_[3+] _[n]_ of linear size _L_ , and hence (3 + _n_ )D volume 

**==> picture [154 x 13] intentionally omitted <==**

26 

Since the 3-brane is _densely_ packed within the torus _T_[3+] _[n]_ , its 3-volume _V_ 3 (along the 3-brane) times its _n_ D volume _Vn_ (transverse to the 3-brane) must equal the torus’s volume _V_ 3+ _n_ : 

**==> picture [154 x 11] intentionally omitted <==**

Thus, we have a seesaw relation between _V_ 3 and _Vn_ (for fixed _V_ 3+ _n_ ): when the 3-brane is infinitely thin ( _Vn →_ 0) its 3-volume can be infinite ( _V_ 3 _→∞_ ) – indeed, this was our previous classical picture; but if quantum fluctuations give the 3-brane a finite non-zero thickness ( _Vn >_ 0), its 3-volume must also become finite ( _V_ 3 _< ∞_ ) in order to still fit inside the torus’s compact volume _V_ 3+ _n_ ; and the larger the transverse thickness _V_ 6, the smaller the spatial 3-volume _V_ 3 of “our 3-brane.” 

Let us now see how this “volume seesaw” (57) might be converted into the observed “mass seesaw” (54). The conversion requires two key physical inputs: 

1. For starters, how should we interpret the finite 3-volume of our 3-brane? The standard ΛCDM model of cosmology [52, 53] suggests a natural and intriguing answer. Since our universe is observed to have positive vacuum energy density _M_ vac[4][,][Ein-] stein’s equations imply that we are surrounded by a “de Sitter horizon” of radius _HdS[−]_[1][,][and][hence][are] limited to only ever observe or communicate with a finite portion of our universe, with finite spatial 3- volume _HdS[−]_[3][,][where] _[H][dS]_[is][the][de][Sitter][expansion] rate, determined by the Friedmann equation 

**==> picture [188 x 22] intentionally omitted <==**

In other words, cosmological observations have led us to the surprising conclusion that our universe effectively has finite spatial 3-volume. Could this be the _same_ as the finite spatial 3-volume _V_ 3 of our 3-brane? With this identification, 

**==> picture [176 x 13] intentionally omitted <==**

and we can substitute Eqs. (55, 56, 59) into the volume seesaw (57) to obtain 

**==> picture [167 x 13] intentionally omitted <==**

2. The next crucial step is to imagine (following _e.g._ [54]), that – in contrast to the rest of the standard model fields – gravity is not confined to the 3-brane, so that the higher-dimensional (4 + _n_ dimensional) Planck mass _M_ 4+ _n_ , with associated higher-dimensional Einstein-Hilbert term � _d_[4+] _[n] x[√] −g_ 4+ _nM_ 4+[2+] _n[n][R]_[4+] _[n]_[is related to the lower-] dimensional (4 dimensional) Planck mass _M_ 4, with associated lower-dimensional Einstein-Hilbert term � _d_[4] _x[√] −g_ 4 _M_ 4[2] _[R]_[4][,] by integrating over the full extra-dimensional volume of the torus _L[n]_ to obtain 

**==> picture [159 x 14] intentionally omitted <==**

Here _M_ 4 is the observed (4D) Planck mass _M_ Pl, but what should we take for the higher-dimensional Planck mass _M_ 4+ _n_ ? Again following _e.g._ [54], we imagine that the enormous hierarchy between the _M_ Pl and _M_ EW is a manifestation of the fact that we are confined to a lower-dimensional slice of spacetime, rather than perceiving the higher-dimensional spacetime. In other words, whereas the lowerdimensional Planck mass has an enormous hierarchy relative to the electroweak scale ( _M_ 4 = _M_ Pl _≫ M_ EW), the higher-dimensional Planck mass has no such hierarchy ( _M_ 4+ _n ≈ M_ EW). With this identification, Eq. (62) becomes 

**==> picture [160 x 13] intentionally omitted <==**

Finally, we can combine Eqs. (60) and (62), to eliminate _L_ and obtain 

**==> picture [191 x 19] intentionally omitted <==**

Strikingly, this reduces to the observed seesaw relation (54) precisely when there are _n_ = 6 extra dimensions, just as in the scenario proposed here! 

## **B. Other Speculations and Suggestions** 

Finally, let us end by briefly mentioning some other connections of spacetime quasicrystals to physics, as interesting topics for future investigation: 

- Given their discrete scale invariance, quasicrystals provide natural mathematical structures on which to discretize and study systems in which (exact or approximate) scale or conformal invariance plays an important role ( _e.g._ QFTs near their fixed points, condensed matter systems near their critical points, or our universe near the Big Bang). 

- Scale-symmetric quasicrystals, in particular the Ammann-Beenker tilings, have recently shown to be efficient in solving the general-case NP-complete problem of finding Hamiltonian cycles ( _i.e._ closed loops on a graph visiting each vertex precisely once) [55]. Since many interesting problems in physics fall in the NP complexity class, this result hints towards the fact that quasicrystals are essentially as powerful (if not more) as periodic lattices in simplifying certain physical problems. It would be interesting to understand the graph-theoretic properties of spacetime quasicrystals and see what kind of problems their special properties can help us solve. 

- Spacetime quasicrystals may be of interest in studying quantum gravity, as explicit, mathematically natural models for discretized spacetime, with many interesting, non-trivial, and counterintuitive properties, and a high degree of (orientational and scale) symmetry (and quasi-symmetry). 

27 

- In particular, they provide a novel class of causal sets [56, 57], very different from either Lorentzian lattices or random sets. 

- Due to their discrete scale invariance, they may be especially relevant to quantum gravity approaches where spacetime has a fractal, scale-invariant character ( _e.g._ asymptotic safety [58–61]). 

- There may be interesting connections between the compactification scenario we suggest in Secs. V A 1, V A 2, V A 3 and the “quasicrystalline string compactifications” idea discussed in [62, 63]. 

- There may be interesting connections to the muchstudied IKKT matrix model of Type IIB string theory (which may also be thought of as arising from D=10 super Yang-Mills theory, by compactifying all 10 dimensions of spacetime) [64, 65]. 

- There may be interesting connections between our compactification scenario (based on compactifying 10D spacetime using II9 _,_ 1 = _E_ 10 root lattice) and other investigations of the role of _E_ 10 in string theory, cosmology and the standard model [66–70]. 

- Finally, spacetime quasicrystals may yield new insights into the recently noticed, but still incompletely understood, triangle of connections between (discrete) holography and quantum error correction [71], between quantum error correction and quasicrystals [19], and between quasicrystals and (discrete) holography [20, 21]. 

## **ACKNOWLEDGMENTS** 

We thank Nikolay Bogachev, Mikhail Belolipetsky, Richard Borcherds, Gerald Höhn, Tobias Hartnick, Henna Koivusalo, Felix Flicker, Jury Radkovski, Ben Webster, and Kendrick Smith for helpful discussions. SM would like to thank the School of Physics and Astronomy and the Higgs Center for Theoretical Physics at the University of Edinburgh for the hospitality in the following occasions (Fall 2023, July 2024, Fall 2024, July 2025, Fall 2025), without which finishing this work would have been impossible. He would also like to thank the Savvas Chamberlain Family Foundation and the Hellenic Heritage Foundation for their continuous support through the Anaximandros Fellowship (and personally Savvas and Christine Chamberlain, Maria Harper, Tula Alexopoulos, Michael Lagopoulos and Tony Lee) and the AHEPA Educational Foundation for the 2024/25 Mavroyiannis Scholarship. LB is supported by the STFC Consolidated Grant “Particle Physics at the Higgs Centre.” Research at Perimeter Institute is supported by the Government of Canada through Industry Canada and by the Province of Ontario through the Ministry of Economic Development and Innovation. 

## **Appendix A: Reflection Symmetries of Odd Self-Dual Lorentzian Lattices** _Is,_ 1 

In this appendix, we summarize the reflection symmetries of the odd self-dual lattices _Is,_ 1 for dimension _s_ + 1 _≤_ 20 ( _i.e._ the dimensions for which the Coxeter group has a finite number of fundamental roots). 

For 3 _≤ s_ +1 _≤_ 18, the fundamental roots and CoxeterDynkin diagrams for the lattices I _s,_ 1 and II _s,_ 1 were determined by Vinberg in [38–40] (see Table 4A and 4B in [40] in particular). The cases _s_ + 1 = 19 _,_ 20 were then treated by Vinberg and Kaplinskaja in [41] (see also [72]). And for _s_ +1 _>_ 20 there are infinitely many fundamental roots [73]. For convenience, since some of these references are only available in Russian or German, or contain errors in the printed diagrams (e.g. in [40]), we have carefully re-checked their results, and present all the graphs here, along with a list of the fundamental roots, for all the case with a finite number of fundamental roots ( _i.e. s_ + 1 _≤_ 20). 

We follow Vinberg’s approach in Refs. [40, 41] with the difference that our fundamental roots are denoted by **r** _i_ (instead of **e** _j_ ), while our standard orthonormal (Cartesian) basis vectors are denoted by **e** _i_ (instead of **u** _i_ ); and, to align with the physicists’ notation, we label the Cartesian basis in R _[s,]_[1] as _{_ **e** _j}_ ( _j_ = 0 _, . . . , s_ ), with **e** 0 corresponding to the temporal basis vector. 

For 3 _≤ s_ + 1 _≤_ 18, the fundamental roots for the lattices I _s,_ 1 are given in Table I. For _s_ + 1 = 19 or 20, the first _s_ + 8 fundamental roots are given in Table II; while for _s_ + 1 = 19, the remaining fundamental roots are given in Table III; and for _s_ + 1 = 20, the remaining fundamental roots are given in Table IV. 

Using the fundamental roots in these tables, one can construct the corresponding Coxeter-Dynkin graphs for the lattice I _s,_ 1 in Minkowski space of dimension _d_ = _s_ +1, with 3 _≤ d ≤_ 20. In order to describe the structure of the remaining roots, we present these graphs in four batches of increasing complexity, commenting on certain properties and interesting aspects along the way. (In any dimension _d_ = _s_ + 1, the first _s_ roots form a copy of the spherical/finite Coxeter graph of type _Bs_ .) 

- **Dimensions** 3 _≤ d ≤_ 10: see Fig. 9. For these graphs, the number of fundamental roots (the rank) equals the dimension, _n_ = _d_ , so the fundamental roots form a (linearly-independent) basis for R _[s,]_[1] , and define a fundamental domain in hyperbolic space _H[s]_ bounded by _s_ + 1 mirrors (a hyperbolic _simplex_ ). 

- **Dimensions** 11 _≤ d ≤_ 14: see Fig. 15. Now the rank exceeds the dimension by one, _n_ = _d_ + 1, so the fundamental roots are over-complete, and the fundamental domain in _H[s]_ is _not_ a simplex [40]. Note a kind of 8-fold periodicity here: the graphs for 11 _≤ d ≤_ 14 are obtained from those in dimensions 3 _≤ d ≤_ 6 by ‘gluing’ them (see §4 in [6]) to a copy of _E_[˜] 8 = _E_ 9 ( _i.e._ the affine extension of _E_ 8). 

28 

|Root Index _i_|Root Vector **r**_i_|_⟨_**r**_i,_**r**_i⟩_|for which _s_|
|---|---|---|---|
|1_≤i ≤s −_1|_−_**e**_i_+**e**_i_+1|2|_s ≥_2|
|_s_|_−_**e**_s_|1|_s ≥_2|
|_s_+ 1|**e**0+**e**1+**e**2<br>**e**0+**e**1+**e**2+**e**3|1<br>2|_s_= 2<br>_s ≥_3|
|_s_+ 2|3**e**0+**e**1+_· · ·_+**e**10<br>3**e**0+**e**1+_· · ·_+**e**11|1<br>2|_s_= 10<br>_s ≥_11|
|_s_+ 3|4**e**0+ 2**e**1+**e**2+_· · ·_+**e**14<br>4**e**0+ 2**e**1+**e**2+_· · ·_+**e**15|1<br>2|_s_= 14<br>_s ≥_15|
|_s_+ 4|6**e**0+ 2(**e**1+_· · ·_+**e**7) + (**e**8+_· · ·_+**e**16)<br>4**e**0+**e**1+_· · ·_+**e**17|2<br>1|_s_= 16<br>_s_= 17|
|_s_+ 5|6**e**0+ 2(**e**1+_· · ·_+**e**7) + (**e**8+_· · ·_+**e**17)|2|_s_= 17|



TABLE I: A list of the fundamental roots for all odd self-dual lattices I _s,_ 1 with 3 _≤ s_ + 1 _≤_ 18. The indices in the first column match the labelling of the roots in the Coxeter-Dynkin graphs of Figs. 9, 15, and 16. The second column expresses each root in terms of the standard Cartesian basis _{_ **e** 0 _, . . . ,_ **e** _s}_ for R _[s,]_[1] , where **e** 0 is the unit vector along the timelike direction. The third column shows the root’s norm ( _i.e._ whether it is a short or a long root). And the fourth column explains for which _s_ ( _i.e._ in which number of spatial dimensions) a given fundamental root exists. 

|Root Index _i_|Root Vector **r**_i_|_⟨_**r**_i,_**r**_i⟩_|
|---|---|---|
|1_≤i ≤s −_1|_−_**e**_i_+**e**_i_+1|2|
|_s_|_−_**e**_s_|1|
|_s_+ 1|**e**0+**e**1+**e**2+**e**3|2|
|_s_+ 2|3**e**0+**e**1+_· · ·_+**e**11|2|
|_s_+ 3|4**e**0+ 2**e**1+**e**2+_· · ·_+**e**15|2|
|_s_+ 4|4**e**0+**e**1+_· · ·_+**e**18|2|
|_s_+ 5|5**e**0+ 3**e**1+**e**2+_· · ·_+**e**_s_|1,2|
|_s_+ 6|6**e**0+ 2(**e**1+_· · ·_+**e**7) +**e**8+_· · ·_+**e**17|2|
|_s_+ 7|7**e**0+ 3**e**1+ 2(**e**2+_· · ·_+**e**9) +**e**10+_· · ·_+**e**_s_|1,2|
|_s_+ 8|9**e**0+ 3(**e**1+_· · ·_+**e**5) + 2(**e**6+_· · ·_+**e**13) +**e**14+_· · ·_+**e**_s_|1,2|



TABLE II: A list of the first _s_ + 8 fundamental roots for the odd self-dual lattices I _s,_ 1 when _s_ + 1 = 19 or 20. The indices in the first column match the labelling of the roots in the Coxeter-Dynkin graphs of Fig. 17. The second column expresses each root in terms of the standard Cartesian basis _{_ **e** 0 _, . . . ,_ **e** _s}_ for R _[s,]_[1] , where **e** 0 is the unit vector along the timelike direction. The third column shows the root’s norm ( _i.e._ whether it is a short or a long root). 

Note a misprint in [40]: the I11 _,_ 1 graph incorrectly has a triple (rather than double) line in its I3 _,_ 1 component, obscuring this 8-fold periodicity. 

- **Dimensions** 15 _≤ d ≤_ 18: see Fig. 16. The rank continues to grow relative to the dimension : _n_ = _d_ + 2 = _s_ + 3 in dimension _d_ = 15 _,_ 16; _n_ = _d_ + 3 = _s_ + 4 in dimension _d_ = 17; and _n_ = _d_ + 4 = _s_ + 5 in dimension _d_ = 18. 

Note that in dimensions _d ≥_ 15, the Coxeter graphs 

- have non-trivial symmetries ( _e.g._ the horizontal reflection symmetry of the graph for _I_ 14 _,_ 1), are no longer trees (as they contain closed loops), and are no longer bicolorable (except when _d_ = 16) since they contain at least one closed loop of odd length. For _d ≥_ 18 they are also no longer _planar_ graphs. 

- **Dimensions** 19 _≤ d ≤_ 20: These last two graphs are the most complex, and were first worked out by Vinberg and Kaplinskaja in[41]. 

29 

**==> picture [243 x 367] intentionally omitted <==**

FIG. 15: The Coxeter-Dynkin diagrams for _Is,_ 1 for 11 _≤ s_ + 1 _≤_ 14 (with fundamental roots given in Table I). 

To explain the set of fundamental roots in these two cases, first consider the _s_ +8 fundamental roots given in Table II for both I18 _,_ 1 and I19 _,_ 1. These are sets of 26 and 27 roots, which we call Σ[(0)] 18[and][ Σ][(0)] 19[,] respectively. Then, define the subsets 

**==> picture [149 x 30] intentionally omitted <==**

consisting of only the long roots (of norm 2). These subsets Σ _[∗]_ 18[and][Σ] _[∗]_ 19[form,][respectively,][a] _[skeleton]_ Coxeter-Dynkin diagram in the shape of a tetrahedron (left panel of Fig. 17a), or a pentagon with an inscribed star (known as the _Petersen graph_ ), left panel of Fig. 17b). Note that these skeleton diagrams each have non-trivial symmetries described, respectively, by the _full_ permutation groups _S_ 4 (of order 4! = 24) and _S_ 5 (of order 5! = 120). 

Now, we obtain the _full_ set of fundamental roots (Σ _s_ ) by adding ‘extra’ roots to the skeleton set (Σ _[∗] s_[)] in such a way that the corresponding Coxeter dia- 

gram’s ( _S_ 4 or _S_ 5) symmetry is maintained. In particular, the extra roots are the roots we previously excluded from Σ[(0)] _s_ to obtain Σ _[∗] s_[,][as][well][as][any] additional roots needed to maintain the symmetry ( _S_ 4 or _S_ 5, respectively) of the Coxeter-Dynkin diagram. In particular, all the extra vertices are either **vertices of the 1st kind** , related by ( _S_ 4 or _S_ 5) symmetry to the root **r** _s_ , or **vertices of the 2nd kind** , related by symmetry to the root **r** _s_ +5. 

For Σ18, there are three vertices of the first kind (one of which is illustrated in the middle panel of Fig. 17a) and twelve vertices of the second kind (one of which is illustrated in the right panel of (Fig. 17a), yielding 22 + 3 + 12 = 37 fundamental roots in total. Finally, the full set of fundamental roots Σ18 consists of the roots **r** 1 _, . . . ,_ **r** 26 given in Table II, along with the remaining fundamental roots **r** 27 _, . . . ,_ **r** 37 given in Table III. 

For Σ19, there are five vertices of the first kind (one of which is illustrated in the middle panel of Fig. 17b) and 25 vertices of the second kind (one of which is illustrated in the right panel of Fig. 17b), yielding 25+5+20 = 50 fundamental roots in total. Fundamental roots **r** 1 _, . . . ,_ **r** 27 are given in Table II, while the remaining fundamental roots **r** 28 _, . . . ,_ **r** 50 are given in Table IV. 

## **Appendix B: Scale Factors as Algebraic Numbers** 

In this appendix, we explain some points about how to determine a quasicrystal’s scale factors algebraically from an associated number field; and we determine this number field for the self-dual Lorentzian lattices up to dimension _d_ = 10. 

Consider an sC&P quasicrystal obtained by starting from a lattice Λ, constructing its Coxeter element _C_ , and using the non-crystallographic subgroup _G ∈_ Aut(Λ) generated by _C_ to decompose _V_ as _V_ = _V_ ph _⊕ V_ in. 

The characteristic polynomial of _C_ – called the **Coxeter polynomial** _χC_ ( _λ_ ) – is a polynomial with integer coefficients, which we take to be irreducible ( _i.e._ not factorizable over Q), which corresponds to the fact that _G_ is non-crystallographic. Let _K_ denote the **splitting field** of _χC_ ( _λ_ ) – _i.e._ the smallest field extension of Q over which _χC_ ( _λ_ ) “splits” ( _i.e._ decomposes into linear factors). And let _K[′]_ denote the maximal real subfield of _K_ ( _i.e._ the largest subfield of _K_ contained in R). 

The (fundamental) units of _K[′]_ will be the quasicrystal’s (fundamental) inflation factors. 

For example, consider the Ammann-Beenker tiling (see Sec. III B 2): the Coxeter polynomial _χC_ ( _λ_ ) _∈_ Z[ _λ_ ] reads 

**==> picture [229 x 28] intentionally omitted <==**

30 

**==> picture [484 x 141] intentionally omitted <==**

**==> picture [408 x 205] intentionally omitted <==**

**----- Start of picture text -----**<br>
(a)<br>(b)<br>**----- End of picture text -----**<br>


FIG. 16: The Coxeter-Dynkin diagrams for _Is,_ 1 for 15 _≤ s_ + 1 _≤_ 18 (with fundamental roots given in Table I). 

where _ζ_ 8 = exp(2 _πi/_ 8). We see that _χC_ ( _λ_ ) cannot be factored over Q, can be fully factored over the splitting field _K_ = Q( _ζ_ 8) (a degree four extension of Q), and can be partly factored over its maximal real subfield _K[′]_ = Q( _ζ_ 8 + _ζ_ 8 _[∗]_[)][=][Q][(] _√_ 2). The inflation factors of the corresponding quasicrystal will be the units of _K[′]_ ; for the Ammann-Beenker tilings, the fundamental inflation factor – _i.e._ the fundamental unit of _K[′]_ = Z( _√_ 2) – is the silver ratio _ϵ_ = (1 + _√_ 2), and the general unit may be expressed as _±_ (1 + _√_ 2) _[m]_ ( _m ∈_ Z). 

In fact, for all the most well-known and widely-studied Euclidean quasicrystals, the associated real algebraic number fields _K[′]_ are also quadratic fields Q( _√D_ ) – and for such fields, the units always have this simple structure (that, up to a sign, they are simply all integer powers of a single fundamental unit _λ_ ). 

Once we turn to spacetime quasicrystals, we will (usually) no longer be dealing with quadratic field extensions, but with more complicated field extensions (of higher degree, and with more than one fundamental unit); but otherwise, the above considerations still apply. 

For illustration, consider the spacetime quasicrystal obtained via sC&P from the odd self-dual lattice I3 _,_ 1 (see 

Section IV D 1). The Coxeter polynomial _χC_ ( _λ_ ) is 

**==> picture [200 x 27] intentionally omitted <==**

where two of these roots ( _λ[±]_ 0[)][are][real,][two][of][them][(] _[λ][±]_ 1[)] are complex, and the larger real root _λ_[+] 0[is a Salem num-] ber. All four roots lie in the splitting field _K_ = Q[ _λ_[+] 1[]] ( _i.e._ the smallest field containing both Q and one of the complex roots of _χC_ – _e.g. λ_[+] 1[).][However,][finding][the] exact form of _λ_[+] 1[would][require][solving][a][relatively][high-] order polynomial equation (in this simple example it is just a quartic equation, which is still possible to solve, but higher-dimensional examples would involve higher-order equations that are impossible to solve in closed form). 

However, if we are just interested in our quasicrystal’s scale factors, then solving this higher-order equation is unnecessary since, as explained above, we don’t need the full splitting field _K_ , but rather its maximal real subfield _K[′]_ . The subfield _K[′]_ is not generated by a single root (like _λ_[+] 1[),][but][rather][by][the][sum][of][a][pair][of][such][roots:] _[K][′]_[=] Q[ _µj_ ] where _µj ≡ λ_[+] _j_[+] _[λ][−] j_[;][and solving for] _[ µ][j]_[=] _[ λ]_[+] _j_[+] _[λ][−] j_ is easier (requires solving a lower-order polynomial) than solving for either _λ_[+] _j_[or] _[λ][−] j_[separately.] 

31 

**==> picture [458 x 195] intentionally omitted <==**

(a) The Coxeter-Dynkin diagram for _I_ 18 _,_ 1. The left graph contains the 22 roots in the skeleton subset Σ _[∗]_ 18[and][is] symmetric under the full permutation group _S_ 4. The middle graph illustrates one (out of three) vertices of the 1st kind, while the right graph illustrates one (out of 12) vertices of the 2nd kind. In total, Σ18 has the 22+3+12 = 37 fundamental roots given in Tables II, III. 

**==> picture [484 x 167] intentionally omitted <==**

(b) The Coxeter-Dynkin diagram for _I_ 19 _,_ 1. The left graph contains the 25 roots in the skeleton subset Σ _[∗]_ 19[and][is] symmetric under the full permutation group _S_ 5. The middle graph illustrates one (out of five) vertices of the 1st kind, while the right graph illustrates one (out of 20) vertices of the 2nd kind. In total, Σ19 has the 25+5+20 = 50 fundamental roots given in Tables II, IV. 

FIG. 17: Coxeter-Dynkin diagrams for (the skeletons of) I18 _,_ 1 and I19 _,_ 1 (see text for more information). 

To see this, note that _χC_ ( _λ_ ) is (i) monic, (ii) irreis a lower order polynomial with roots ducible over Q, and (iii) palindromic ( _i.e._ its coefficients _a_ 0 _, . . . , a_ 4 satisfy _ai_ = _an−i_ ), so we can write it as[+][1][+] _[−]_ 

**==> picture [428 x 65] intentionally omitted <==**

So this quasicrystal’s fundamental scale factor is the fundamental unit of Q[ _√_ 17] (namely, 4 + _√_ 17). 

where 

We can analogously identify the roots _µj_ and field _K[′]_ = Q[ _µ_ 0] for _Is,_ 1 up to dimensions _s_ +1 = 10, as summarized in Table V. In all cases, _µ_ 0 = _λ_[+] 0[+] _[λ][−]_ 0 _[>]_[ 2][, while the] _[ µ][j]_[=] _λ_[+] _j_[+] _[ λ][−] j[<]_[2][for] _[j][≥]_[1][.][But][as][we][climb][up][the][ladder] _Q_ ( _µ_ ) = _µ_[2] _− µ −_ 4 (B2) of dimensions, the relevant field extensions _K_ and _K[′]_ 

32 

|Root Index _i_|Root Vector **r**_i_|_⟨_**r**_i,_**r**_i⟩_||
|---|---|---|---|
|27<br>28<br>29<br>30<br>31<br>32<br>33<br>34<br>35<br>36<br>37|9**e**0+ 3(**e**1+_· · ·_+**e**8) +**e**9+_· · ·_+**e**18<br>11**e**0+ 3(**e**1+_· · ·_+**e**13) +**e**14+_· · ·_+**e**18<br>15**e**0+ 5(**e**1+_· · ·_+**e**5) + 3(**e**6+_· · ·_+**e**16) +**e**17+**e**18<br>15**e**0+ 5(**e**1+_· · ·_+**e**6) + 3(**e**7+_· · ·_+**e**14) +**e**15+_· · ·_+**e**18<br>17**e**0+ 5(**e**1+_· · ·_+**e**9) + 3(**e**10+_· · ·_+**e**16) +**e**17+**e**18<br>19**e**0+ 7(**e**1+**e**2) + 5(**e**3+_· · ·_+**e**10) + 3(**e**11+_· · ·_+**e**17) +**e**18<br>21**e**0+ 7(**e**1+_· · ·_+**e**4) + 5(**e**5+_· · ·_+**e**12) + 3(**e**13+_· · ·_+**e**17) +**e**18<br>21**e**0+ 7(**e**1+_· · ·_+**e**5) + 5(**e**6+_· · ·_+**e**10) + 3(**e**13+_· · ·_+**e**18)<br>23**e**0+ 9**e**1+ 7(**e**2+_· · ·_+**e**6) + 5(**e**7+_· · ·_+**e**12) + 3(**e**13+_· · ·_+**e**18)<br>25**e**0+ 9(**e**1+**e**2) + 7(**e**3+_· · ·_+**e**8) + 5(**e**9+_· · ·_+**e**13) + 3(**e**14+_· · ·_+**e**18)<br>27**e**0+ 9(**e**1+_· · ·_+**e**4) + 7(**e**5+_· · ·_+**e**9) + 5(**e**10+_· · ·_+**e**14) + 3(**e**15+_· · ·_+**e**18)|1<br>1<br>1<br>1<br>1<br>1<br>1<br>1<br>1<br>1<br>1||



TABLE III: The remaining fundamental roots for I18 _,_ 1. 

become of higher and higher degree, with more and more fundamental units. We have only shown the units for the first three cases (the simplest, quadratic cases), but 

the units in the remaining cases, may be computed from the given information via standard methods of algebraic number theory. 

   - [16] L. S. Hollister, L. Bindi, N. Yao, G. R. Poirier, C. L. Andronicos, G. J. MacPherson, C. Lin, V. V. Distler, M. P. Eddy, A. Kostin, _et al._ , Nature Communications **5** , 4040 (2014). 

- [1] R. Penrose, Bull. Inst. Math. Appl. **10** , 266 (1974). 

- [2] M. Gardner, Scientific American **236** , 110 (1977). 

- [3] B. Grünbaum and G. C. Shephard, _Tilings and patterns_ (Courier Dover Publications, 1987). 

   - [17] L. Bindi, M. A. Pasek, C. Ma, J. Hu, G. Cheng, N. Yao, P. D. Asimow, and P. J. Steinhardt, Proceedings of the National Academy of Sciences **120** , e2215484119 (2023). 

- [4] M. Baake, A guide to mathematical quasicrystals (1999), arXiv:math-ph/9901014 [math-ph]. 

- [5] M. Baake and U. Grimm, _Aperiodic order_ , Vol. 1 (Cambridge University Press, 2013). 

   - [18] L. Bindi, W. Kolb, G. N. Eby, P. D. Asimow, T. C. Wallace, and P. J. Steinhardt, Proceedings of the National Academy of Sciences **118** , e2101350118 (2021). 

- [6] J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_ , Vol. 290 (Springer Science & Business Media, 2013). 

   - [19] Z. Li and L. Boyle, The penrose tiling is a quantum errorcorrecting code (2024), arXiv:2311.13040 [quant-ph]. 

- [7] H. S. M. Coxeter, Journal of the London Mathematical Society **s1-6** , 132 (1931), https://academic.oup.com/jlms/article-pdf/s16/2/132/2379423/s1-6-2-132.pdf. 

   - [20] L. Boyle, M. Dickens, and F. Flicker, Phys. Rev. X **10** , 011009 (2020), arXiv:1805.02665 [hep-th]. 

   - [21] L. Boyle and J. Kulp, Phys. Rev. D **111** , 046001 (2025), arXiv:2408.15316 [hep-th]. 

- [8] H. S. M. Coxeter, Annals of Mathematics **35** , 588 (1934). 

   - [22] F. Flicker, SciPost Phys. **5** , 001 (2018), arXiv:1707.09371. 

- [9] H. S. M. Coxeter, Journal of the Lon[22] don Mathematical Society **s1-10** , 21 (1935), [23] S. I. https://londmathsoc.onlinelibrary.wiley.com/doi/pdf/10.1112/jlms/s110.37.21. L. 

   - [23] S. I. Vacaru, Classical and Quantum Gravity **35** , 245009 (2018). 

   - [24] L. Friedland and A. Shagalov, Physical Review Research **6** , 023054 (2024). 

- [10] J. E. Humphreys, _Reflection Groups and Coxeter Groups_ , Cambridge Studies in Advanced Mathematics (Cambridge University Press, 1990). 

   - [25] G. He, B. Ye, R. Gong, C. Yao, Z. Liu, K. W. Murch, N. Y. Yao, and C. Zu, Physical Review X **15** , 011055 (2025). 

- [11] J.-P. Serre, _A Course in Arithmetic_ , Vol. 7 (SpringerVerlag, 1973). 

   - [26] G. Moore, Finite in all directions (1993), arXiv:hepth/9305139 [hep-th]. 

- [12] S. Lang, _Algebraic Number Theory_ , Vol. 110 (Springer Graduate Texts In Mathematics, 1994). 

   - [27] C. T. McMullen, Publications Mathématiques de l’IHÉS **95** , 151 (2002). 

- [13] J. W. S. Cassels, A. Fröhlich, _et al._ , (No Title) (1967). 

- [14] D. Shechtman, I. Blech, D. Gratias, and J. W. Cahn, Phys. Rev. Lett. **53** , 1951 (1984). 

   - [28] J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_ , Graduate Texts in Mathematics, Vol. 290 (Springer New York, NY, 2013). 

- [15] L. Bindi, P. J. Steinhardt, N. Yao, and P. J. Lu, Science **324** , 1306 (2009). 

- [29] V. G. Kac, _Infinite-dimensional Lie algebras_ (Cambridge 

33 

|_i_|Root Vector **r**_i_|_⟨_**r**_i,_**r**_i⟩_||
|---|---|---|---|
|28<br>29<br>30<br>31<br>32<br>33<br>34<br>35<br>36<br>37<br>38<br>39<br>40<br>41<br>42<br>43<br>44<br>45<br>46<br>47<br>48<br>49<br>50|6**e**0+ 2(**e**1+_· · ·_+**e**6) + (**e**7+_· · ·_+**e**19)<br>9**e**0+ 3(**e**1+_· · ·_+**e**8) + (**e**9+_· · ·_+**e**19)<br>11**e**0+ 3(**e**1+_· · ·_+**e**13) + (**e**14+_· · ·_+**e**19)<br>8**e**0+ 3(**e**1+**e**2) + 2(**e**3+_· · ·_+**e**12) + (**e**13+_· · ·_+**e**19<br>10**e**0+ 3(**e**1+_· · ·_+**e**8) + 2(**e**9+_· · ·_+**e**14) + (**e**15+_· · ·_+**e**19<br>15**e**0+ 5(**e**1+_· · ·_+**e**5) + 3(**e**6+_· · ·_+**e**16) + (**e**17+**e18**+**e**19)<br>15**e**0+ 5(**e**1+_· · ·_+**e**6) + 3(**e**7+_· · ·_+**e**14) + (**e**15+_· · ·_+**e**19)<br>12**e**0+ 4(**e**1+_· · ·_+**e**4) + 3(**e**5+_· · ·_+**e**10) + 2(**e**11+_· · ·_+**e**16) + (**e**17+**e**18+**e**19)<br>17**e**0+ 5(**e**1+_· · ·_+**e**9) + 3(**e**10+_· · ·_+**e**16) + (**e**17+**e**18+**e**19)<br>19**e**0+ 7(**e**1+**e**2) + 5(**e**3+_· · ·_+**e**10) + 3(**e**11+_· · ·_+**e**17) + (**e**18+**e**19)<br>21**e**0+ 7(**e**1+_· · ·_+**e**4) + 5(**e**5+_· · ·_+**e**11) + 3(**e**12+_· · ·_+**e**19)<br>21**e**0+ 7(**e**1+_· · ·_+**e**4) + 5(**e**5+_· · ·_+**e**12) + 3(**e**13+_· · ·_+**e**17) + (**e**18+**e**19)<br>21**e**0+ 7(**e**1+_· · ·_+**e**5) + 5(**e**6+_· · ·_+**e**10) + 3(**e**11+_· · ·_+**e**18) +**e**19<br>23**e**0+ 7(**e**1+_· · ·_+**e**7) + 5(**e**8+_· · ·_+**e**12) + 3(**e**13+_· · ·_+**e**19)<br>23**e**0+ 9**e**1+ 7(**e**2+_· · ·_+**e**6) + 5(**e**7+_· · ·_+**e**12) + 3(**e**13+_· · ·_+**e**18) +**e**19<br>25**e**0+ 9(**e**1+**e**2) + 7(**e**3+_· · ·_+**e**7) + 5(**e**8+_· · ·_+**e**14) + 3(**e**15+_· · ·_+**e**19)<br>25**e**0+ 9(**e**1+**e**2) + 7(**e**3+_· · ·_+**e**8) + 5(**e**9+_· · ·_+**e**13) + 3(**e**14+_· · ·_+**e**18) +**e**19<br>27**e**0+ 9(**e**1+_· · ·_+**e**3) + 7(**e**4+_· · ·_+**e**10) + 5(**e**11+_· · ·_+**e**14) + 3(**e**15+_· · ·_+**e**19)<br>27**e**0+ 9(**e**1+_· · ·_+**e**4) + 7(**e**5+_· · ·_+**e**8) + 5(**e**9+_· · ·_+**e**15) + 3(**e**16+_· · ·_+**e**19)<br>27**e**0+ 9(**e**1+_· · ·_+**e**4) + 7(**e**4+_· · ·_+**e**9) + 5(**e**10+_· · ·_+**e**14) + 3(**e**15+_· · ·_+**e**18) +**e**19<br>29**e**0+ 9(**e**1+_· · ·_+**e**6) + 7(**e**7+_· · ·_+**e**10) + 5(**e**10+_· · ·_+**e**15) + 3(**e**16+_· · ·_+**e**19)<br>31**e**0+ 11(**e**1+**e**2) + 9(**e**3+_· · ·_+**e**6) + 7(**e**7+_· · ·_+**e**10) + 5(**e**11+_· · ·_+**e**15) + 3(**e**16+_· · ·_+**e**19)<br>33**e**0+ 11(**e**1+**e**2+**e**3) + 9(**e**4+_· · ·_+**e**8) + 7(**e**9+_· · ·_+**e**13) + 5(**e**14+_· · ·_+**e**17) + 3(**e**16+_· · ·_+**e**19)|1<br>2<br>2<br>1<br>1<br>2<br>2<br>1<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2<br>2||



TABLE IV: The remaining fundamental roots for I19 _,_ 1 

## university press, 1990). 

- [30] M. Gardner, _Penrose Tiles to Trapdoor Ciphers: And the Return of Dr Matrix_ (Cambridge University Press, 1997). 

- [31] R. Ammann, B. Grünbaum, and G. C. Shephard, Discrete & Computational Geometry **8** , 1 (1992). 

- [32] F. P. M. Beenker, EUT report 82-WSK-04, Dept. of Mathematics and Computing Science, Eindhoven University of Technology (1982). 

- [33] V. Elser and N. J. Sloane, Journal of Physics A: Mathematical and General **20** , 6161 (1987). 

- [34] P.-P. Dechant, Advances in Applied Clifford Algebras **27** , 397–421 (2016). 

- [35] M. Baake, J. Hermisson, and P. A. Pleasants, Journal of Physics A: Mathematical and General **30** , 3029 (1997). 

- [36] D. Levine and P. J. Steinhardt, Phys. Rev. B **34** , 596 (1986). 

- [37] M. Baake, M. Scholottmann, and P. D. Jarvis, Journal of Physics A: Mathematical and General **24** , 4637 (1991). 

- [38] É. B. Vinberg, Mathematics of the USSR-Sbornik **1** , 429 

(1967). 

- [39] È. B. Vinberg, Mathematics of the USSR-Sbornik **16** , 17 (1972). 

- [40] É. B. Vinberg, Discrete subgroups of Lie groups and applications to moduli , 328 (1975). 

- [41] I. Kaplinskaja and E. Vinberg, Doklady Akademii Nauk SSSR **238** , 1273 (1978). 

- [42] J. H. Conway, Journal of Algebra **80** , 159 (1983). 

- [43] N. A’Campo, Inventiones mathematicae **33** , 61 (1976). 

- [44] K. Mukunda, _Pisot and Salem Numbers from Polynomials of Height One_ , Ph.D. thesis, Dept. of MathematicsSimon Fraser University (2007). 

- [45] B. H. Gross, E. Hironaka, and C. T. McMullen, Journal of Number Theory **129** , 1034 (2009). 

- [46] E. Newman and R. Penrose, J. Math. Phys. **3** , 566 (1962). 

- [47] M. B. Green, J. H. Schwarz, and E. Witten, _Superstring Theory Vol. 1: Introduction_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, 1988). 

34 

a 

b 

**==> picture [488 x 234] intentionally omitted <==**

TABLE V: The real field extension _K[′]_ = Q( _µ_ 0) for _Is,_ 1, up to dimension _s_ + 1 = 10. We have only given the fundamental units for the simplest (first three) cases; the fundamental units for the remaining cases may be obtained by standard computational methods in algebraic number theory. 

- [48] M. B. Green, J. H. Schwarz, and E. Witten, _Superstring Theory Vol. 2: Loop Amplitudes, Anomalies and Phenomenology_ (Cambridge University Press, 1988). 

- [49] J. Polchinski, _String theory. Vol. 1: An introduction to the bosonic string_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, 2007). 

- [50] J. Polchinski, _String theory. Vol. 2: Superstring theory and beyond_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, 2007). 

- [51] F. taken from) S. W. Hawking, _The Universe in a Nutshell_ (2001). 

- [52] V. Mukhanov, _Physical foundations of cosmology_ (Cambridge university press, 2005). 

- [53] S. Weinberg, _Cosmology_ (OUP Oxford, 2008). 

- [54] N. Arkani-Hamed, S. Dimopoulos, and G. Dvali, Physics Letters B **429** , 263 (1998). 

- [55] S. Singh, J. Lloyd, and F. Flicker, Phys. Rev. X **14** , 031005 (2024). 

- [56] L. Bombelli, J. Lee, D. Meyer, and R. Sorkin, Phys. Rev. Lett. **59** , 521 (1987). 

- [57] S. Surya, Living Rev. Rel. **22** , 5 (2019), arXiv:1903.11544 [gr-qc]. 

- [58] S. Weinberg, in _14th International School of Subnuclear Physics: Understanding the Fundamental Constitutents of Matter_ (1976). 

- [59] S. Weinberg, Ultraviolet Divergences in Quantum Theories of Gravitation, in _General Relativity: An Einstein Centenary Survey_ (1980) pp. 790–831. 

- [60] M. Niedermaier and M. Reuter, Living Rev. Rel. **9** , 5 (2006). 

- [61] N. Dupuis, L. Canet, A. Eichhorn, W. Metzner, J. M. Pawlowski, M. Tissier, and N. Wschebor, Phys. Rept. **910** , 1 (2021), arXiv:2006.04853 [cond-mat.stat-mech]. 

- [62] J. A. Harvey, G. W. Moore, and C. Vafa, Nucl. Phys. B **304** , 269 (1988). 

- [63] Z. K. Baykara, H.-C. Tarazi, and C. Vafa, Phys. Rev. D **111** , 086025 (2025), arXiv:2406.00129 [hep-th]. 

- [64] N. Ishibashi, H. Kawai, Y. Kitazawa, and A. Tsuchiya, Nucl. Phys. B **498** , 467 (1997), arXiv:hep-th/9612115. 

- [65] H. Aoki, S. Iso, H. Kawai, Y. Kitazawa, A. Tsuchiya, and T. Tada, Prog. Theor. Phys. Suppl. **134** , 47 (1999), arXiv:hep-th/9908038. 

- [66] T. Damour and M. Henneaux, Phys. Rev. Lett. **86** , 4749 (2001), arXiv:hep-th/0012172. 

- [67] T. Damour, M. Henneaux, and H. Nicolai, Phys. Rev. Lett. **89** , 221601 (2002), arXiv:hep-th/0207267. 

- [68] T. Damour, M. Henneaux, and H. Nicolai, Class. Quant. Grav. **20** , R145 (2003), arXiv:hep-th/0212256. 

- [69] A. Kleinschmidt and H. Nicolai, Phys. Lett. B **747** , 251 (2015), arXiv:1504.01586 [hep-th]. 

- [70] K. A. Meissner and H. Nicolai, JHEP **08** , 054, arXiv:2503.13155 [hep-th]. 

- [71] F. Pastawski, B. Yoshida, D. Harlow, and J. Preskill, JHEP **06** , 149, arXiv:1503.06237 [hep-th]. 

- [72] J. Meyer, Archiv der Mathematik **29** , 261 (1977). 

- [73] F. Esselmann, Journal of Number Theory **61** , 103 (1996). 

