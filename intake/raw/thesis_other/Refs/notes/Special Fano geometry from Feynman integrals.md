
1

Automatic Zoom
Phys. Lett. B 864 (2025) 139420
Available online 27 March 2025
0370-2693/© 2025 Published by Elsevier B.V. Funded by SCOAP³. This is an open access article under the CC BY license
(http://creativecommons.org/licenses/by/4.0/).Contents lists available at ScienceDirect
Physics Letters B
journal homepage: www.elsevier.com/locate/physletb
Letter
Special Fano geometry from Feynman integrals
Rolf Schimmrigk
Dept. of Physics, Indiana University South Bend, 1700 E Mishawaka Ave, South Bend, IN 46615
A R T I C L E I N F O A B S T R A C T
Editor: F. Bo One of the fundamental open questions in QFT is what kind of functions appear as Feynman integrals. In recent
years this question has often been considered in a geometric context by interpreting the polynomials that appear
in these integrals as defining algebraic varieties. One focal point of the past decade has in particular been the
class of Calabi-Yau varieties that arise in some types of Feynman integrals. A class of manifolds that includes CYs
as a special case are varieties of special Fano type. These varieties were originally introduced because the class of
CY spaces is not closed under mirror symmetry. Their Hodge structure is of a more general type and the middle
cohomology in particular is determined by two integers, the dimension of the manifold and a charge 𝑄. In the
present paper this class of manifolds is considered in the context of Feynman integrals.
Contents
1. Introduction . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 1
2. Special Fano varieties . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 2
3. Special Fano varieties in QFT . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 3
4. Feynman integrals of special Fano type . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 4
5. Conclusion . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 6
Declaration of competing interest . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 6
Acknowledgement . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 6
Data availability . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 6
References . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 7
1. Introduction
Recent years have seen a renewed effort in the understanding of the
nature of higher loop Feynman integrals in terms of both the types of
functions they generate and in terms of the geometries that they lead
to. It has in particular been recognized that Calabi-Yau varieties can ap-
pear in the parametrized form of the Feynman integrals, which led to
a march through the dimensions, starting with elliptic curves, continu-
ing with K3 surfaces and CY threefolds, and leading to CY 𝓁-folds for
particular sequences of graphs, such as the banana graphs and train-
track graphs. While the literature concerned with geometric aspects of
Feynman integrals has a long history, and is covered in books such as
[1–4] (see also refs. [5–7] for later discussions), the focus on CYs is
more recent. References for this discussion include [8–41]. Higher di-
mensional CY spaces associated to higher loop Feynman integrals have
recently also been useful in the computation of black hole scattering
E-mail addresses: rschimmr@iu.edu, netahu@yahoo.com.
amplitudes [42–46]. Calabi-Yau varieties were originally of interest in
string compactification [47], in particular in the context of mirror sym-
metry [48–50]. This framework may seem far removed from QFT and
hence it is perhaps initially surprising that they should play a special
role in QFT. This raises the question whether there are other types of
distinguished classes of manifolds that can be identified in the context
of Feynman integrals.
In the framework of string theory there are at least two reasons
why one might be interested to consider a more general class of va-
rieties that includes CYs as a special case. The first is the existence of
exactly solvable models [51], and more generally Landau-Ginzburg the-
ories [52–56]. Among these string vacua there are models for which
a Calabi-Yau compactification is not possible, which raised the ques-
tion whether such models admit a geometric construction in some other
way. This led to the introduction of the class of special Fano varieties
which were shown to encode the spectra of the critical string vacua
https://doi.org/10.1016/j.physletb.2025.139420
Received 12 January 2025; Received in revised form 10 March 2025; Accepted 23 March 2025
Physics Letters B 864 (2025) 139420
2R. Schimmrigk
[57,58]. A second reason for considering manifolds of special Fano type
is that the existence of rigid manifolds presented a difficulty in the
context of mirror symmetry of CY manifolds because such rigid spaces
seem to preclude the possibility of a mirror. This issue also motivates
the consideration of the general class of special Fano type geometries
because it provides a framework in which mirrors of rigid Calabi-Yau
varieties could be discussed [57,58]. The issue of mirror symmetry for
rigid CYs was the focus of ref. [59], where these special Fano varieties
were called generalized Calabi-Yau varieties. This latter designation has
in the meantime been used by Hitchin to describe a different class of
objects. Since Hitchin’s definition has been widely adopted, the present
paper continues to use the original name. A toric analysis of special
Fano varieties was discussed in [60], while motivic aspects were con-
sidered in [61]. Other aspects of these manifolds were discussed in refs.
[62–64].
Given the appearance of CYs in Feynman integrals it is natural to
ask whether the class of more general geometries given by special Fano
varieties is realized in quantum field theory and to what extent it pro-
vides a useful geometric framework that extends that of CY manifolds.
It is the purpose of this note to discuss this issue. It will become clear
below that many Feynman integrals that arise in the standard model
lead to Symanzik polynomials that describe varieties of special Fano
type, including several infinite sequences of higher loop graphs. These
manifolds thus provide an interesting conceptual framework for the ge-
ometric analysis of Feynman graphs that appear both in particle and
gravitational physics.
Section two of this paper defines the varieties of special Fano type
and discusses some aspects that are relevant in the context of Feynman
integrals and that were not discussed in the original papers on these
manifolds. Section three considers these varieties in the context of graph
polynomials and section four is dedicated to examples. Section five con-
cludes.
2. Special Fano varieties
The class of special Fano varieties was originally motivated by the
existence of exactly solvable string vacua, based on tensor products of
𝑁 = 2 supersymmetric minimal CFTs [51], and more generally by the
framework of Landau-Ginzburg type vacua. The construction of these
exactly solvable models [65–67] and LG vacua [55,56] led to models
with spectra that contain modes corresponding to complex deformations
but that do not have modes corresponding to Kähler deformations.1
Such models are candidates for mirror theories of rigid Calabi-Yau string
vacua and the question arose what kind of geometry could be associated
to such exactly solvable models and their Landau-Ginzburg mean field
theories. The proposal in [57] is based on a single scaling relation that
leads to varieties 𝑋 that are in general higher-dimensional spaces of
Fano type, rather than manifolds of CY type. As such these spaces have
a first Chern class 𝑐1 (𝑋) that is positive instead of vanishing, as in the
CY case. For the class considered in [57] the manifolds are however not
of general Fano type but are defined by a quantization condition that
generalizes the vanishing constraint that defines CY spaces.
It is easiest to consider Fano varieties of special type in the context of
weighted projective hypersurfaces embedded in a weighted projective
space and this will suffice for the present paper. In the notation adopted
in [48] the projective space is denoted in terms of the weights 𝑤 𝑖 as
ℙ(𝑤1,....,𝑤 𝑛+2 ) and the notation ℙ(𝑤1,....,𝑤 𝑛+2 ) [𝑑] is used to denote the set
of varieties 𝑋 𝑛 of degree 𝑑 and dimension 𝑛. When all the weights are
unity this configuration space is abbreviated as ℙ𝑛+1 [𝑑], following the
notation of [69]. In the context of vacua of critical string theory and
the issue of mirror manifolds the cohomology induced by the ambient
projective space does not contribute to the critical spectrum. Hence even
1 The list of models can be found for example in the CERN library [68].
though these spaces are Kähler, the ambient contribution to the Kähler
sector is not critical.
The quantization condition for the first Chern class of Fano varieties
of special type can be formulated as
𝑐1 (𝑋) = (𝑄 − 1)𝑑ℎ, (1)
where 𝑄 is a positive integer which has an interpretation as a Landau-
Ginzburg charge, 𝑑 is the degree of the hypersurface, and ℎ is the
pullback of the hyperplane class of the ambient space. Given an em-
bedding 𝑗 ∶ 𝑋 → ℙ(𝑤1,...,𝑤 𝑛+2 ) of the variety 𝑋 into the ambient space,
the class ℎ ∈ 𝐻2 (𝑋) is defined in terms of the unique hyperplane class
𝐻 ∈ 𝐻2 (ℙ(𝑤1,...,𝑤 𝑛+2 ) ) as ℎ = 𝑗∗ (𝐻). Written in terms of the weights 𝑤 𝑖
this constraint takes the form
𝑛+2∑
𝑖=1
𝑤 𝑖 = 𝑄𝑑. (2)
For the special case 𝑄 = 1 this condition reduces to the case of a vanish-
ing of the first Chern class and hence for 𝑄 = 1 this recovers the class
of Calabi-Yau hypersurfaces. The extension to 𝑄 > 1 in the above two
relations then defines a special class of Fano varieties within the set of
all Fano varieties, the latter of which are defined as manifolds with pos-
itive first Chern class, without any further restriction. It was shown in
[57,58] that special Fano varieties are closely related to string vacua
in the critical dimension 𝐷crit related to the dimension 𝑛 of the spe-
cial Fano manifold as 𝐷crit = (𝑛 − 2(𝑄 − 1)) and that they in particular
provide the complete spectrum of the critical dimension vacua.
One of the characteristic features of special Fano varieties is that
the Hodge decomposition of the intermediate cohomology of 𝑋 𝑛 ∈
ℙ(𝑤1,...,𝑤 𝑛+2 ) [𝑑] takes a form that depends on the charge 𝑄 as
𝐻 𝑛(𝑋 𝑛) =
𝑛−2(𝑄−1)⨁
𝑖=0
𝐻 𝑛−(𝑄−1)−𝑖,(𝑄−1)+𝑖(𝑋 𝑛). (3)
The corresponding Hodge numbers ℎ 𝑝,𝑞 = dim𝐻 𝑝,𝑞 (𝑋) are symmetric
because these spaces are of Kähler type. When 𝑄 = 1 this reduces to the
case of CYs which have cohomology of degree (𝑛, 0), while for 𝑄 > 1 the
first nontrivial group that appears in this Hodge decomposition is shifted
inward in the intermediate part of the Hodge diamond. This arises from
the fact that the differential form Ω𝑄 is given by the integral
Ω𝑄 = 1
2𝜋𝑖 ∮
𝐶
𝜎
𝑝 𝑄 (4)
where 𝑝 is the defining polynomial, 𝜎 is the projective measure
𝜎 =
𝑛+2∑
𝑖=1
(−1)𝑖−1𝑤 𝑖 𝑥𝑖 𝑑𝑥1 ∧ ⋯ ∧ ̂ 𝑑𝑥𝑖 ∧ ⋯ ∧ 𝑑𝑥𝑛+2 (5)
and 𝐶 is a closed curve that encircles the zero locus of 𝑝. Here the hat
indicates deletion of the corresponding factor.
The quantization condition of the first Chern class guarantees that
the differential form 𝜎∕𝑝 𝑄 is invariant under projective scaling. Strictly
speaking, the residue above takes values in the Hodge filtration at level
𝐹 𝑄−1𝐻 𝑛(𝑋 𝑛), where the filtration is defined as (see [70]; background
references in algebraic geometry include [71–75])
𝐹 𝑟 𝐻 𝑛(𝑋 𝑛) =
𝑟⨁
𝑗=0
𝐻 𝑛−𝑗,𝑗 (𝑋 𝑛), (6)
but because the variety is of special Fano type the image lands in
𝐻 𝑛−(𝑄−1),(𝑄−1) (𝑋 𝑛). The remaining elements of the intermediate co-
homology of the smooth fibers are obtained via the multiplication of
polynomials 𝑞(𝑥𝑖) of appropriate degree, leading to differential forms
on the complement of 𝑋 𝑛 of the form
𝜔 𝑟 = 𝑞𝜎
𝑝 𝑄+𝑟 , deg 𝑞 = (𝑄 + 𝑟)𝑑 − (𝑛 + 2). (7)
Physics Letters B 864 (2025) 139420
3R. Schimmrigk
The residue image of these forms takes values in the primitive part of
the sector 𝐹 𝑄+𝑟−1𝐻 𝑛(𝑋 𝑛) of the Hodge filtration defined above. This
primitive part is given by the kernel of the map defined on 𝐻 𝑞 (𝑋, ℚ) by
the product with 𝜔 𝑛−𝑞+1 for 𝜔 ∈ 𝐻2 (𝑋) induced by the ambient space
form. While this primitive part in general is only a subspace of the coho-
mology, the full group can be recovered via the Lefschetz decomposition
as
𝐻 𝑞 (𝑋, ℚ) = ⨁
𝑟
𝐿𝑟 𝐻 𝑞−2𝑟(𝑋, ℚ)prim, (8)
where 𝐿 denotes the multiplication by 𝜔. The cohomology 𝐻 𝑚(𝑋 𝑛) with
degrees 𝑚 < 𝑛 is determined for projective hypersurfaces by the coho-
mology of the ambient space and for weighted spaces gets contributions
from the singularities.
The form Ω𝑄 allows the identification of the cohomology group in
the Hodge decomposition that parametrizes the deformations of the
complex structure. It follows from the Maurer-Cartan integrability equa-
tion that the first order deformation of the complex structure is de-
scribed by the tangent bundle cohomology 𝐻0,1
𝜕 (𝑋, 𝑇𝑋 ), where 𝑇𝑋 is
the holomorphic part tangent bundle. For special Fano varieties 𝑋 𝑄
𝑛 of
complex dimension 𝑛 and charge 𝑄 the map is given by
𝐻0,1
𝜕 (𝑋 𝑄
𝑛 , 𝑇𝑋 𝑄
𝑛 ) ≅ 𝐻 𝑛−𝑄,𝑄(𝑋 𝑄
𝑛 ). (9)
The complex deformations of special Fano manifolds can be shown to
be unobstructed via vanishing theorems of Kodaira as well as Akizuki
and Nakano [76].
The relation between the cohomology of the special Fano variety
and the lower dimensional critical manifolds shows that certain mo-
tives of the former determine motives of the latter. This was analyzed in
some detail in [61], where motives associated to sub-sectors of the inter-
mediate cohomology 𝐻 𝑛(𝑋 𝑛) of the special Fano varieties were shown
to be isomorphic to the corresponding motives derived from the inter-
mediate cohomology of the critical manifold. The examples considered
there include special Fano varieties in configurations that appear also in
Feynman integrals, examples of which will be discussed in a later sec-
tion below. The presence of the charge 𝑄 thus decouples, in the sense
described above, the dimension of the variety determined from the Feyn-
man graph from the cohomology.
The decoupling just described between the width of the middle co-
homology from the dimension of the variety has implications for the
group generated by transformations 𝑇 that are induced on the cohomol-
ogy when solutions of the period equation are transported along closed
paths that encircle the singular points of the differential equation. The
main original result concerning the structure of 𝑇 is the monodromy
theorem of Landman [77,78]. This result states that for a variety of di-
mension 𝑛 the matrices 𝑇 that represent the monodromy action on the
middle cohomology are quasi-unipotent, with the exponent of nilpo-
tence determined by the degree of the cohomology as (𝑇 𝑁 − 𝟏)𝑛+1 = 0
for some integer 𝑁 . This formulation is adequate for CYs, see e.g. the
discussions in [79] and [24], because the width of the intermediate co-
homology of such varieties directly correlates with the dimension of
the variety. In general however the exponent that gives the degree of
nilpotence is given by the width of the Hodge decomposition. This was
conjectured by Griffiths [70] and proven later by Katz [80]. Hence the
monodromy theorem takes the stronger form
(𝑇 𝑁 − 𝟏)𝑤 𝑛 = 0, (10)
where 𝑤 𝑛 now denotes the width of the Hodge decomposition of the
intermediate cohomology of the variety. For special Fano varieties the
exponent is in particular determined not only by the dimension of the
variety but also by its charge 𝑄. This has an impact on the log degree
of the solutions of Feynman graph differential equations of special Fano
type.
The variation of the cohomology in a family of varieties leads in turn
to the variation of the periods of the variety. The cohomology class Ω𝑄
for special Fano varieties in particular can be integrated against cycles
𝛾 𝑖 ∈ 𝐻 𝑛(𝑋 𝑛), leading to
Π𝑖 = ∫
𝛾 𝑖
Ω, (11)
and more generally for the other forms in 𝐻 𝑛(𝑋 𝑛). The structure of the
periods can be described in terms of the Picard-Fuchs equation [81]. The
order of this differential operator is determined by the Hodge structure
of the intermediate cohomology, which for manifolds 𝑋 𝑛 of CY type is
directly given via the dimension 𝑛 as (𝑛 + 1). In the case of special Fano
manifolds the charge 𝑄 enters as a second characteristic that determines
the cohomology. One of the key characteristics of special Fano varieties
is that the Hodge decomposition (3) thus shows that for families 𝑋 𝑛 (𝑡 𝑖)
the order of the Picard-Fuchs differential operator 𝐷PF is affected by
the charge 𝑄. In simple cases it is reduced compared to that of Calabi-
Yau varieties, with an order given by ord 𝐷PF = (𝑛 + 3 − 2𝑄). Hence,
while Picard-Fuchs equations of special Fano varieties can be obtained
in a way similar to the case of CYs, the order of the period differential
equation is no longer given directly by the dimension of the variety.
For the cubic sevenfold 𝑋7 ∈ ℙ8 [3] this was considered in ref. [59]. For
singular varieties the motive changes its rank, as illustrated in [82] in
the context of CY varieties. As a consequence the order of the associated
differential equation changes as well.
The moduli space of complex deformations cs of special Fano va-
rieties described above are of Kähler type, with the Kähler potential 𝐾cs
determined by the form Ω𝑄 as
𝐾cs = − ln 𝑖𝑛2 −2(𝑄−1)
∫
𝑋
Ω𝑄 ∧ ̄ Ω𝑄 . (12)
By expanding Ω𝑄 in terms of a basis 𝜔 𝑖 ∈ 𝐻 𝑛(𝑋 𝑛) that is dual to a
homology basis 𝛾 𝑖 ∈ 𝐻 𝑛(𝑋 𝑛 , ℤ) with intersection form 𝑖𝑗 = 𝛾 𝑖 ⋅ 𝛾 𝑗 this
Kähler potential can be written in terms of the periods as
𝐾cs = − ln 𝑖𝑛2 −2(𝑄−1) ⃗ Π †  ⃗ Π. (13)
This potential then determines the Weil-Petersson metric 𝐺 𝑖 ̄𝑗 = 𝜕𝑖 𝜕 ̄𝑗 𝐾cs
on the moduli space of complex deformations. For the Kähler deforma-
tions the Kähler geometry is determined by the Kähler form 𝐽 on the
special Fano manifolds, with associated Kähler potential
𝐾ks = ln ∫
𝑋
𝐽 𝑛 (14)
and corresponding Kähler metric.
3. Special Fano varieties in QFT
For a Feynman graph with 𝓁 loops, 𝑛int internal lines and 𝑛ext exter-
nal momenta 𝑝 𝑖 the lattice of associated integrals in the lattice ⃗ 𝜈 ∈ ℤ𝑛int
can be written as
𝐼 ⃗𝜈 (𝑝 𝑖 , 𝑚𝑎) = ∫
𝓁∏
𝑗=1
[𝑑 𝐷 𝑘𝑗 ]
𝑛int∏
𝑎=1
1
𝐷 𝜈𝑎
𝑎 (𝑞 𝑎 , 𝑚𝑎) , (15)
where [𝑑 𝐷 𝑘𝑗 ] is the measure associated to the independent loop mo-
menta 𝑘𝑗 , the details of which depend on the adopted conventions.
𝐷 𝑎(𝑞 𝑎 , 𝑚𝑎) are the propagators of the internal lines, with momentum
flows 𝑞 𝑎(𝑘𝑗 , 𝑝 𝑖) constrained by momentum conservation in the 𝑛𝑣 =
(𝑛int + 1 − 𝓁) vertices. The exponents 𝜈𝑎 are collected in the vector 𝜈𝑎 .
The parametric representation of such integrals in terms of the Feyn-
man variables 𝑧𝑎 can be written in the following form (see for example
[1,4,83])
𝐼 ⃗𝜈 (𝑝 𝑖 , 𝑚 𝑎) = 𝑐(𝜈 𝑎 , 𝐷) ∫
𝑥𝑎≥0
(𝑛int∏
𝑎=1
𝑧 𝜈𝑎−1
𝑎 𝑑𝑧 𝑎
)
𝛿
(
1 −
𝑛int∑
𝑎=1
𝑧 𝑎
)  (𝑧 𝑎)𝜈− (𝓁+1)𝐷
2
 (𝑧 𝑎)𝜈− 𝓁𝐷
2
,
(16)
