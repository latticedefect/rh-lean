Citation: Chester, D.; Marrani, A.;
Rios, M. Beyond the Standard Model
with Six-Dimensional Spinors.
Particles 2023, 6, 144–172. https://
doi.org/10.3390/particles6010008
Academic Editor: Armen Sedrakian
Received: 8 October 2022
Revised: 25 December 2022
Accepted: 19 January 2023
Published: 28 January 2023
Copyright: © 2023 by the authors.
Licensee MDPI, Basel, Switzerland.
This article is an open access article
distributed under the terms and
conditions of the Creative Commons
Attribution (CC BY) license (https://
creativecommons.org/licenses/by/
4.0/).
Article
Beyond the Standard Model with Six-Dimensional Spinors
David Chester 1,* , Alessio Marrani 2 and Michael Rios 1,3
1 Quantum Gravity Research, Topanga, CA 90290, USA
2
Instituto de Física Teorica, Universidad de Murcia, Campus de Espinardo, E-30100 Murcia, Spain
3 Dyonica ICMQG, Los Angeles, CA 90032, USA
* Correspondence: davidc@quantumgravityresearch.org
Abstract: Six-dimensional spinors with Spin(3, 3) symmetry are utilized to efficiently encode three
generations of matter. E8(−24)
is shown to contain physically relevant subgroups with representations
for GUT groups, spacetime symmetries, three generations of the standard model fermions, and
Higgs bosons. Pati–Salam, SU(5), and Spin(10) grand unified theories are found when a single
generation is isolated. For spacetime symmetries, Spin(4, 2) may be used for conformal symmetry,
AdS5 → dS4
, or simply broken to Spin(3, 1) of a Minkowski space. Another class of representations
finds Spin(2, 2) and can give AdS3 with various GUTs. An action for three generations of fermions in
the Majorana–Weyl spinor 128 of Spin(4, 12) is found with Spin(3) flavor symmetry inside E8(−24)
.
The 128 of Spin(12, 4) can be regarded as the tangent space to a particular pseudo-Riemannian form
of the octo-octonionic Rosenfeld projective plane E8(−24)/Spin(12, 4) = (OsxO)P
2
.
Keywords: beyond the standard model; graviGUT; 6D spinors; model building; representation
theory
1. Introduction
In addition to the Pati–Salam su4 ⊕ su2 ⊕ su2 model [1–6], the e-series of Lie algebras
(e4 ∼ su5 [7–14], e5 ∼ so10 [15–31], e6 [32–39], e7 [40–42], and e8 [43–61]) is used to describe
various grand unification theories (GUTs). Additionally, string theory proposes an E8 × E8
heterotic theory [62–66]. Beyond the standard model (BSM), physics is also studied with
the infinite-dimensional exceptional Lie algebras, such as e10 [67–71] and e11 [72–74]. This
work investigates the role of e8(−24)
as the noncompact (quaternionic) real form of e8 in
unification physics, not as a single GUT model, but as a single algebra that breaks into
representations of GUT gauge algebras, spacetime algebras, fermions, and Higgs sectors.
Three generations of matter from 6D spinors via so3,3 is a feature of all of the models discussed within this work. Six-dimensional physics has been successful for additional mass terms and unitarity methods [75–77] and standard model (SM) physics [78,79],
whereas three-time physics has been discussed in supersymmetric models with multiple
superparticles [80,81], and various graviweak/graviGUT proposals [82–91] have used
so3,11 for the SM [61,92–94]. In previous work, the authors have explored branes given by
exceptional periodicity (EP) [95], and all of the so-called EP algebras e
(n)
8(−24)
(n ∈ Z
+) allow
reductions along 3-branes or 4-branes with dual magnetic brane cohomologies encoding
spinors. The n = 3 case in D = 27 + 3 was used to propose a worldvolume interpretation
for M-theory [96]. Here, we build on the result for n = 1 that e8(−24)
allows for a 3-brane
(with (3, 3) worldvolume) to be found by breaking to so4,12 → so3,11.
The double copy finds a relationship between Yang–Mills and gravity [97–104]. Given
the recent developments in the double copy and heterotic theories [105–107], this work is
complementary to these developments and the graviGUT models by finding an internal
charge space and external spacetime. For e8(−24)
, breaking so12,4 → so3,3 ⊕ so9,1 allows for
the identification of 6D spacetime and 10D charge space. (This internal charge space can
have the same signature of the critical spacetime dimension for superstring theory. Here,
Particles 2023, 6, 144–172. https://doi.org/10.3390/particles6010008 https://www.mdpi.com/journal/particles
Particles 2023, 6 145
we find that so9,1 is relevant as a charge space for the SM that is, in a sense, dual to the so10
GUT algebra in e8(−24)
). Removing a lightcone gives so11,3 and relates to branes found in
three-time supersymmetry models [80,81,108,109]. The benefit of three times allows for
three superparticles, which can be interpreted to yield three generations of fermions.
Given the difficulties of finding UV-finite quantum gravity and its small coupling
constant, GUTs were proposed to unify all of the fundamental forces besides gravity.
Recently, it has been suggested that torsion allows for UV-complete fermions [110–112],
while the Gauss–Bonnet term allows for two-loop graviton scattering [113], both of which
are related to the MacDowell–Mansouri formalism [114–117] studied in various graviGUT
models [61,118]. Grand unified theory has been studied in a supersymmetry or supergravity
context [6,18,21,24,29,36,45,47,48,52,54].
Using so3,3 spinor representations allows for e8(−24)
to describe three generations
of matter with only 128 degrees of freedom (dofs) instead of 192 dofs typically used to
describe three generations of SM fermions), which corrects aspects of the sl2,C model [61].
Complaints with E8 for unified theory [119] do not apply to 6D spacetime, as only 128
fermions are needed for three generations [120]. While E8 does not contain complex
representations, the algebra can be broken to smaller algebras with complex representations,
such as so10. Real Majorana spinors exhibiting Majorana–Weyl chiral spinor decompositions
with three independent complex subspaces with respect to D = 3 + 1 can be found with
Cl(3, 3), Cl(4, 4), Cl(11, 3), and Cl(12, 4). Additionally, the 128 spinor inside e8(−24)
relates
to (Os ⊗ O)P
2
, which is not complex, but Os contains three complex subalgebras for three
generations of chiral spinors.
While typical GUTs study algebra and add representations, the representation theory
discussed here breaks e8(−24)
alone into GUT algebras, spinors, spacetime algebras, and
Higgs representations. E8 gauge theory need not be used as a GUT in the conventional
sense in this manner; nevertheless, E8 can be used to encapsulate GUTs with spacetime by
gauging subgroups.
The manuscript is ordered as follows. Next, the representation theory of SO(10),
SU(5), Pati–Salam, and E6 GUTs is introduced. Section 2 explains how E6 GUT fits into E7
for one generation and how the magic star projection of E8 (also called the g2 decomposition
by Mukai [121]) motivates three generations [122,123]. It also introduces so3,3 spacetime
via a toy model from f4(4)
that contains various spinors. Section 3 discusses extensions of
previous (and new) graviGUT models by breaking so4,12 (with four spacelike dimensions)
to the SM spectrum. Section 4 explores additional models from so12,4 with four timelike
dimensions. Concluding remarks are given in Section 5.
A Review of Various Grand Unification Models
Gauge theories are QFTs with local symmetry whose fields are representations of the
gauge group, which can include spacetime symmetries for gauge theories of gravity. The
standard model and all GUT models are devoid of gravity, implying that fields may be
representations of the gauge group plus spacetime symmetries. Gauge theories may be
spontaneously broken when a vacuum expectation value of one of the (Higgs) fields is
taken, which finds a low-energy theory whose gauge symmetry is a subalgebra. Since
representation theory uniquely determines the field content of a theory [124], we primarily
explore the representation theory of e8(−24)
and its subalgebras throughout in order to
describe a landscape of possible models. Our notation is that a semi-simple Lie algebra
g1 ⊕ g2 ⊕ · · · ⊕ a1 as a direct sum of non-Abelian Lie algebras gi and Abelian algebras aj has
non-Abelian representations in bold and Abelian u1 charges or so1,1 weights as subscripts,
such that (a, b, . . .)c corresponds to a field in the a representation of g1, the b representation
of g2, and charge c with respect to a1.
The su3 ⊕ su2 ⊕ u1 gauge algebra of the SM can be found from the symmetry breaking
of the Pati–Salam GUT with su4 ⊕ su2 ⊕ su2 gauge symmetry [1] and the Georgi–Glashow
GUT with su5 [7]. Pati–Salam GUT allows for a fermionic unification of the quarks and the
leptons into (4, 2, 1) and (4, 1, 2) representations by treating the leptons as a fourth color.
Particles 2023, 6 146
Alternatively, su5 unifies the bosons into a single gauge group. The fermions are placed in
the 5 and 10 representations.
Both of these GUT algebras can be unified into so10 with 16 ⊕ 16 chiral spinors for
fermions since
so10 → su4,c ⊕ su2,L ⊕ su2,R
↓ ↓ (1)
su5 → su3,c ⊕ su2,L ⊕ u1,Y → su3,c ⊕ u1,e
,
where su3.c ⊕ su2,L ⊕ u1,Y is the algebra associated with the SM and u1,e describes electromagnetism. The commutative diagram in Equation (1) [125] denotes that the same
SM gauge group is found from so10 via su5 ⊕ u1 or su4 ⊕ su2 ⊕ su2. Finding u1,Y in su5 or
su5 ⊕ u1 differentiates between SU(5) or flipped SU(5) GUT [126–134]. For so10 → su5 ⊕ u1,
a right-handed neutrino is required since the 16 contains 1−5,
so10 → su5 ⊕ u1,X → su3,c ⊕ su2,L ⊕ u1,X ⊕ u1,Z → su3,c ⊕ su2,L ⊕ u1,Y, (2)
16 = 53 ⊕ 101 ⊕ 1−5
= (3, 1)3,2 ⊕ (1, 2)3,−3 ⊕ (3, 2)−1,1 ⊕ (3, 1)−1,−4 ⊕ (1, 1)−1,6 ⊕ (1, 1)−5,0,
= (3, 1) 1
3
⊕ (1, 2)− 1
2
⊕ (3, 2) 1
6
⊕ (3, 1)− 2
3
⊕ (1, 1)1 ⊕ (1, 1)0,
45 = 240 ⊕ 104 ⊕ 10−4 ⊕ 10 = (8, 1)0,0 ⊕ (1, 3)0,0 ⊕ (1, 1)0,0 ⊕ (3, 2)0,−5 ⊕ (3, 2)0,5
⊕(1, 1)0,0 ⊕ (1, 1)4,6 ⊕ (3, 2)4,1 ⊕ (3, 1)−1,−4 ⊕ (1, 1)−4,−6 ⊕ (3, 2)−4,−1 ⊕ (3, 1)−4,4
= (8, 1)0 ⊕ (1, 3)0 ⊕ (1, 1)0 ⊕ (3, 2)− 5
6
⊕ (3, 2) 5
6
⊕ (1, 1)0 ⊕ (1, 1)1
⊕(3, 2) 1
6
⊕ (3, 1)− 2
3
⊕ (1, 1)−1 ⊕ (3, 2)− 1
6
⊕ (3, 1) 2
3
,
10 = 52 ⊕ 5−2 = (3, 1)2,−2 ⊕ (1, 2)2,3 ⊕ (3, 1)−2,2 ⊕ (1, 2)−2,−3
= (3, 1)− 1
3
⊕ (1, 2) 1
2
⊕ (3, 1) 1
3
⊕ (1, 2)− 1
2
.
For standard SU(5) GUT, the U(1)Y charge QY is proportional to QZ (as shown above),
while flipped SU(5) GUT finds QY proportional to QX − QZ. The so10 GUT allows for
either a 10, 120, or a 126 Higgs [135]. Here, the 10 Higgs of so10 is shown to break to a 5
Higgs of su5. Singularities from E8 in F-theory have been argued to lead to flipped SU(5)
GUTs [133]. Earlier investigations of flipped SU(5) found a hidden SO(10) × SO(6) gauge
group [130], which may naturally fit in SO(16) ⊂ E8. Throughout, we focus on the real
form E8(−24)
to include noncompact spacetime symmetries with GUT groups.
Particles 2023, 6 147
Breaking from so10 to the su4 ⊕ su2 ⊕ su2 of Pati–Salam GUT gives
so10 → su4 ⊕ su2 ⊕ su2 → su4 ⊕ su2 ⊕ u1,R → su3,c ⊕ su2,L ⊕ u1,R ⊕ u1,B−L
→ su3,c ⊕ su2,L ⊕ u1,Y,
16 = (4, 2, 1) ⊕ (4, 1, 2) = (4, 2)0 ⊕ (4, 1)1 ⊕ (4, 1)−1 (3)
= (3, 2)0,−1 ⊕ (1, 2)0,3 ⊕ (3, 1)−1,1 ⊕ (1, 1)−1,−3 ⊕ (3, 1)1,1 ⊕ (1, 1)1,−3
= (3, 2) 1
6
⊕ (1, 2)− 1
2
⊕ (3, 1)− 2
3
⊕ (1, 1)0 ⊕ (3, 1) 1
3
⊕ (1, 1)1,
45 = (15, 1, 1) ⊕ (1, 3, 1) ⊕ (1, 1, 3) ⊕ (6, 2, 2)
= (15, 1)0 ⊕ (1, 3)0 ⊕ (1, 1)0 ⊕ (1, 1)2 ⊕ (1, 1)−2 ⊕ (6, 2)1 ⊕ (6, 2)−1
= (8, 1)0,0 ⊕ (1, 1)0,0 ⊕ (3, 1)0,−4 ⊕ (3, 1)0,4 ⊕ (1, 3)0,0 ⊕ (1, 1)0,0
⊕(1, 1)2,0 ⊕ (1, 1)−2,0 (3, 2)1,2 ⊕ (3, 2)1,−2 ⊕ (3, 2)−1,2 ⊕ (3, 2)−1,−2
= (8, 1)0 ⊕ (1, 3)0 ⊕ (1, 1)0 ⊕ (3, 1) 2
3
⊕ (3, 1)− 2
3
⊕ (1, 1)0
⊕(1, 1)1 ⊕ (1, 1)−1 ⊕ (3, 2) 1
6
⊕ (3, 2) 5
6
⊕ (3, 2)− 5
6
⊕ (3, 2)− 1
6
,
10 = (6, 1, 1) ⊕ (1, 2, 2) = (6, 1)0 ⊕ (1, 2)1 ⊕ (1, 2)−1
= (3, 1)0,2 ⊕ (3, 1)0,−2 ⊕ (1, 2)1,0 ⊕ (1, 2)−1,0
= (3, 1)− 1
3
⊕ (3, 1) 1
3
⊕ (1, 2) 1
2
⊕ (1, 2)− 1
2
,
where two algebras u1,R and u1,B−L can be mixed to give QY proportional to QR + 1
2QB−L.
The electroweak Higgs comes from (1, 2, 2), which fits into the 10 of so10. Note that
other VEVs are also required for each symmetry breaking, such as (15, 1, 1) for su4 →
su3,c ⊕ u1,B−L, (1, 1, 3) for su2,R → u1,R, and (4, 1, 2) for u1,R ⊕ u1,B−L → u1,Y [3]. In our
interpretation, we will find that the off-shell fermionic dofs allow for the symmetry breaking
to u1,Y.
The flipped Spin(10) GUT uses the algebra so10 ⊕ u1, which is a maximal subalgebra
of e6 [136,137]. Moreover, E6 GUT uses the entire 27 for describing fermions [32], which is
mathematically similar yet physically distinct from other recent work [138–141]. We rule
out this possibility with e8(−24)
, as only 16 of the 27 dofs are fermionic, which will become
more clear below. Spin(10) GUT does not provide any mechanism for naturally describing
three generations.
There are three conjugacy classes of so10 ⊕ u1 subalgebras in e6, related by inner
automorphisms of e6 itself (in turn related to so8 triality). Breaking e6 to so10 ⊕ u1 gives the
following branchings,
78 → 450 ⊕ 10 ⊕ 16−3 ⊕ 163,
27 → 161 ⊕ 10−2 ⊕ 14, (4)
where 27 and 78 are the fundamental and adjoint of e6, respectively. The trinification GUT
uses su3 ⊕ su3 ⊕ su3, a maximal and non-symmetric subalgebra of e6 [142–151]. Furthermore, e6 contains su6 ⊕ su2, which can give su6 GUT [152–155] with an additional su2 [156].
Next, e7 and e8 are shown to encapsulate e6 GUT.
2. Three Mass Generations from 6D Spacetime
2.1. Intuition from the Magic Star of e8
The only exceptional GUT algebra is e6. However, e7 and e8 contain representations
of e6 GUT. The adjoint representation of E7 contains bosons and a single generation of
fermions via
e7 → e6 ⊕ u1, (5)
133 = 78 ⊕ 1 ⊕ 27 ⊕ 27.
Particles 2023, 6 148
From the perspective of GUTs, the utility of E7 is not to generalize E6 GUT to E7 GUT
but to simply place all of the content of E6 GUT for one generation within E7. The so-called
magic star projection of e8 [122] breaks to the maximal subalgebra su3 ⊕ e6 to naturally give
three generations,
e8 → e6 ⊕ su3, (6)
248 = (78, 1) ⊕ (1, 8) ⊕ (27, 3) ⊕ (27, 3),
which can be visualized in Figure 1. As hinted by the magic star of e8 itself, three distinct
embeddings of e7 are within e8 and overlap by e6 to give three generations. Breaking
e8 → e7 gives the five-grading of contact type,
e8 → e7 ⊕ su2 → e7 ⊕ u1, (7)
248 = (133, 1) ⊕ (1, 3) ⊕ (56, 2) = 1−2 ⊕ 56−1 ⊕ (1330 ⊕ 10) ⊕ 561 ⊕ 12.
Unsurprisingly, e6 ⊕ su3 has been embedded inside e8 to give a way to extend e6 GUT
to include a family unification su3,F [50,157]. Furthermore, e8 contains su3 ⊕ su3 ⊕ su3 ⊕ su3,
suggesting a quadrification model as trinification with a global family su3,F [150]. However,
we take a different approach in this work. The only real form of e8 that has a chance
of obtaining so10 and so3,1 is e8(−24)
. While this cannot give su3,F, so3,F is suggested via
three timelike dimensions to motivate so3,3 spinors. The e8(−24)
algebra is natural for three
generations of matter that are efficiently encoded in 128 off-shell dofs.
Figure 1. The exceptional Lie algebra e8 is projected onto a g2-like root lattice, which places e6
in the center with three fundamental and three anti-fundamental representations of e6, 27 and
27, respectively.
The magic star projection of e8 in Figure 1 [158] isolates six exceptional Jordan algebras
surrounding e6 (strictly speaking, only the noncompact real forms e6(−26)
and e6(6)
admit
real forms of exceptional Jordan algebras as fundamental representations). The Peirce
decomposition of the exceptional Jordan algebra (cfr. e.g., Chap. 8 of [159]) occurs when
breaking from e6 to so10; as shown in Equation (4), three 16’s and three 16’s emerge from
e8, which are representations of so10 and give the 96 on-shell fermionic dofs. Following the
breaking of e6 → so10 shown in Equation (4), an additional 16 ⊕ 16 is contained within the
adjoint of e6 (in the center of the magic star in Figure 1). The 16 ⊕ 16 inside e6 represent
additional off-shell fermionic dofs, as e8 contains 128 spinorial roots, 96 of which are
outside of e6. As mentioned above, the magic star of e8, shown in Figure 1, allows for three
embeddings of e7 within e8, and each of them contains the same central e6. Thus, the magic
Particles 2023, 6 149
star projection of e8 provides a simple geometric way to see how three mass generations of
fermions fit inside the 128 spinor representation inside e8.
It has been stated that all GUTs besides su5 and so10 require mirror fermions [120]
unless supersymmetry is introduced. Mirror fermions must have weak hypercharge for
the right-handed chirality states instead of the left-handed. The relationship between three
generations and mirror fermions is discussed in the next section.
2.2. Three Momenta with Different Mass
In this section, so3,3 spacetime is shown to efficiently encode three Dirac spinors of
different mass in 16 off-shell dofs, provided that they have the same charge. A 4D Dirac
spinor is given by 8 off-shell dofs, implying that three generations of a particle require
24 off-shell dofs. The scattering amplitudes community utilizes massless so5,1 spinors to
encode massive 4D spinors for computational simplicity [75]. Other work also utilized
so5,1 or six dimensions for three generations [35,78]. The spacetime from so3,3 more clearly
allows for three so3,1 spacetimes as a subalgebra. The intuition for multiple time dimensions
is to encode multiple mass generations. While so1 for a single time is a trivial algebra with
no generators, so3 allows for an explanation for three generations [160–163], which we
explore here as a spacetime symmetry that generalizes the Lorentz and conformal algebras
with extra time dimensions.
To briefly show how so3,3 encodes three masses, consider a 6D massive vector p
µ¯
,
where µ¯ = −3, −2, −1, 1, 2, 3. It is clear that we can find three 4D momenta p
µ
i
for i = 1, 2,
or 3, where time is taken from µ¯ = −1, −2, or −3. Given that pµ¯ p
µ¯ = −m2
6 with a positive
signature for space,
m
2
1 = −p1,µ p
µ
1 = m
2
6 − p
2
−3 − p
2
−2
,
m
2
2 = −p2,µ p
µ
2 = m
2
6 − p
2
−3 − p
2
−1
, (8)
m
2
3 = −p3,µ p
µ
3 = m
2
6 − p
2
−2 − p
2
−1
.
This demonstrates that a 6D momentum can be projected to three generations of 4D
momenta with different masses m1, m2, and m3. To obtain 4D spinors, each momentum p
µ
i
can be decomposed into spinors via the isomorphism so3,1 ∼ sl2,C. We consider so4,4 as the
conformal group of so3,3. The three extra time dimensions in so4,4 provide a geometrical
origin of comprehensive family unification proposed by Wilczek et al. [160–163]. Ghosts
are often thought to make multiple time dimensions problematic, but here, focus is given
to spinors in D = 3 + 1 taken from representations of so3,3 and twistor representations
of so4,4.
Before diving into e8(−24)
and the eight charges associated with fermions found in
the SM, we demonstrate how f4(4)
can be used to efficiently contain spacetime symmetry
with fermions and antifermions with their mirrors in a single algebra. The fermions are
contained in the 128 of so4,12 inside e8(−24)
. The maximal and non-symmetric subalgebra
f4(4) ⊕ g2(−14)
is found within e8(−24)
[164] to give the following representations,
e8(−24) → f4(4) ⊕ g2(−14)
, (9)
248 = (52, 1) ⊕ (1, 14) ⊕ (26, 7).
Note that f4(4)
contains so4,5 as a maximal (and symmetric) subalgebra. The 16 of so4,5 can
be found inside the 26 of f4(4)
. Since f4(4)
also contains a 16, the fermions as 128 of so4,12
are contained in one 16 inside f4(4)
and seven 16’s inside (26, 7) of f4(4) ⊕ g2(−14)
. The SM
contains eight charge configurations of the electron, three up quarks, three down quarks,
and neutrino. Focusing on f4(4)
allows for the isolation of a single charge configuration,
such as the electron, giving 16 instead of 128. As shown above, the so3,3 inside f4(4)
allows
for three distinct so3,1 spacetime algebras with different timelike projections that can lead
to different masses in 4D spacetime.
Particles 2023, 6 150
As hinted at above, focusing on f4(4)
allows for a simple demonstration of how three
generations of fermions are contained inside e8(−24) before diving into all of the different
charge configurations. The f4(4)
algebra is broken in the following manner:
f4(4) → so4,5 → so4,4 → so3,3 ⊕ so1,1 → so3,1 ⊕ so1,1 ⊕ u1.
52 = 36 ⊕ 16 = 28 ⊕ 8v ⊕ 8s ⊕ 8c (10)
= 150 ⊕ 10 ⊕ 62 ⊕ 6−2 ⊕ 60 ⊕ 12 ⊕ 1−2 ⊕ 41 ⊕ 4
0
−1 ⊕ 4
0
1 ⊕ 4−1
= (3, 1)0,0 ⊕ (1, 3)0,0 ⊕ (1, 1)0,0 ⊕ (2, 2)0,2 ⊕ (2, 2)0,−2 ⊕ (1, 1)0,0
⊕(2, 2)0,0 ⊕ (1, 1)0,2 ⊕ (1, 1)0,−2 ⊕ (2, 2)2,0 ⊕ (1, 1)2,2 ⊕ (1, 1)2,−2
⊕(2, 2)−2,0 ⊕ (1, 1)−2,2 ⊕ (1, 1)−2,−2 ⊕ (1, 1)2,0 ⊕ (1, 1)−2,0
⊕(2, 1)1,1 ⊕ (1, 2)1,−1 ⊕ (1, 2)−1,1 ⊕ (2, 1)−1,−1
⊕(1, 2)1,1 ⊕ (2, 1)1,−1 ⊕ (2, 1)−1,1 ⊕ (1, 2)−1,−1.
Mirror fermions are identified when breaking so3,3 spacetime to so3,1 ⊕ u1 and thinking of
the u1 as a dummy (electric) charge (cf. the second subscript in the last step of (11)). The
weight of so1,1 (cf. the first subscript in the last step of (11)) identifies the mirror fermions
with a −1. Spinors of so3,3 combine the fermion of one chirality with the antifermion of the
opposite chirality.
While not experimentally measured, mirror fermions preserve symmetry with the
weak force, which must acquire a large mass if physical. Mirror fermions typically require
additional fermionic dofs. Given that we will use e8(−24)
to give three generations of matter
in 128 dofs, the mirror fermions in so3,1 spacetime for a single generation are created from
the on-shell dofs from the other generations in so3,3, not off-shell dofs. This subtlety leads
to three generations in 96 on-shell dofs without propagating mirror fermions from 128
off-shell dofs, not 192 as needed with D = 3 + 1 spinors. It is clear that we should not
assign e8 roots to dofs at the beginning, but rather symmetry break and see what particles
arise at lower energy phases. In generalizing to e8(−24)
, the u1 in Equation (11) will be
replaced by so10. The u1 can be thought of as providing a charge, which helps identify
fermions vs. antifermions.
To explicitly demonstrate that three generations of a single massless Dirac spinor can
be encoded in 16 off-shell degrees of freedom instead of 24, consider the 16 representation
inside f4(4)
as a Majorana spinor Ψ ∈ R16 of D = 4 + 4. Two Majorana–Weyl spinors
can be combined to make a single Majorana spinor in D = 3 + 3 and D = 4 + 4. In this
manner, the 16 = 8s ⊕ 8c spinor in D = 4 + 4 is an N = (1, 1) spinor representation with
two chiralities (if studied as a supermultiplet). The Clifford algebra Cl(4, 4) leads to a
set of 16 × 16 matrices. Next, we work towards an explicit set of projection matrices for
three generations.
Our chosen basis for Cl(4, 4) is generated by recursively taking tensor products of
Cl(1, 1) [165]. Each set of four Cl(1, 1)’s are spanned by two elements e−i and ei with
i = 1, 2, 3, 4. The signature is encoded in the index since e
2
−i = −1 and e
2
i = 1. The matrix
representation of Cl(1, 1) is given by 2 × 2 matrices,
e−i =

0 −1
1 0 
, ei =

0 1
1 0 
. (11)
Particles 2023, 6 151
Our basis of 16 × 16 matrices can then be written as
Γ
−3 = 12×2 ⊗ 12×2 ⊗ 12×2 ⊗ e−4
Γ
−2 = 12×2 ⊗ 12×2 ⊗ e−3 ⊗ e−44
Γ
−1 = 12×2 ⊗ e−2 ⊗ e−33 ⊗ e−44
Γ
0 = e−1 ⊗ e−22 ⊗ e−33 ⊗ e−44
Γ
1 = e1 ⊗ e−22 ⊗ e−33 ⊗ e−44 (12)
Γ
2 = 12×2 ⊗ e2 ⊗ e−33 ⊗ e−44
Γ
3 = 12×2 ⊗ 12×2 ⊗ e3 ⊗ e−44
Γ
4 = 12×2 ⊗ 12×2 ⊗ 12×2 ⊗ e4,
where e−ii = e−i
ei
for i = 1, 2, 3, 4.
The bivectors of Cl(4, 4) act as generators of Spin(4, 4), which can be thought of as
a conformal symmetry for D = 3 + 3. For de Sitter spacetime with an S
2
for mass-flavor
oscillations, the following isometry groups are found,
Isom(dS4) × Isom(S
2
) = Spin(4, 1) × Spin(3), (13)
where dS4 = Spin(4, 1)/Spin(3, 1) and S
2 = Spin(3)/Spin(2) provide quotient space
realizations. Interpreting Spin(3) as a flavor symmetry leads to a way to naturally isolate
three generations from a single spinor of Cl(4, 4). To find chiral projection operators with
respect to D = 3 + 1, the emergence of imaginary units must be accounted for. Fortunately,
the three extra time dimensions admit three bivectors that are isomorphic to quaternionic
imaginary units that implement Spin(3)F mass/flavor rotations,
i ≡ Γ
−2−3 = 12×2 ⊗ 12×2 ⊗ e−3 ⊗ e4,
j ≡ = Γ
−3−1 = 12×2 ⊗ e−2 ⊗ e−33 ⊗ −e4, (14)
k ≡ = Γ
−1−2 = 12×2 ⊗ e−2 ⊗ e3 ⊗ 12×2,
where ijk = −1. By focusing on the Cl(3, 4) subsector of Cl(4, 4) and removing the
extra spatial dimension, three different D = 3 + 1 chiral projection operators P
NM
±,i
can be
identified by generalizing the notion of γ
5
,
P
NM
±,1 =
1
2

116×16 ± iΓ
0123
=
1
2

116×16 ± Γ
−2−30123
,
P
NM
±,2 =
1
2

116×16 ± jΓ
0123
=
1
2

116×16 ± Γ
−3−10123
, (15)
P
NM
±,3 =
1
2

116×16 ± kΓ
0123
=
1
2

116×16 ± Γ
−1−20123
.
where P+,u and P−,i
for i = 1, 2, 3 correspond to the right- and left-chiral projection operators, respectively, and Γ
−2−30123 = Γ
−2Γ
−3Γ
0Γ
1Γ
2Γ
3
, similarly for other cases. These do not
project out the mirror fermionic states; it should not be possible to find 4 × 3 × 2 on-shell
dofs in 16 off-shell dofs. To project to the normal matter (N) and remove the mirror matter
(M), the representation theory implies that projectors for Spin(1, 1) weights are needed.
This leads to three sets of D = 3 + 1 Dirac spinors from the projectors P
N
i
,
P
N
1 =
1
2

116×16 + Γ
−14
,
P
N
2 =
1
2

116×16 + Γ
−24
, (16)
P
N
3 =
1
2

116×16 + Γ
−34
.
Particles 2023, 6 152
Three sets of Dirac spinors embedded in R8
subsectors of R16 are identified as ψi
,
ψi = P
N
i Ψ (17)
Combining both sets of projection operators allows for three sets of two projection
operators for three generations of two chiral spinors P
N
±,i
,
P
N
±,i = P
NM
±,i P
N
i
, (18)
where no summation over i is taken above. Six sets of chiral spinors can be found via P
N
±,iΨ,
λi = P
N
−,iΨ,
˜ξi = P
N
+,iΨ. (19)
As seen above, three planes with Spin(1, 1) symmetry are spanned by the fourth spatial
and one of three extra time dimensions, leading to three independent conformal subspaces
found within Cl(4, 4).
The final step to construct a Lagrangian for three generations of fermions from generalizations of Dirac matrices is to construct the analog of complex conjugation, as ψ = ψ
†γ
0
is
a spinor of C4
, while P
N
i
projects to three separate spaces of R8 ⊂ R16. Recall that C can be
embedded in R2
, such that z = a + ib is represented as a real vector (a, b)
>. Multiplication
by i and complex conjugation are conveniently implemented by generators of sl2,R or
elements of Cl(1, 1),
z
∗ = σzz =

1 0
0 −1
 a
b

=

a
−b

, (20)
iz = σ−iyz =

0 −1
1 0  a
b

=

−b
a

, (21)
where sl2,R is spanned by σx, σ−iy, and σz. By recognizing that i admits a 16 × 16 representation of the sl2,R generator σ−iy, its realization as a Kronecker product of four Cl(1, 1)
algebra elements helps identify the appropriate generalization of σz to implement the
analog of complex conjugation of the three real 8-dimensional spinors ψi
inside the 16-
dimensional spinor Ψ. Identifying three sets of 16 × 16 SL(2, R) generators Σx,j
, Σ−iy,j
, Σz,j
with j = 1, 2, 3 allows for Σz,i
to apply three independent complex conjugations
ψi = ψ
†
i γ
0 = ψ
>∗
i γ
0 = ψ
>
i Σz,iΓ
0
, (22)
where the matrix representations of Σz,i are
Σz,1 = Γ
4−2 = 12×2 ⊗ 12×2 ⊗ e−3 ⊗ −e−4,
Σz,2 = Γ
4−3 = 12×2 ⊗ 12×2 ⊗ 12×2 ⊗ e4−44, (23)
Σz,3 = Γ
4−1 = 12×2 ⊗ e−2 ⊗ e3−3 ⊗ e−4.
The three sets of SL(2, R) are contained within SL(2, C), which commutes with the Lorentz
group of spacetime and is contained and realized within Spin(4, 4) as bivectors of Cl(4, 4).
An explicit Lagrangian in terms of 16-dimensional real non-chiral spinors of Cl(4, 4)
for three massless Dirac spinors is obtained by
L = ψ1
iγ
µ
∂µψ1 + ψ2
jγ
µ
∂µψ2 + ψ3
kγ
µ
∂µψ3
= Ψ
>

3
∑
i=1
P
N>
i Σz,iΓ
0Γ
−iΓ
−3−2−1Γ
µ
∂µ
!
Ψ. (24)
Similarly, the chiral projection operators in Equation (19) can lead to three generations of
Weyl spinors.
Particles 2023, 6 153
When generalizing from F4(4)
to E8(−24)
, the non-chiral Majorana 16 spinor of Spin(4, 5)
is replaced with a chiral Majorana–Weyl 128 spinor of Spin(4, 12), which contains three
sets of off-shell 64 spinors with 32 on-shell degrees of freedom that are independent. To
construct a Lagrangian for three generations of eight independent fermions, generators of
Cl(3, 11) can be identified to give 128 × 128 matrices, giving a single Majorana spinor in
D = 3+11, which stems from a Majorana–Weyl spinor in D = 4+12. To generalize Cl(4, 4),
generators for Cl(4, 12) are identified as 256 × 256 matrices, where the chirality operator can
be identified to project to a 128-dimensional subspace for a single Majorana–Weyl spinor.
One generation of the standard model with Dirac neutrinos can be described by 16
chiral spinors, giving 64 off-shell degrees of freedom. By uplifting to D = 3 + 3 spinors,
three generations can be found in 128 off-shell degrees of freedom by applying P
N
±,i
to 16
sets of Majorana spinors in D = 3 + 3. The action for kinetic terms of three generations can
be written as
Skin =
Z
d
4
x
3
∑
i

q
†
i
Γ
−iΓ
−3−2−1σ¯
µ
∂µqi + u
†
i
Γ
−iΓ
−3−2−1σ¯
µ
∂µui + d
†
i
Γ
−iΓ
−3−2−1σ¯
µ
∂µdi
+l
†
i
Γ
−iΓ
−3−2−1σ¯
µ
∂µli + e
†
i
Γ
−iΓ
−3−2−1σ¯
µ
∂µei + ν
†
i
Γ
−iΓ
−3−2−1σ¯
µ
∂µνi

, (25)
where σ¯
µ
is the identity matrix combined with −1 times three Pauli matrices. While the
standard model is often formulated from left-chiral spinors only, this is equivalent to our
convention of choosing right-chiral spinors for weak isospin singlets ui
, di
, ei
, and νi
found
from P
N
−,i
acting on four sets of 16 spinors U, D, E, N ∈ R16 as spinors of Spin(4, 4). The
weak isospin doublets qi and li are taken as left-chiral spinors found from P
N
−,i
acting on the
same spinors U, D, E, and N, where qi contains spinors from U and D, while li contains
spinors from E and N. Note that there are three sets of U and D for three colors (indices
suppressed), resulting in eight copies of 16-spinors in total. Interaction terms are found by
uplifting partial derivatives to covariant derivatives for flavor eigenstates based on charges
found from representation theory.
By identifying the three sets of complex structures embedded in real vectors, the
following electroweak Yukawa interactions with the Higgs field Φ are shown for mass
eigenstates,
SYukawa =
Z
d
4
x

−Y
ij
u q
†
i Φ
∗uj − Y
ij
d
q
†
i Φdj − Y
ij
ν l
†
i Φ
∗
νj − Y
ij
e
l
†
i Φej + h.c.
, (26)
where uj
, dj
, νj
, and ej are mass eigenstates of weak isospin singlets in terms of right-chiral
fermions found with P
N
+,i
, while qi and li are left-chiral weak isospin doublets found from
P
N
−,i
. The q
†
i
spinor takes a transpose, yet must also implement the analog of complex
conjugation with Σz,i
. Σz,i
is also used for finding the analog of the Hermitian conjugate
term. The mass eigenvalues can be found as eigenvalues of the matrices Y
ij
f
hΦi. The
three complex subspaces overlap to give Spin(3) as imaginary quaternions for mass-flavor
oscillations and make contact with SO(3) models such as Refs. [160–163,166]. While the
Lagrangian uses spinors from D = 3 + 3, the global spacetime manifold is restricted to
D = 3 + 1.
This realization of the quaternions from Clifford algebras for three generations is
similar to recent work by Wilson [167], except here, the quaternionic units emerge naturally
from the rotations within so3,F as bivectors of Cl(3, 4), while Wilson considers Cl(3, 3) from
Cl(3, 1)H. By starting with a 16-dimensional real spinor for Cl(3, 3), it is more difficult
to identify the irreducible spinor representations of D = 3 + 3 and the Spin(3) flavor
symmetry to implement mass/flavor oscillations. By projecting on chiral states of normal
matter, Cl(4, 4) can appropriately project to six sets of chiral spinors with four off-shell
dofs, just as contained in a Weyl spinor of D = 3 + 1 and is found in the standard model.
While it is often thought that complex spinor representations are required for chiral
spinors, this is not true whenever Majorana–Weyl spinors are allowed, which occurs for the
Particles 2023, 6 154
b f 8s ⊕ 8c spinors of so8 or so4,4 in f4 and 128 spinors in all real forms of e8. The 16 spinor
in f4(4)
can also be represented by a split-octonionic spinor of O2
s
, which clearly admits
three complex subsets, since H2 ∈ O2
s and the quaternions H contain three imaginary units.
Wilson, Dray, and Manogue have recently explored the octo-octonionic structure of the e8
Lie algebra as well as a physics proposal for e8(−24)
[168,169]. While their work focuses on
recovering gluon-like fields from the noncompact algebra sl3,R, ours focuses on recovering
GUTs with standard QCD using the compact su3 algebra. The use of split octonions for
three generations of matter has been discussed by Gogberashvili [170].
This section demonstrates that three on-shell generations of Dirac fermions with complex representations can be found from a single off-shell Majorana spinor of Cl(4, 4), which
can be found as the 16 representation OsP
2 = F4(4)/Spin(5, 4). Projection operators for
three generations of chiral spinors provide an understanding of the quaternionic subspaces
of O2
s
spinors, leading to three complex subspaces in H and six in Os for two chiralities of
each generation. Since the standard model includes eight fermionic charge configurations
of the electron, three down quarks, neutrino, and three up quarks, totaling 128 off-shell
degrees of freedom contained within (Os ⊗ O)P
2 = E8(−24)/Spin(12, 4) [171]. If the standard model combined with gravity can be found in a single 248 representation of e8, it
can only be achieved if Majorana–Weyl spinors of D = 3 + 3, D = 4 + 4, D = 11 + 3, or
D = 12 + 4 are utilized, thus confirming Distler and Garibaldi’s refutation of Spin(3, 1)
spinors [119], yet placing a later conjecture of Lisi’s use of Spin(4, 4) × Spin(8) on a more
rigorous footing [61].
Rather than supposing that Spin(4, 4) × Spin(8) gauge theory should be pursued, we
propose that this structure or Spin(3, 3) × Spin(9, 1) can be viewed as a global symmetry
that is dual or hidden from the gauge theoretic structure. In this manner, these results
may be helpful for string theory, as supergravity compactifications often lead to Spin(8)
gauge symmetry, including the study of AdS4 × S
7 as a compactification of M-theory. By
considering dS4 × S
2 × S
7 as a global spacetime manifold structure, the gauge gravity
formulation of Ivanov and Niederle can be employed to find M × G symmetry with M as
a global spacetime manifold and G as a local gauge group [172]. Our notion of a unified
field theory with an internal double copy is one where M and G are treated as different
objects at low energies yet stemming from the same symmetry group at high energies.
While this sounds similar to E8 × E8 heterotic string theory [62,63], this proposal is unique
in the sense that string theory has only studied E8(−24)
in the context of magic supergravity
U-dualities [173,174], which is different. Instead, this work suggests the exploration of a
D = 12 + 4 supermembrane theory with a 4-brane and an S-dual 8-brane that contains
superalgebras of M-theory, F-theory, and S-theory [95]. A membrane realization of the high
energy theory containing all of the subsequent representation theory is outside the scope of
this work.
3. High Energy Theories from Four Spacelike Dimensions
This section looks to generalize the work of Nesti and Percacci, who used so3,11 ⊕ 64
to describe SO(10) GUT with spacetime for one generation [92,93]. Thus, we will consider
the maximal subalgebra so4,12 of e8(−24)
to have its 16-dimensional vector representation 16
with signature (s, t) = (4, 12), where s and t, respectively, denote the number of spacelike
and timelike dimensions. With the utilization of so3,3 and the intuitive picture provided by
the magic star projection of e8(−24)
(discussed in the previous section), we look to establish
how the SM and spacetime can fit into various high energy theories. Additionally, new
routes that directly lead to SU(5) and Pati–Salam GUTs that bypass so10 are found. The
utilization of e8(−24)
is more similar to a Lie group cosmology model [61] than Ref. [55], yet
we differ on the fermionic interpretations and demonstrate how this noncompact real form
connects to various GUTs.
The following breaking could be taken to isolate so3,3 spacetime,
e8(−24) → so4,12 → so3,3 ⊕ so1,9. (27)
Particles 2023, 6 155
While this breaking isolates a spacetime of interest, it introduces a Lorentzian so1,9 charge
algebra, which is not ideal for connecting with high energy theory. As it turns out, the
16 ⊕ 160 Majorana–Weyl (semi)spinors of so1,9 contain the same physical content as the
complex Weyl (semi)spinors 16 ⊕ 16 of so10. While so10 spinors separate dofs into left
and right chiralities, so1,9 spinors separates dofs into particles and antiparticles. Adding
multiple so1,1 lightcones allows for multiple mass generations, and including additional
off-shell dofs can be thought about as a fourth lightcone, giving so4,12. As we will show,
chiral so10 spinors can be found from e8(−24)
.
The notion of so1,9 charge space will be pursued in more detail in future work, but the
primary goal of this work is to establish the high energy theory inside e8(−24)
. We briefly
note that in addition to high energy GUTs, e8(−24)
also contains a dual Lorentz symmetry,
which was sought after in an attempt to understand the origins of the double copy [97]
and the low-energy nonsupersymmetric field theory limit of the KLT relations in string
theory [175]. It is quite curious to find the signature as the critical spacetime dimensions
of superstring theory; however, we should stress that this work does not look to find
spacetime inside so1,9. Isolating so6 for Pati–Salam GUT and the strong force would lead
to a commuting so1,3. This seems to be an internal symmetry that mirrors spacetime and
allows for a dual Lorentz symmetry different than the one found in pure gravity [176,177].
Similar to how there are three distinct e7 subalgebras in e8, there are also three distinct
so10’s inside e6 and three so9’s inside f4. These three distinct so10’s can be found inside
e8(−24)
, which simultaneously isolates three district so3,1’s, which fit inside so3,3. In addition
to so3,1 spacetime, so4,2 is found, which can either be used as a conformal symmetry in 3 + 1
spacetime dimensions, or allow for the introduction of AdS5 = SO(4, 2)/SO(4, 1) for a single generation. We propose a three-time generalization of AdS5, which is SO(4, 4)/SO(4, 3)
and yields dS4 × S
2 with S
2
for mass/flavor oscillations, generalizing what was found in
Ref. [61]. Isolating so4,4 in so4,12 leaves behind a commuting so8. However, in order to
connect with so10 in e8(−24)
, one must isolate a single generation.
3.1. From e8(−24)
to SO(10) GUT with Spacetime: A Threefold Way
Using so10 for GUT is the most popular model, as it unifies the bosons into a single
gauge group and a single generation of fermions into a single chiral spinor 16. Three related
ways to break to so10 and include so3,1 for spacetime,
I : so3,11 ⊕ so1,1
% &
e8(−24) → so4,12 → II : so3,1 ⊕ so1,11 → so3,1 ⊕ so10 ⊕ so1,1. (28)
& %
III : so4,2 ⊕ so10
In generalizing Nesti and Percacci’s so3,11 model [92,93] to e8(−24) with so4,12, the following
path of symmetry breaking is taken:
I : e8(−24) → so4,12 → so3,11 ⊕ so1,1 → so3,1 ⊕ so10 ⊕ so1,1,
248 = 120 ⊕ 128 = 910 ⊕ 10 ⊕ 142 ⊕ 14−2 ⊕ 641 ⊕ 640
−1
(29)
= (3, 1, 1)0 ⊕ (1, 3, 1)0 ⊕ (1, 1, 1)0 ⊕ (2, 2, 10)0 ⊕ (1, 1, 45)0
⊕(2, 2, 1)2 ⊕ (1, 1, 10)2 ⊕ (2, 2, 1)−2 ⊕ (1, 1, 10)−2
⊕(2, 1, 16)1 ⊕ (1, 2, 16)1 ⊕ (2, 1, 16)−1 ⊕ (1, 2, 16)−1.
where the breaking to so11,3 ⊕ so1,1 yields the extended Poincaré five-grading of e8(−24)
mentioned in Ref. [60]. While typical so10 GUT analysis refers to on-shell dofs via 16 ⊕ 16,
including so3,1 allows for the off-shell dofs to be accounted for, introducing (2, 1) for left
chiralities and (1, 2) for right chiralities. The so1,1 weight here is +1 for SM fermions
and antifermions, while −1 gives the mirror fermions. Simply starting with so4,12 and its
Particles 2023, 6 156
spinors only gives one generation and a mirror fermion. However, the algebraic structure
here is richer, as e8 contains three e7’s, which have a fourth “generation” shared amongst
the others (as it can be seen from the magic star projection of e8; see Figure 1), giving three
on-shell generations.
A Higgs candidate is found in (1, 1, 10)2 in (30), which was not found in Nesti and
Percacci’s model [92,93]. Various bosonic vectors are also found. These additional dofs will
be explored in subsequent work and are outside the scope of this paper.
Next, as another possible option, the spacetime can be isolated from the beginning
and shown to give the same result when breaking so1,11,
II : e8(−24) → so4,12 → so3,1 ⊕ so1,11 → so3,1 ⊕ so10 ⊕ so1,1
248 = 120 ⊕ 128 (30)
= (3, 1, 1) ⊕ (1, 3, 1) ⊕ (1, 1, 66) ⊕ (2, 2, 12) ⊕ (2, 1, 32) ⊕ (1, 2, 32)
= (3, 1, 1)0 ⊕ (1, 3, 1)0 ⊕ (1, 1, 45)0 ⊕ (1, 1, 1)0
⊕(1, 1, 10)2 ⊕ (1, 1, 10)−2 ⊕ (2, 2, 10)0 ⊕ (2, 2, 1)2 ⊕ (2, 2, 1)−2
⊕(2, 1, 16)1 ⊕ (2, 1, 16)−1 ⊕ (1, 2, 16)1 ⊕ (1, 2, 16)−1.
Removing so3,1 isolates so1,11, which happens to be the spacetime signature of F-theory.
The difference here is that so1,11 is used for a type of Lorentzian charge space rather than
spacetime. Breaking off the charge space lightcone so1,1 isolates so10 and splits the (2, 1, 32)
of so1,11 into a left-handed 16 spinor of so10 with its mirror 16, given by (2, 1, 16)1 and
(2, 1, 16)−1, respectively.
Finally, as the third possibility indicated in (29), one may also immediately isolate so10
to give so4,2,
III : e8(−24) → so4,12 → so4,2 ⊕ so10 → so3,1 ⊕ so10 ⊕ so1,1
248 = 120 ⊕ 128 = (15, 1) ⊕ (1, 45) ⊕ (6, 10) ⊕ (4, 16) ⊕ (4, 16) (31)
= (3, 1, 1)0 ⊕ (1, 3, 1)0 ⊕ (1, 1, 1)0 ⊕ (2, 2, 1)2 ⊕ (2, 2, 1)−2
⊕(1, 1, 45)0 ⊕ (2, 2, 1)0 ⊕ (1, 1, 1)2 ⊕ (1, 1, 1)−2
⊕(2, 1, 16)1 ⊕ (1, 2, 16)−1 ⊕ (1, 2, 16)1 ⊕ (2, 1, 16)−1.
This approach gives so4,2, which may be either the conformal symmetry of so3,1 or the
algebra of isometries of AdS5 (which can be broken to dS4 [178]). While so3,1 is useful
for 4D physics, dS4 is applicable for an expanding universe with a positive cosmological
constant. While typical GUT refers to the on-shell fermionic dofs only, we find that
including so3,1 ∼ sl2,C allows for the identification of off-shell fermions, such as (2, 1, 16)1.
Since so10 GUT can be embedded inside e6(−78)
and e6(−14)
, it is also possible to break
e8(−24)
to either real form of e6 [164] and obtain so10,
e8(−24) → e6(−78) ⊕ su2,1
↓ ↓
e6(−14) ⊕ su2,1 → so10 ⊕ su2,1 ⊕ u1, (32)
However, this does not allow for the isolation of so3,1 spacetime. Nevertheless, e6 may
isolate three on-shell generations from the “fourth” additional off-shell generation,
e8(−24) → e6(−78) ⊕ su2,1 → so10 ⊕ su2,1 ⊕ u1
248 = (78, 1) ⊕ (1, 8) ⊕ (27, 3) ⊕ (27, 3) (33)
= (45, 1)0 ⊕ (1, 8)0 ⊕ (1, 1)0 ⊕ (16, 1)−3 ⊕ (16, 1)3
⊕(16, 3)1 ⊕ (10, 3)−2 ⊕ (1, 3)4 ⊕ (16, 3)−1 ⊕ (10, 3)2 ⊕ (1, 3)−4,
Particles 2023, 6 157
as the 4 of so4,2 gets separated to 3 ⊕ 1 of su2,1. It appears that e6 does not directly refer
to mirror fermions, while so10 does. It is also worth noting that this approach to e6(−78)
is
dissimilar to E6 GUT, as the typical E6 GUT introduces additional fermions into the 27 of
E6, while this approach only assigns fermions to the 16 of the Peirce decomposition of 27.
Furthermore, the interpretation of 27 as an exceptional Jordan algebra over R only occurs
with e6(−26)
and e6(6)
, which, respectively, contains so1,9 ⊕ so1,1 and so5,5 ⊕ so1,1 (reduced
structure algebras of R ⊕ J2(O) and of R ⊕ J2(Os), respectively) as a subalgebra, rather
than so10 ⊕ u1. The complete comparison of so10 and so1,9 is saved for future work, and
we will not develop a full-fledged E6 GUT model here, as there are many possibilities to
consider, thus deserving separate treatment.
3.2. From e8(−24)
to Pati–Salam GUT with Spacetime: A Twofold Way
Since it is already understood that su4 ⊕ su2 ⊕ su2 GUT can be found from so10,
obtaining Pati–Salam GUT from e8 is trivial, since Section 3.1 found so10 from e8. Now, we
focus on including reference to spacetime to explicitly confirm chiralities.
To start, we break e8(−24)
through so10 to Pati–Salam with so4,2 and then to so3,1 to
ensure the appropriate chiralities and to confirm, as pointed out above, that the so1,1 weight
refers to nonmirror or mirror fermions. Breaking e8(−24)
to so10 and su4 ⊕ su2 ⊕ su2 gives
e8(−24) → so4,12 → so4,2 ⊕ so10 → so4,2 ⊕ su4 ⊕ su2 ⊕ su2 → so3,1 ⊕ su4 ⊕ su2 ⊕ su2 ⊕ so1,1
248 = 120 ⊕ 128 = (15, 1) ⊕ (1, 45) ⊕ (6, 10) ⊕ (4, 16) ⊕ (4, 16) (34)
= (15, 1, 1, 1) ⊕ (1, 15, 1, 1) ⊕ (1, 1, 3, 1) ⊕ (1, 1, 1, 3) ⊕ (1, 6, 2, 2)
⊕(6, 6, 1, 1) ⊕ (6, 1, 2, 2) ⊕ (4, 4, 2, 1) ⊕ (4, 4, 1, 2) ⊕ (4, 4, 1, 2) ⊕ (4, 4, 2, 1)
= (3, 1, 1, 1, 1)0 ⊕ (1, 3, 1, 1, 1)0 ⊕ (1, 1, 1, 1, 1)0 ⊕ (2, 2, 1, 1, 1)2
⊕(2, 2, 1, 1, 1)−2 ⊕ (1, 1, 15, 1, 1)0 ⊕ (1, 1, 1, 3, 1)0 ⊕ (1, 1, 1, 1, 3)0
⊕(1, 1, 6, 2, 2)0 ⊕ (2, 2, 6, 1, 1)0 ⊕ (1, 1, 6, 1, 1)2 ⊕ (1, 1, 6, 1, 1)−2
⊕(2, 2, 1, 2, 2)0 ⊕ (1, 1, 1, 2, 2)2 ⊕ (1, 1, 1, 2, 2)−2
⊕(2, 1, 4, 2, 1)1 ⊕ (1, 2, 4, 2, 1)−1 ⊕ (2, 1, 4, 1, 2)1 ⊕ (1, 2, 4, 1, 2)−1
⊕(1, 2, 4, 1, 2)1 ⊕ (2, 1, 4, 1, 2)−1 ⊕ (1, 2, 4, 2, 1)1 ⊕ (2, 1, 4, 2, 1)−1.
The fermions with so1,1 weight 1 correspond to one generation, while -1 weights correspond
to mirror fermions.
Next, bypassing so10, a different approach to obtaining Pati–Salam GUT that bypasses
so10 is discussed. The unification of the three forces via GUT seems computationally
motivated by the almost unification of the coupling constants of the strong and electroweak
forces [179]. With the combination of the difficulty of treating general relativity as a
quantum field theory, this tends to unify the strong force with the electroweak force before
gravity. However, treating gravity as a gauge theory may help. In particular, the frame
field can be used for a Higgs-like mechanism [180,181] for breaking from higher to lower
dimensions [182]. Furthermore, the dilaton relates to conformal symmetry breaking and
has been proposed as a Higgs candidate [183]. Furthermore, the electroweak Higgs boson
provides mass, which is a charge of gravity.
Since it appears that trivially combining the strong force with the electroweak force
under a single gauge group leads to proton decay, we demonstrate a way to unify spacetime
with the electroweak force. Starting from e8(−24)
, a new path to break to Pati–Salam GUT is
found that bypasses SO(10) GUT:
Particles 2023, 6 158
e8(−24) → so4,12 → so3,5 ⊕ so1,7 → so3,1 ⊕ su2 ⊕ su2 ⊕ so1,7 → so3,1 ⊕ su2 ⊕ su2 ⊕ su4 ⊕ so1,1
248 = 120 ⊕ 128 = (28, 1) ⊕ (1, 28) ⊕ (8v, 8v) ⊕ (8s
, 8c) ⊕ (8c, 8s) (35)
= (3, 1, 1, 1, 1) ⊕ (1, 3, 1, 1, 1) ⊕ (1, 1, 3, 1, 1) ⊕ (1, 1, 1, 3, 1)
⊕(2, 2, 2, 2, 1) ⊕ (1, 1, 1, 1, 28) ⊕ (2, 2, 1, 1, 8v) ⊕ (1, 1, 2, 2, 8v)
⊕(2, 1, 2, 1, 8c) ⊕ (1, 2, 1, 2, 8c) ⊕ (2, 1, 1, 2, 8s) ⊕ (1, 2, 2, 1, 8s)
= (3, 1, 1, 1, 1)0 ⊕ (1, 3, 1, 1, 1)0 ⊕ (1, 1, 3, 1, 1)0 ⊕ (1, 1, 1, 3, 1)0
⊕(2, 2, 2, 2, 1)0 ⊕ (1, 1, 1, 1, 15)0 ⊕ (1, 1, 1, 1, 1)0 ⊕ (1, 1, 1, 1, 6)2
⊕(1, 1, 1, 1, 6)−2 ⊕ (2, 2, 1, 1, 6)0 ⊕ (2, 2, 1, 1, 1)2 ⊕ (2, 2, 1, 1, 1)−2
⊕(1, 1, 2, 2, 6)0 ⊕ (1, 1, 2, 2, 1)2 ⊕ (1, 1, 2, 2, 1)−2
⊕(2, 1, 2, 1, 4)1 ⊕ (2, 1, 2, 1, 4)−1 ⊕ (1, 2, 1, 2, 4)1 ⊕ (1, 2, 1, 2, 4)−1
⊕(2, 1, 1, 2, 4)1 ⊕ (2, 1, 1, 2, 4)−1 ⊕ (1, 2, 2, 1, 4)1 ⊕ (1, 2, 2, 1, 4)−1.
As shown above, this route avoids so10, which is known to give proton decay. It turns
out that the mirror fermions have weight +1 this time. While further work is needed
to systematically determine if this path avoids proton decay, this approach presents a
candidate, although there are nontrivial alternatives with su5 [13,14], as well.
3.3. From e8(−24)
to SU(5) GUT with Spacetime: A Threefold Way
Next, we demonstrate that there are three different ways to symmetry break e8(−24)
and obtain su5 GUT with spacetime. The most straightforward one breaks from so10 since
Section 3.1 found so10 inside e8(−24)
. Since e8(−24) has su2,7 as a maximal and non-symmetric
subalgebra [164], su5 with spacetime can be recovered, as su2,2 ∼ so4,2, by breaking su2,7
to su2,2 ⊕ su5. The su7 allows for the cohomology description of the fermions [96,184].
Additionally, su2,3 ⊕ su5 is also a subalgebra of e8(−24)
[164]. This provides at least three
distinct ways to break from e8(−24)
to su5 ⊕ so4,2,
% 1 : so4,12 → so10 ⊕ su2,2 &
e8(−24) → 2 : su5 ⊕ su2,3 → su5 ⊕ so4,2 ⊕ u1
& 3 : su2,7 %
(36)
Breaking from e8(−24)
through so10 and to su5 gives
1 : e8(−24) → so4,12 → so10 ⊕ so4,2 → su5 ⊕ so4,2 ⊕ u1, (37)
248 = 120 ⊕ 128 = (45, 1) ⊕ (1, 15) ⊕ (10, 6) ⊕ (16, 4) ⊕ (16, 4)
= (24, 1)0 ⊕ (1, 1)0 ⊕ (10, 1)4 ⊕ (10, 1)−4 ⊕ (1, 15)0 ⊕ (5, 6)2 ⊕ (5, 6)−2
⊕(10, 4)−1 ⊕ (5, 4)3 ⊕ (1, 4)−5 ⊕ (10, 4)1 ⊕ (5, 4)−3 ⊕ (1, 4)5.
As shown in Equation (3), (10, 4)−1 of su5 ⊕ so4,2 contains left-handed quarks, anti-up
quarks, and the positron, while (5, 4)3 contains left-handed anti-down quarks and leptons
(of a single generation with their mirror fermions). As mentioned above, once su2,2 ∼ so4,2
is obtained, this may be used as the isometry of AdS5 and broken to dS4 or simply broken
to so3,1 ⊕ so1,1.
Particles 2023, 6 159
Let us start and consider four different paths from su5 ⊕ su3,2,
2 : e8(−24) →



(su5 ⊕ su3,2)
I → su5 ⊕ su2,2 ⊕ u1 →



su5 ⊕ so3,1,a ⊕ u1 ⊕ so1,1,
su5 ⊕ so3,1,b ⊕ u1 ⊕ so1,1,
(su5 ⊕ su3,2)
I I → su5 ⊕ su2,2 ⊕ u1 →



su5 ⊕ so3,1,a ⊕ u1 ⊕ so1,1,
su5 ⊕ so3,1,b ⊕ u1 ⊕ so1,1,
(38)
where
I :

e8(−24) → su5 ⊕ su3,2,
248 = (24, 1) + (1, 24) + (10, 5) +

10, 5

+

5, 10
+

5, 10
,
(39)
I I :

e8(−24) → su5 ⊕ su3,2,
248 = (24, 1) + (1, 24) +

10, 5

+

10, 5

+ (5, 10) +

5, 10
.
(40)
It is evident that (39) and (40) are related by an exchange su5 ↔ su3,2. In C, the two
a4 ∼ su5 in e8 are not equivalent, thus their embedding in e8 is not symmetric under
the exchange of them (the two conjugacy classes of subalgebras are related by internal
automorphisms of e8(−24)
, corresponding to conjugation of modules within the second
summand in a4 ⊕ a4 ⊂ e8).
Moreover, there are also two conjugacy classes of so3,1 ⊕ R ⊂ su2,2, related by the
conjugation (flip) of the weights of so1,1:
a :



su2,2 → so3,1 ⊕ so1,1,
4 = (2, 1)1 ⊕ (1, 2)−1
,
4 = (2, 1)−1 ⊕ (1, 2)1
,
6 = (2, 2)0 ⊕ (1, 1)2 ⊕ (1, 1)−2
,
(41)
b :



su2,2 → so3,1 ⊕ so1,1,
4 = (2, 1)−1 ⊕ (1, 2)1
,
4 = (2, 1)1 ⊕ (1, 2)−1
,
6 = (2, 2)0 ⊕ (1, 1)2 ⊕ (1, 1)−2
.
(42)
The two a1 inside su4 are not equivalent if one considers the charge with respect to T1; thus,
the embedding of a1 + a1 + T1 into a3 is not symmetric under the exchange of the two a1’s.
Note that the exchange a ↔ b is equivalent to flipping the weight associated with so1,1.
The branching of the 248 of e8(−24) goes as follows,
2.I.a : 248 = (24, 1) ⊕ (1, 24) ⊕ (10, 5) ⊕

10, 5

⊕

5, 10
⊕

5, 10
= (24, 1)0 ⊕ (1, 15)0 ⊕

1, 4

5 ⊕ (1, 4)−5 ⊕ (1, 1)0
⊕(10, 4)−1 ⊕ (10, 1)4 ⊕

10, 4

1 ⊕

10, 1

−4
⊕(5, 6)2 ⊕

5, 4

−3 ⊕

5, 6

−2 ⊕

5, 4

3
= (24, 1, 1)0,0 ⊕ (1, 3, 1)0,0 ⊕ (1, 1, 3)0,0 ⊕ (1, 2, 2)0,2 ⊕ (1, 2, 2)0,−2
⊕(1, 1, 1)0,0 ⊕ (1, 2, 1)5,−1 ⊕ (1, 1, 2)5,1 ⊕ (1, 2, 1)−5,1 ⊕ (1, 1, 2)−5,−1
⊕(1, 1, 1)0,0 ⊕ (10, 2, 1)−1,1 ⊕ (10, 1, 2)−1,−1 ⊕ (10, 1, 1)4,0
⊕

10, 2, 1

1,−1 ⊕

10, 1, 2

1,1 ⊕

10, 1, 1

−4,0
⊕(5, 2, 2)2,0 ⊕ (5, 1, 1)2,2 ⊕ (5, 1, 1)2,−2 ⊕ (5, 2, 1)−3,−1 ⊕ (5, 1, 2)−3,1
⊕

5, 2, 2

−2,0 ⊕

5, 1, 1

−2,2 ⊕

5, 1, 1

−2,−2 ⊕

5, 2, 1

3,1 ⊕

5, 1, 2

3,−1
. (43)
Particles 2023, 6 160
2.I I.a : 248 = (24, 1) ⊕ (1, 24) ⊕ (5, 10) ⊕

5, 10
⊕

10, 5

⊕

10, 5

= (24, 1)0 ⊕ (1, 15)0 ⊕

1, 4

5 ⊕ (1, 4)−5 ⊕ (1, 1)0
⊕

10, 4

1 ⊕ (10, 1)−4 ⊕

10, 4

−1 ⊕

10, 1

4
⊕(5, 6)−2 ⊕ (5, 4)3 ⊕

5, 6

2 ⊕

5, 4

−3
= (24, 1, 1)0,0 ⊕ (1, 3, 1)0,0 ⊕ (1, 1, 3)0,0 ⊕ (1, 2, 2)0,2 ⊕ (1, 2, 2)0,−2
⊕(1, 1, 1)0,0 ⊕ (1, 2, 1)5,−1 ⊕ (1, 1, 2)5,1 ⊕ (1, 2, 1)−5,1 ⊕ (1, 1, 2)−5,−1
⊕(1, 1, 1)0,0 ⊕ (10, 2, 1)1,−1 ⊕ (10, 1, 2)1,1 ⊕ (10, 1, 1)−4,0
⊕

10, 2, 1

−1,1 ⊕

10, 1, 2

−1,−1 ⊕

10, 1, 1

4,0
⊕

5, 2, 2

2,0 ⊕

5, 1, 1

2,2 ⊕

5, 1, 1

2,−2 ⊕

5, 2, 1

−3,−1 ⊕

5, 1, 2

−3,1
⊕(5, 2, 2)−2,0 ⊕ (5, 1, 1)−2,2 ⊕ (5, 1, 1)−2,−2 ⊕ (5, 2, 1)3,1 ⊕ (5, 1, 2)3,−1
. (44)
The same calculations were also worked out for 2.I.b and 2.I I.b, which found the same
results above except with opposite weights. Thus, it holds that
1 = 2.I = 2.I I|
5↔5,10↔10, (45)
where the subscript 5 ↔ 5, 10 ↔ 10 refers to the representations of su5.
Next, we consider su7,2,
3 : e8(−24) → su7,2 → su5 ⊕ su2,2 ⊕ u1 →



su5 ⊕ so3,1,a ⊕ u1 ⊕ so1,1;
su5 ⊕ so3,1,b ⊕ u1 ⊕ so1,1,
(46)
where, as above, there are two non-equivalent embeddings of so3,1 ⊕ so1,1 into su2,2 (cf. (41)
and (42)). The branching of the 248 of e8(−24) goes as follows,
3.a : 248 = 80 ⊕ 84 ⊕ 84
= (24, 1)0 ⊕ (1, 1)0 ⊕

5, 4

9 ⊕

5, 4

−9 ⊕ (1, 15)0
⊕(5, 6)−6 ⊕ (10, 4)3 ⊕

10, 1

12 ⊕

1, 4

−15
⊕

5, 6

6 ⊕

10, 4

−3 ⊕ (10, 1)−12 ⊕ (1, 4)15
= (24, 1, 1)0,0 ⊕ (1, 3, 1)0,0 ⊕ (1, 1, 3)0,0 ⊕ (1, 2, 2)0,2 ⊕ (1, 2, 2)0,−2
⊕(1, 1, 1)0,0 ⊕ (1, 2, 1)15,1 ⊕ (1, 1, 2)15,−1 ⊕ (1, 2, 1)−15,−1 ⊕ (1, 1, 2)−15,1
⊕(1, 1, 1)0,0 ⊕

10, 2, 1

−3,−1 ⊕

10, 1, 2

−3,1 ⊕

10, 1, 1

12,0
⊕(10, 2, 1)3,1 ⊕ (10, 1, 2)3,−1 ⊕ (10, 1, 1)−12,0
⊕

5, 2, 2

6,0 ⊕

5, 1, 1

6,2 ⊕

5, 1, 1

6,−2 ⊕

5, 2, 1

−9,1 ⊕

5, 1, 2

−9,−1
⊕(5, 2, 2)−6,0 ⊕ (5, 1, 1)−6,2 ⊕ (5, 1, 1)−6,−2 ⊕ (5, 2, 1)9,−1 ⊕ (5, 1, 2)9,1. (47)
Particles 2023, 6 161
3.b : 248 = 80 ⊕ 84 ⊕ 84
= (24, 1)0 ⊕ (1, 1)0 ⊕

5, 4

9 ⊕

5, 4

−9 ⊕ (1, 15)0
⊕(5, 6)−6 ⊕ (10, 4)3 ⊕

10, 1

12 ⊕

1, 4

−15
⊕

5, 6

6 ⊕

10, 4

−3 ⊕ (10, 1)−12 ⊕ (1, 4)15
= (24, 1, 1)0,0 ⊕ (1, 3, 1)0,0 ⊕ (1, 1, 3)0,0 ⊕ (1, 2, 2)0,2 ⊕ (1, 2, 2)0,−2
⊕(1, 1, 1)0,0 ⊕ (1, 2, 1)15,−1 ⊕ (1, 1, 2)15,1 ⊕ (1, 2, 1)−15,1 ⊕ (1, 1, 2)−15,−1
⊕(1, 1, 1)0,0 ⊕ (10, 2, 1)3,−1 ⊕ (10, 1, 2)3,1 ⊕ (10, 1, 1)−12,0
⊕

10, 2, 1

−3,1 ⊕

10, 1, 2

−3,−1 ⊕

10, 1, 1

12,0
⊕

5, 2, 2

6,0 ⊕

5, 1, 1

6,2 ⊕

5, 1, 1

6,−2 ⊕

5, 2, 1

−9,−1 ⊕

5, 1, 2

−9,1
⊕(5, 2, 2)−6,0 ⊕ (5, 1, 1)−6,2 ⊕ (5, 1, 1)−6,−2 ⊕ (5, 2, 1)9,1 ⊕ (5, 1, 2)9,−1
. (48)
Thus, it holds
3.a|Qu1→Qu1
/3 = 2.I.b|
5↔5,10↔10 = 2.I I.b, (49)
3.b|Qu1→Qu1
/3 = 2.I.a|
5↔5,10↔10 = 2.I I.a, (50)
where “Qu1 → Qu1
/3” denotes a rescaling of the charge of u1 by a factor 1/3.
To recap: As shown above, so10 ⊕ so2,4, su2,7, and su5 ⊕ su2,3 all can lead to the same
su5 ⊕ so4,2 ⊕ u1, which can further be broken to su5 ⊕ so3,1 ⊕ u1 ⊕ so1,1. Up to a rescaling
of the u1 charges, all of the representations from these three paths coincide with the
same result.
4. High Energy Theories from Four Timelike Dimensions
Given the reluctance to study additional timelike dimensions, there may be additional
reluctance to pursue twelve timelike dimensions, as we have considered in Section 3.3.
Therefore, in this section, we will consider the maximal subalgebra so12,4 of e8(−24)
to have
its 16-dimensional vector representation 16 with signature (s, t) = (12, 4). In particular, we
explore two possibilities to work with e8(−24)
four times. First, in Section 4.1, we attempt to
connect to graviweak unification with so3,1 spacetime, which demonstrates some internal
consistency but most likely violates the Coleman–Mandula theorem since we work with a
real form of e8. Secondly, in Section 4.2 we explore so2,2 spacetime, which can be utilized as
global isometry for AdS3 and have no issues with the Coleman–Mandula theorem. We will
primarily focus on so10 and Pati–Salam GUTs in this section, as this allows for the easiest
comparison with so3,3 ⊕ so9,1.
4.1. An Attempt for SO(3, 1)
When working with so12,4, it is tempting to isolate so3,1 for spacetime. This, however,
leaves behind so9,3, which does not allow for so10 or Pati–Salam GUTs. While it could be
conceivable that so10 could overlap with so3,1 maximally by so3 or so2, this would appear
to violate the Coleman–Mandula theorem, as this implies that the spacetime and internal
symmetries would not be a direct product. However, studying gravity as a gauge theory
has allowed for clever ways to get around the Coleman–Mandula theorem [82,180,185–188].
While it is impossible to break so12,4 to so10 ⊕ so3,1 with so10 as spatial dimensions, we
compare two paths of symmetry breaking that go through so2,4 ⊕ so10 and so3,3 ⊕ so9,1 and
look to see if there is at least self-consistency with respect to the chirality of the so10 spinors.
Since graviweak unification works with complex so3,1 [82], it is clear that we cannot recover
the full graviweak unification with a real form of e8. However, we can take two different
paths of symmetry breaking and show how so3,1 spacetime and su2,L ⊕ su2,R of Pati–Salam
may overlap.
Particles 2023, 6 162
A double gauge theory that acts on spinors from the left and right to allow for gravity
on one side and the electroweak symmetry on the other can be used in a Clifford/geometric
algebra formalism [185,187,188]
ψ → ψ
0 = LψU, L = e
1
2
B
, U = e
iσzχ
, (51)
where L generates Lorentz transformations in terms of a bivector generator B, σz is an SU(2)
Pauli matrix of weak isospace, and χ is a U(1) hypercharge gauge parameter such that
A
µ0 = A
µ − ∂
µχ. This notion of two gauge theories acting from different sides bypasses the
assumptions of Coleman–Mandula [187]. While it is unclear if the two paths of symmetry
breaking below are related precisely to graviweak unification or the Clifford/geometric
algebra approaches, it is plausible that something similar allows for the Coleman–Mandula
theorem to not be violated.
The two paths explored are
e8(−24)
↓
so12,4
. &
so2,4 ⊕ so10 so3,3 ⊕ so9,1
↓ ↓
so2,4 ⊕ so6 ⊕ su2;L ⊕ su2;R so3,3 ⊕ so8 ⊕ so1,1;c
↓ ↓
so2,4 ⊕ so6 ⊕ su2;L ⊕ u1;R so3,3 ⊕ so6 ⊕ so1,1;c ⊕ so2,0;c
↓ ↓
so2,4 ⊕ so6 ⊕ u1;L ⊕ u1;R so1,3 ⊕ so6 ⊕ so1,1;c ⊕ so2,0;c ⊕ so2,0;s
↓
so1,3 ⊕ so6 ⊕ so1,1;c
0 ⊕ u1;L ⊕ u1;R
(52)
To clarify, we break su2;L ⊕ su2;R to u1;L ⊕ u1;R to compare with so2,0;c ⊕ so2,0;s
, where the
subscripts c and s refer to charge space and spacetime. We also establish that so1,1;c = so1,1;c
0 ,
which allows for the bottom of the left chain above to be related to the bottom of the right
chain above.
Starting with the left chain in Equation (52) and omitting, here and below, intermediate
breakings for brevity,
Particles 2023, 6 163
e8(−24) → so12,4 → so2,4 ⊕ so10 → so2,4 ⊕ su4 ⊕ su2;L ⊕ su2;R
→ so2,4 ⊕ su4 ⊕ su2;L ⊕ u1;R → so2,4 ⊕ su4 ⊕ u1;L ⊕ u1;R
→ so1,3 ⊕ su4 ⊕ so1,1;c
0 ⊕ u1;L ⊕ u1;R, (53)
248 = 120 ⊕ 128 = (15, 1) ⊕ (1, 45) ⊕ (6, 10) ⊕ (4, 16) ⊕ (4, 16)
= (15, 1, 1, 1) ⊕ (1, 15, 1, 1) ⊕ (1, 1, 3, 1) ⊕ (1, 1, 1, 3) ⊕ (6, 6, 1, 1) ⊕ (6, 1, 2, 2)
⊕(1, 6, 2, 2) ⊕ (4, 4, 2, 1)
L ⊕ (4, 4, 1, 2)
L ⊕ (4, 4, 2, 1)
R ⊕ (4, 4, 1, 2)
R
= (3, 1, 1)0,0,0 ⊕ (1, 3, 1)0,0,0 ⊕ (1, 1, 1)0,0,0 ⊕ (2, 2, 1)2,0,0 ⊕ (2, 2, 1)−2,0,0
⊕(1, 1, 15)0,0,0 ⊕ (1, 1, 1)0,0,0 ⊕ (1, 1, 1)0,2,0 ⊕ (1, 1, 1)0,−2,0
⊕(1, 1, 1)0,0,0 ⊕ (1, 1, 1)0,0,2 ⊕ (1, 1, 1)0,0,−2 ⊕ (1, 1, 6)0,1,1
⊕(1, 1, 6)0,−1,1 ⊕ (1, 1, 6)0,1,−1 ⊕ (1, 1, 6)0,−1,−1 ⊕ (2, 2, 6)0,0,0
⊕(1, 1, 6)2,0,0 ⊕ (1, 1, 6)−2,0,0 ⊕ (2, 2, 1)0,1,1 ⊕ (1, 1, 1)2,1,1
⊕(1, 1, 1)−2,1,1 ⊕ (2, 2, 1)0,−1,1 ⊕ (1, 1, 1)2,−1,1 ⊕ (1, 1, 1)−2,−1,1
⊕(2, 2, 1)0,1,−1 ⊕ (1, 1, 1)2,1,−1 ⊕ (1, 1, 1)−2,1,−1
⊕(2, 2, 1)0,−1,−1 ⊕ (1, 1, 1)2,−1,−1 ⊕ (1, 1, 1)−2,−1,−1 ⊕ (2, 1, 4)
L
1,1,0
⊕(1, 2, 4)
LM
−1,1,0 ⊕ (2, 1, 4)
L
1,−1,0 ⊕ (1, 2, 4)
LM
−1,−1,0 ⊕ (2, 1, 4)
L
1,0,1
⊕(1, 2, 4)
LM
−1,0,1 ⊕ (2, 1, 4)
L
1,0,−1 ⊕ (1, 2, 4)
LM
−1,0,−1
⊕(1, 2, 4)
R
1,1,0 ⊕ (2, 1, 4)
RM
−1,1,0 ⊕ (1, 2, 4)
R
1,−1,0 ⊕ (2, 1, 4)
RM
−1,−1,0
⊕(1, 2, 4)
R
1,0,1 ⊕ (2, 1, 4)
RM
−1,0,1 ⊕ (1, 2, 4)
R
1,0,−1 ⊕ (2, 1, 4)
RM
−1,0,−1
,
where the superscripts L, L, R, and R denote ψL, ψL
, ψR
, and ψR of Pati–Salam, respectively,
and M corresponds to mirror fermions.
Next, we focus on the right chain in Equation (52),
e8(−24) → so12,4 → so3,3 ⊕ so9,1 → so3,3 ⊕ so8 ⊕ so1,1;c → so3,3 ⊕ so6 ⊕ so1,1;c ⊕ so2,0;c
→ so1,3 ⊕ so6 ⊕ so1,1;c ⊕ so2,0;c ⊕ so2,0;s
, (54)
248 = 120 ⊕ 128 = (15, 1) ⊕ (1, 45) ⊕ (6, 10) ⊕ (4, 16) ⊕ (4
0
, 160
)
= (3, 1, 1)0,0,0 ⊕ (1, 3, 1)0,0,0 ⊕ (1, 1, 1)0,0,0
⊕(2, 2, 1)0,0,2 ⊕ (2, 2, 1)0,0,−2 ⊕ (1, 1, 15)0,0,0 ⊕ (1, 1, 1)0,0,0
⊕(1, 1, 6)0,2,0 ⊕ (1, 1, 6)0,−2,0 ⊕ (1, 1, 1)0,0,0 ⊕ (1, 1, 6)2,0,0
⊕(1, 1, 1)2,2,0 ⊕ (1, 1, 1)2,−2,0 ⊕ (1, 1, 6)−2,0,0 ⊕ (1, 1, 1)−2,2,0
⊕(1, 1, 1)−2,−2,0 ⊕ (2, 2, 6)0,0,0 ⊕ (1, 1, 6)0,0,2 ⊕ (1, 1, 6)0,0,−2
⊕(2, 2, 1)0,2,0 ⊕ (1, 1, 1)0,2,2 ⊕ (1, 1, 1)0,2,−2 ⊕ (2, 2, 1)0,−2,0
⊕(1, 1, 1)0,−2,2 ⊕ (1, 1, 1)0,−2,−2 ⊕ (2, 2, 1)2,0,0 ⊕ (1, 1, 1)2,0,2
⊕(1, 1, 1)2,0,−2 ⊕ (2, 2, 1)−2,0,0 ⊕ (1, 1, 1)−2,0,2 ⊕ (1, 1, 1)−2,0,−2
⊕(2, 1, 4)1,1,1 ⊕ (1, 2, 4)1,1,−1 ⊕ (2, 1, 4)1,−1,1 ⊕ (1, 2, 4)1,−1,−1
⊕(2, 1, 4)−1,1,1 ⊕ (1, 2, 4)−1,1,−1 ⊕ (2, 1, 4)−1,−1,1 ⊕ (1, 2, 4)−1,−1,−1
⊕(1, 2, 4)1,1,1 ⊕ (2, 1, 4)1,1,−1 ⊕ (1, 2, 4)1,−1,1 ⊕ (2, 1, 4)1,−1,−1
⊕(1, 2, 4)−1,1,1 ⊕ (2, 1, 4)−1,1,−1 ⊕ (1, 2, 4)−1,−1,1 ⊕ (2, 1, 4)−1,−1,−1
Comparing Equations (53) and (54), the representations are identical, except for the
charges. However, they can be related to each other by
QL =
1
2
(Qc − Qs), QR =
1
2
(Qc + Qs), (55)
Particles 2023, 6 164
where QL and QR are the charges from Equation (53), while Qc and Qs are the charges from
Equation (54). Furthermore, the weights associated with so1,1;c and so1,1;c
0 are identical.
This demonstrates that the two paths from Equation (52) are identical up to the rescaling of
the charges shown above.
Next, we would like to ensure that the fermionic spinors have a self-consistent chirality
with respect to so10 and so3,1. Since it was impossible to isolate so10 ⊕ so3,1, the right path
in Equation (54) broke so3,3 spacetime to so1,3 ⊕ so2,0;s
, which allowed for us to ensure that
the representations matched with those found in Equation (53). This so1,3 has one spacelike
and three timelike dimensions, and so it is not spacetime; however, we look to break so3,3
in two paths to understand the appropriate chiralities with respect to so3,1,
(A) : so3,1 ⊕ so1,1;c ⊕ so0,2
so3,3 ⊕ so1,1;c
%
&
&
% so1,1;c ⊕ so2,0;s ⊕ so0,2 ⊕ so1,1;s
(B) : so1,3 ⊕ so1,1;c ⊕ so2,0;s
(56)
The so1,1;c
factor is included to help keep track of mirror fermions. Disregarding so8 and its
associated reps, we focus on a subclass of fermions that corresponds to the ones studied in
Section 2, giving
32 = 150 ⊕ 10 ⊕ 41 ⊕ 4
M
−1 ⊕ 4
0
1 ⊕ 4
0M
−1
(57)
where these representations are for so3,3 ⊕ so1,1;c
. Note that 32 is not a formal representation
for any algebra, but we use it as a compact way to refer to these 32 dofs.
Focusing on the top path (A),
(A) : so3,1 ⊕ so1,1;c ⊕ so0,2 → so1,1;c ⊕ so2,0;s ⊕ so0,2 ⊕ so1,1;s
, (58)
32 = (3, 1)0,0 ⊕ (1, 3)0,0 ⊕ (1, 1)0,0 ⊕ (2, 2)0,2 ⊕ (2, 2)0,−2 ⊕ (1, 1)0,0
⊕(2, 1)
L
1,1 ⊕ (1, 2)
R
1,−1 ⊕ (2, 1)
LM
−1,1 ⊕ (1, 2)
RM
−1,−1
⊕(1, 2)
R
1,1 ⊕ (2, 1)
L
1,−1 ⊕ (1, 2)
RM
−1,1 ⊕ (2, 1)
LM
−1,−1
= 10,0,0,0 ⊕ 10,2,0,0 ⊕ 10,−2,0,0 ⊕ 10,0,0,0 ⊕ 10,0,0,2 ⊕ 10,0,0,−2
⊕10,0,0,0 ⊕ 10,0,0,0 ⊕ 10,2,1,1 ⊕ 10,2,1,−1 ⊕ 10,−2,1,1 ⊕ 10,−2,1,−1 ⊕ 10,2,−1,1
⊕10,2,−1,−1 ⊕ 10,−2,−1,1 ⊕ 10,−2,−1,−1 ⊕ 1
L
1,1,1,0 ⊕ 1
L
1,−1,1,0 ⊕ 1
R
1,0,−1,1
⊕1
R
1,0,−1,−1 ⊕ 1
LM
−1,1,1,0 ⊕ 1
LM
−1,−1,1,0 ⊕ 1
RM
−1,0,−1,1 ⊕ 1
RM
−1,0,−1,−1 ⊕ 1
R
1,0,1,1
⊕1
R
1,0,1,−1 ⊕ 1
L
1,1,−1,0 ⊕ 1
L
1,−1,−1,0 ⊕ 1
RM
−1,0,1,1 ⊕ 1
RM
−1,0,1,−1 ⊕ 1
LM
−1,1,−1,0 ⊕ 1
LM
−1,−1,−1,0.
This allows us to ensure which fermionic dofs are associated with left and right chiralities,
which are labeled by the superscripts L and R.
Focusing on the bottom path (B),
(B) : so1,3 ⊕ so1,1;c ⊕ so2,0;s → so1,1;c ⊕ so2,0;s ⊕ so0,2 ⊕ so1,1;s
, (59)
32 = (3, 1)0,0 ⊕ (1, 3)0,0 ⊕ (1, 1)0,0 ⊕ (2, 2)0,2 ⊕ (2, 2)0,−2 ⊕ (1, 1)0,0
⊕(2, 1)
L
1,1 ⊕ (1, 2)
R
1,−1 ⊕ (2, 1)
LM
−1,1 ⊕ (1, 2)
RM
−1,−1
⊕(1, 2)
R
1,1 ⊕ (2, 1)
L
1,−1 ⊕ (1, 2)
RM
−1,1 ⊕ (2, 1)
LM
−1,−1
= 10,0,0,0 ⊕ 10,0,2,0 ⊕ 10,0,−2,0 ⊕ 10,0,0,0 ⊕ 10,0,0,2 ⊕ 10,0,0,−2
⊕10,0,0,0 ⊕ 10,0,0,0 ⊕ 10,2,1,1 ⊕ 10,2,1,−1 ⊕ 10,2,−1,1 ⊕ 10,2,−1,−1 ⊕ 10,−2,1,1
⊕10,−2,1,−1 ⊕ 10,−2,−1,1 ⊕ 10,−2,−1,−1 ⊕ 1
L
1,1,1,0 ⊕ 1
L
1,1,−1,0 ⊕ 1
R
1,−1,0,1
⊕1
R
1,−1,0,−1 ⊕ 1
LM
−1,1,1,0 ⊕ 1
LM
−1,1,−1,0 ⊕ 1
RM
−1,−1,0,1 ⊕ 1
RM
−1,−1,0,−1 ⊕ 1
R
1,1,0,1
⊕1
R
1,1,0,−1 ⊕ 1
L
1,−1,1,0 ⊕ 1
L
1,−1,−1,0 ⊕ 1
RM
−1,1,0,1 ⊕ 1
RM
−1,1,0,−1 ⊕ 1
LM
−1,−1,1,0 ⊕ 1
LM
−1,−1,−1,0.
Since the two paths (A) and (B) lead to the same representations (so long as the two u1
charges are swapped), we can understand how to label the fermionic roots with L and R
Particles 2023, 6 165
superscripts for chirality of so3,1, even though representations of so1,3 are found. As it turns
out, (2, 1) of so1,3 corresponds to a left-handed chirality.
Now, we look back at Equation (53) and remember that the 16’s of so10 with positive
so1,1;c
0 weight are left-handed, while the negative weight gives mirrors that would be
right-handed. Furthermore, we look at Equation (54) and see that representations of so1,3
allow for us to identify chiralities of the fermions. Comparing the representations from
both paths allows us to determine that the chiralities of the fermions are self-consistent in
the sense that the fermionic representations of so10 have the desired chiralities as would be
found with so3,1.
In closing off this subsection, we do not make any claims whether e8(−24)
can be
utilized in this way to give a realistic model that bypasses the Coleman–Mandula theorem
but figured it was worthwhile to at least demonstrate similarities with graviweak unification [82–91]. Graviweak unification does allow for a nontrivial way to have the weak
force overlapping with spacetime without violating the Coleman–Mandula theorem, so
perhaps this work will be inspirational for future work to address if e8(−24)
can be used in
this manner.
4.2. Spacetime from AdS3
In order to refer to the gauge symmetry via Pati–Salam or so10 GUT, so12,4 must
be broken to so2,4, which can be regarded as the global isometry of a timelike AdS5 for
three generations, or to so2,2 spacetime for a single generation with so10,2 charge algebra
internally, which can give an AdS3 × AdS11 dual symmetry. Alternatively, SO(10, 2) can be
thought of as the conformal symmetry of SO(9, 1).
Breaking from e8(−24)
to so2,2 ⊕ so10 ⊕ u1 gives
e8(−24) → so12,4 → so2,2 ⊕ so10,2 → so2,2 ⊕ so10 ⊕ u1
248 = 120 ⊕ 128
= (3, 1, 1) ⊕ (1, 3, 1) ⊕ (1, 1, 66) ⊕ (2, 2, 12) ⊕ (2, 1, 32) ⊕ (1, 2, 320
) (60)
= (3, 1, 1)0 ⊕ (1, 3, 1)0 ⊕ (1, 1, 45)0 ⊕ (1, 1, 1)0
⊕(1, 1, 10)2 ⊕ (1, 1, 10)−2 ⊕ (2, 2, 10)0 ⊕ (2, 2, 1)2 ⊕ (2, 2, 1)−2
⊕(2, 1, 16)1 ⊕ (2, 1, 16)−1 ⊕ (1, 2, 16)1 ⊕ (1, 2, 16)−1.
From here, breaking to SU(5) or Pati–Salam GUTs can be pursued to lead to the SM. While
AdS5 seems bizarre in this case, AdS3 is a possibility, given its relation to D = 3 gravity
with a CFT boundary theory. (Note that 4D gravity can be generated from 3D gravity at
high energies [189]. Since so10 is a high energy GUT, considering this in 3D spacetime may
allow for low-energy physics in 4D).
4.3. Branes and GUT Symmetry Breaking: A Glance to the Geometric Perspective
Within this framework, Pati–Salam GUT and the resulting SM emerging from SO(10)
are placed in a modern string perspective. The D3-brane in D = 9 + 1 type IIB supergravity,
which comes from F-theory, has a near-horizon geometry of AdS5 × S
5
[178]. It was shown
by Sezgin, Rudychev, and Sundell that the D = 11 + 3, (1, 0) superalgebra can reduce to the
D = 9 + 1 type IIA, IIB and heterotic superalgebras, as well as to the N = 1 superalgebras
for D = 11 + 1 and 10 + 1 [108,109]. The D = 11 + 3, (1, 0) superalgebra supports a 3-brane
and 7-brane, where the 3-brane can reduce to the 3-brane of F-theory in D = 11 + 1 along
a single time projection. In D = 11 + 1, the 3-brane near horizon geometry is AdS5 × S
7
,
while the 7-brane has AdS9 × S
3 near horizon geometry. We can see these geometries
from breaking SO(12, 4) → SO(4, 2) × SO(8) or breaking SO(12, 4) → SO(8, 2) × SO(4),
respectively. Projecting to a 1-brane slice of the 3-brane, one recovers AdS3 × S
9 near
horizon geometry, which can be recovered from breaking SO(12, 4) → SO(2, 4) × SO(10).
This projection can be achieved in three different ways along each spatial direction of the
3-brane.
Particles 2023, 6 166
If one reduces S
9 of AdS3 × S
9 with respect to S
3 of the 7-brane near horizon geometry,
one has the isometry breaking SO(10) → SO(6) × SO(4), giving the sphere decomposition
S
9 → S
5 × S
3
. From here, projecting S
5 → CP2
induces SO(6) ∼ SU(4) → SU(3) ×
U(1)B−L, while projecting S
3 → CP1
induces SO(4) → SU(2) × U(1). Both of these have
corresponding fibrations
S
5 S
1
−→ CP2
, (61)
S
3 S
1
−→ S
2 ∼ CP1
,
over S
1 fibers, as SU(3) = Isom(CP2
), SU(2) = Isom(CP1
), and U(1) = Isom(S
1
). This
provides a consistent geometric justification for the breaking of so10 GUT symmetry down
to the SM.
5. Summary and Conclusions
5.1. Summary
In summary, we have demonstrated that the most exceptional Lie algebra e8 has
precisely one noncompact real form, namely the quaternionic form e8(−24)
, that allows for
the combination of spacetime Lorentz symmetry with various GUTs. We have explored
both the possible signatures of the so12,4 maximal and symmetric subalgebra of e8(−24)
:
namely, the cases with twelve timelike dimensions in Section 3.3 and the cases with four
timelike dimensions in Section 4. In particular, the so4,2 subalgebra of the maximal and
symmetric subalgebra so12,4 of e8(−24)
could be used as a conformal symmetry or for AdS5
in models with twelve timelike dimensions, while so2,2 can be found as the isometry of
AdS3 in models with four timelike dimensions. Both pictures may allow for a holographic
description, leading to AdS5/CFT4 and AdS3/CFT2 holography, respectively. On the one
hand, the models with twelve timelike dimensions may naturally reduce AdS5 to dS4 and
thus relate to our physical universe. On the other hand, the models with four timelike
dimensions may allow for a computationally tractable way to stitch together 3D gravity
results to obtain 4D physics, as a 4D Riemannian manifold with local affine charts can be
regarded as affine transformations of copies of CP1
; vertex operator algebras may be useful
for stitching together multiple copies of CP1
to obtain 4D gravity from 3D.
We obtained SO(10), SU(5), and Pati–Salam GUTs in both possible signatures of
so12,4 ⊂ e8(−24)
, obtaining a class of generalized graviGUT models [92], which has been
quite recently considered in [60]. Moreover, we have expanded on this by demonstrating
how a Higgs scalar with three generations can be found. In Section 3.2, a new path of
unification that bypasses SO(10) and goes directly to Pati–Salam GUT was proposed, which
may allow for a high energy theory that has no proton decay. In Section 3.3, we also have
proposed two new paths for SU(5) GUT with spacetime, respectively, starting from the
maximal and non-symmetric subalgebras su2,7 and su5 ⊕ su3,2 of e8(−24)
.
While E6 and exceptional Jordan algebras are found in these models, these seem to
differ from various approaches, such as E6 GUT [32,33,141] and recent attempts to connect
J3,O to the SM [138–140,190–192]. Instead, we find the Peirce decomposition to give bosons
and fermions, rather than only fermions (recent work by and private communications
with Dubois-Violette and Todorov [193] suggest that the appropriate utilization of so9 in
Refs. [138–140,190,191] is similar to the so9 inside so9,1 discussed in Equation (52)). This is
intuitive from the perspective of string theory. It still remains an open question if these
classes of e8(−24) models suggest a new e6 GUT, or if the e6 algebra allows for a convenient
packaging of GUTs, similar to e8(−24)
.
In future work, we look to establish a Lagrangian formalism for at least one of these
models. While it may appear that these models contain many additional bosonic dofs
outside the SM and spacetime, this may not be the case. Note that these models account
for all of the off-shell dofs of the fermions, yet the symmetry-breaking analysis of GUTs
merely counts the adjoint dofs, not the bosonic off-shell dofs. It may turn out that e8(−24)
Particles 2023, 6 167
nontrivially accounts for off-shell bosonic degrees of the SM as well, which warrants more
careful study in future work.
Various phenomenological aspects, such as neutrino masses and mass/flavor mixing,
also warrant additional study. Since the mirror electron was identified as borrowing onshell dofs from the muon and tau, it is conceivable that e8(−24) may also allow for mass and
flavor eigenstates.
Additionally, the exploration of charge space and its relevance for the origins of
the double copy [194] and KLT relations [175] is warranted, as a dual Lorentz symmetry [176,177] is found between spacetime and charge space. The notion of so8 triality [195]
and so1,9 charge space is suggestive of a new type of supersymmetry. If these models
do allow for supersymmetry, it is clear that it is a type of charge space supersymmetry,
rather than spacetime supersymmetry. This seems to differ, as additional unphysical superparticles do not need to be introduced. This may suggest a way to break spacetime
supersymmetry while preserving a charge space (i.e., internal) supersymmetry. However, it
still remains unclear if these models actually contain supersymmetry or not, which should
be investigated further.
Finally, the algebras occurring in exceptional periodicity (and stemming from suitable generalizations of the magic star projection) allow for a natural way to generalize
e8(−24)
that is distinct from the infinite-dimensional Kac–Moody algebras [158,196]. Given
their apparent ability to describe a monstrous M-theory that adds fermions to bosonic
M-theory [96], further work is warranted to study BSM physics in relation to brane dynamics similar to those studied in generalizations of M-theory, such as F-theory and
beyond [81,95,109,197–199].
5.2. Conclusions
In conclusion, the Lie algebra e8(−24) has representation theory that has applications for
model building for beyond-the-standard-model physics including gravity. Various subalgebras allow for gauge groups of the most common GUT models, including SU(5), Spin(10),
and SU(4) × SU(2) × SU(2). Lorentz and conformal spacetime symmetries are also found
within E8(−24)
. The 128 Majorana–Weyl spinor representation from E8(−24)/Spin(12, 4)
allows for an efficient way to encode three generations of the standard model fermions.
Author Contributions: Conceptualization, D.C., A.M. and M.R.; methodology, D.C., A.M. and M.R.;
validation, D.C., A.M. and M.R.; formal analysis, D.C., A.M. and M.R.; investigation, D.C., A.M. and
M.R.; writing—original draft preparation, D.C. and A.M.; writing—review and editing, D.C., A.M.
and M.R. All authors have read and agreed to the published version of the manuscript.
Funding: This research received no external funding.
Institutional Review Board Statement: Not applicable.
Informed Consent Statement: Not applicable.
Data Availability Statement: Not applicable.
Acknowledgments: Thanks to Piero Truini for encouraging discussions.
Conflicts of Interest: The authors declare no conflict of interest.
Abbreviations
The following abbreviations are used in this manuscript:
SM standard model
GUT grand unified theory
dofs degrees of freedom
EP exceptional periodicity
Particles 2023, 6 168
References
1. Pati, J.C.; Salam, A. Lepton number as the fourth “color”. Phys. Rev. 1974, 10, 275; Erratum in Phys. Rev. D 1975, 11, 703.
2. Pati, J.C. Probing Grand Unification Through Neutrino Oscillations, Leptogenesis, and Proton Decay. Int. J. Mod. Phys. A 2003,
18, 4135. [CrossRef]
3. Hartmann, F.; Kilian, W.; Schnitter, K. Multiple scales in Pati-Salam unification models. J. High Energy Phys. 2014, 5, 64. [CrossRef]
4. Saad, S. Fermion masses and mixings, Leptogenesis and Baryon number violation in Pati-Salam model. Nucl. Phys. B 2019,
943, 114630. [CrossRef]
5. Molinaro, E.; Sannino, F.; Wang, Z.W. Asymptotically safe Pati-Salam theory. Phys. Rev. D 2018, 98, 115007. [CrossRef]
6. Li, T.; Mansha, A.; Sun, R. Revisiting the supersymmetric Pati–Salam models from intersecting D6-branes. Eur. Phys. J. C 2021,
81, 82. [CrossRef]
7. Georgi, H.; Glashow, S.L. Unity of all elementary-particle forces. Phys. Rev. Lett. 1974, 32, 438 [CrossRef]
8. Dimopoulos, S.; Georgi, H. Softly broken supersymmetry and SU (5). Nucl. Phys. B 1981, 193, 150–162 [CrossRef]
9. Ibáñez, L. Locally supersymmetric SU (5) grand unification. Phys. Lett. B 1982, 118, 73–78 [CrossRef]
10. Buchmüller, W.; Wyler, D. Constraints on SU (5)-type leptoquarks. Phys. Lett. B 1986, 177, 377–382. [CrossRef]
11. Giveon, A.; Hall, L.J.; Sarid, U. SU (5) unification revisited. Phys. Lett. B 1991, 271, 138–144. [CrossRef]
12. Arnowitt, R.; Nath, P. Supersymmetric mass spectrum in SU (5) supergravity grand unification. Phys. Rev. Lett. 1992, 69, 725.
[CrossRef]
13. Nath, P.; Arnowitt, R. Predictions in SU (5) supergravity grand unification with proton stability and relic density constraints.
Phys. Rev. Lett. 1993, 70, 3696. [CrossRef]
14. Altarelli, G.; Feruglio, F. SU (5) grand unification in extra dimensions and proton decay. Phys. Lett. B 2001, 511, 257–264. [CrossRef]
15. Georgi, H. The State of the Art—Gauge Theories. AIP Conf. Proc. 1975, 23, 575.
16. Fritzsch, H.; Minkowski, P. Unified interactions of leptons and hadrons. Ann. Phys. 1975, 93, 193–266. [CrossRef]
17. Del Aguila, F.; Ibanez, L.E. Higgs bosons in SO (10) and partial unification. Nucl. Phys. B 1981, 177, 60–86. [CrossRef]
18. Aulakh, C.S.; Mohapatra, R.N. Implications of supersymmetric SO (10) grand unification. Phys. Rev. D 1983, 28, 217. [CrossRef]
19. Babu, K.S.; Mohapatra, R.N. Predictive neutrino spectrum in minimal SO (10) grand unification. Phys. Rev. Lett. 1993, 70, 2845.
[CrossRef] [PubMed]
20. Chamseddine, A.H.; Fröhlich, J. SO (10) unification in noncommutative geometry. Phys. Rev. D 1994, 50, 2893. [CrossRef]
21. Hall, L.J.; Rattazzi, R.; Sarid, U. Top quark mass in supersymmetric SO (10) unification. Phys. Rev. D 1994, 50, 7048. [CrossRef]
[PubMed]
22. Barr, S.M.; Raby, S. Minimal SO (10) unification. Phys. Rev. Lett. 1997, 79, 4748. [CrossRef]
23. Lykken, J.; Montroy, T.; Willenbrock, S. Group-theoretic evidence for SO (10) grand unification. Phys. Lett. B 1998, 418, 141–144.
[CrossRef]
24. Plümacher, M. Baryon asymmetry, neutrino mixing and supersymmetric SO (10) unification. arXiv 1998, arXiv:hep-ph/9807557.
25. Blažek, T.; Dermíšek, R.; Raby, S. Yukawa unification in SO (10). Phys. Rev. D 2002, 65, 115004. [CrossRef]
26. Özer, A.D. SO(10)-Grand Unification and Fermion Masses. Ph.D. Thesis, LMU München, Munich, Germany, 2005.
27. King, S.F.; Malinský, M. Towards a complete theory of fermion masses and mixings with SO (3) family symmetry and 5D SO (10)
unification. J. High Energy Phys. 2006, 2006, 071. [CrossRef]
28. Bertolini, S.; Di Luzio, L.; Malinský, M. Intermediate mass scales in the nonsupersymmetric SO (10) grand unification: A
reappraisal. Phys. Rev. D 2009, 80, 015013. [CrossRef]
29. Feruglio, F.; Patel, K.M.; Vicino, D. A realistic pattern of fermion masses from a five-dimensional SO (10) model. J. High Energy
Phys. 2015, 2015, 1–30. [CrossRef]
30. Babu, K.S.; Bajc, B.; Saad, S. Yukawa sector of minimal SO (10) unification. J. High Energy Phys. 2017, 2017, 1–25. [CrossRef]
31. de Anda, F.J.; King, S.F.; Perdomo, E. SO (10)× S4 grand unified theory of flavour and leptogenesis. J. High Energy Phys. 2017,
2017, 1–30. [CrossRef]
32. Gürsey, F. First Workshop on Grand Unification: New England Center University of New Hampshire 10–12 April 1980; Birkhäuser:
Boston, MA, USA, 1980; pp. 39–55.
33. Barbieri, R.; Nanopoulos, D.V. An exceptional model for grand unification. Phys. Lett. B 1980, 91, 369–375. [CrossRef]
34. Mohapatra, P.K.; Mohapatra, R.N.; Pal, P.B. Implications of E 6 grand unification. Phys. Rev. D 1986, 33, 2010. [CrossRef]
[PubMed]
35. Hall, L.; Nomura, Y.; Okui, T.; Smith, D. SO (10) unified theories in six dimensions. Phys. Rev. D 2002, 65, 035008. [CrossRef]
36. Ito, M.; Kuwakino, S.; Maekawa, N.; Moriyama, S.; Takahashi, K.; Takei, K.; Teraguchi, S.; Yamashita, T. E 6 grand unified theory
with three generations from heterotic string theory. Phys. Rev. D 2011, 83, 091703. [CrossRef]
37. Chiang, C.-W.; Nomura, T.; Sato, J. Gauge-Higgs Unification Models in Six Dimensions with Extra Space and GUT Gauge
Symmetry. Adv. High Energy Phys. 2012, 2012, 260848. [CrossRef]
38. Benli, S.; Dereli, T. Masses and Mixing of Neutral Leptons in a Grand Unified E6 Model with Intermediate Pati-Salam Symmetry.
Int. J. Theor. Phys. 2018, 57, 2343–2358. [CrossRef]
39. Schwichtenberg, J.; Tremper, P.; Ziegler, R. A grand-unified Nelson–Barr model. Eur. Phys. J. C 2018, 78, 1–11. [CrossRef]
40. Gürsey, F. New Pathways in High-Energy Physics I: Magnetic Charge and Other Fundamental Approaches; Springer: Boston, MA, USA,
1976; pp. 231–248.
Particles 2023, 6 169
41. Lednický, R.; Tzeitlin, V. Neutral currents in the E7 theory. Phys. Lett. B 1979, 88, 302–305. [CrossRef]
42. Kugo, T.; Yanagida, T. Unification of families based on a coset space E7/SU (5)× SU (3)× U (1). Phys. Lett. B 1984, 134, 313–317.
[CrossRef]
43. Bars, I. Group Theoretical Methods in Physics; Springer: Berlin/Heidelberg, Germany, 1980; pp. 560–566.
44. Baaklini, N.S. Supergrand unification in E8. Phys. Lett. B 1980, 91, 376–378. [CrossRef]
45. Konshtein, S.E.; Fradkin, E.S. Asymptotically supersymmetrical model of a single interaction based on E8. Pisma Zh. Eksp. Teor.
Fiz. 1980, 32, 575.
46. Koca, M. On tumbling E8. Phys. Lett. B 1981, 107, 73–76. [CrossRef]
47. Ong, C.L. Supersymmetric models for quarks and leptons with nonlinearly realized E 8 symmetry. Phys. Rev. D 1985, 31, 3271.
[CrossRef]
48. Itoh, K.; Kugo, T.; Kunitomo, H. Supersymmetric Non-Linear Lagrangians of Kählerian Coset Spaces G/H: G= E 6, E 7 and E 8.
Prog. Theor. Phys. 1986, 75, 386–426. [CrossRef]
49. Buchmüller, W.; Napoly, O. Exceptional coset spaces and the spectrum of quarks and leptons. Phys. Lett. B 1985, 163, 161–166.
[CrossRef]
50. Barr, S.M. E 8 family unification, mirror fermions, and new low-energy physics. Phys. Rev. D 1988, 37, 204. [CrossRef]
51. Mahapatra, S.; Deo, B.B. Supergravity-induced E 8 gauge hierarchies. Phys. Rev. D 1988, 38, 3554. [CrossRef] [PubMed]
52. Ellwanger, U. Dynamical electroweak, GUT and family symmetry breaking in an E8 SUSY sigma model. Nucl. Phys. B 1991, 356,
46–68. [CrossRef]
53. Adler, S.L. Should E8 SUSY Yang–Mills be reconsidered as a family unification model? Phys. Lett. B 2002, 533, 121–125. [CrossRef]
54. Adler, S.L. Further thoughts on supersymmetric E8 as a family and grand unification theory. arXiv 2004, arXiv:0401212.
55. Lisi, A.G. An Exceptionally Simple Theory of Everything. arXiv 2007, arXiv:0711.0770.
56. Pavšiˇc, M. A novel view on the physical origin of E8. J. Phys. A Math. Theor. 2008, 41, 332001. [CrossRef]
57. Castro Perelman, C. The Exceptional E8 geometry of clifford (16) superspace and conformal gravity yang–mills grand unification.
Int. J. Geom. Methods Mod. Phys. 2009, 6, 385–417. [CrossRef]
58. Lisi, A.G. An Explicit Embedding of Gravity and the Standard Model in E8. arXiv 2010, arXiv:1006.4908.
59. Castro, C. A Clifford algebra-based grand unification program of gravity and the Standard Model: A review study. Can. J. Phys.
2014, 92, 1501–1527. [CrossRef]
60. Douglas, A.; Repka, J. The GraviGUT algebra is not a subalgebra of E8, but E8 does contain an extended GraviGUT algebra.
SIGMA 2014, 10, 072.
61. Lisi, A.G. Lie Group Cosmology. arXiv 2015, arXiv:1506.08073.
62. Green, M.B.; Schwarz, J.H. Anomaly cancellations in supersymmetric D= 10 gauge theory and superstring theory. Phys. Lett. B
1984, 149, 117–122. [CrossRef]
63. Candelas, P.; Horowitz, G.T.; Strominger, A.; Witten, E. Vacuum configurations for superstrings. Nucl. Phys. B 1985, 258, 46–74.
[CrossRef]
64. Dixon, L.; Harvey, J.A.; Vafa, C.; Witten, E. Strings on orbifolds. Nucl. Phys. B 1985, 261, 678–686. [CrossRef]
65. Dixon, L.; Harvey, J.A.; Vafa, C.; Witten, E. Strings on orbifolds (II). Nucl. Phys. B 1986, 274, 285–314. [CrossRef]
66. Greene, B.R. Superstrings: Topology, Geometry and Phenomenology and Astrophysical Implications of Supersymmetric Models.
Ph.D. Thesis, University of Oxford, Oxford, UK, 1986.
67. Damour, T.; Henneaux, M.; Nicolai, H. E 10 and a small tension expansion of M theory. Phys. Rev. Lett. 2002, 89, 221601. [CrossRef]
68. Kleinschmidt, A.; Nicolai, H.; Palmkvist, J. K (E9) from K (E10). J. High Energy Phys. 2007, 2007, 051. [CrossRef]
69. Kleinschmidt, A.; Nicolai, H. Maximal supergravities and the E10 model. J. Phys. Conf. Ser. 2006, 33, 150. [CrossRef]
70. Houart, L. Kac-Moody algebras in gravity and M-theories. AIP Conf. Proc. 2006, 841, 298.
71. Palmkvis, J. Exceptional Lie algebras and M-theory. arXiv 2009, arXiv:0912.1612.
72. West, P. E11 and M theory. Class. Quantum Gravity 2001, 18, 4443. [CrossRef]
73. de Buyl, S. Kac-Moody Algebras in M-theory. arXiv 2006, arXiv:0608161.
74. Bossard, G.; Kleinschmidt, A.; Sezgin, E. On supersymmetric E11 exceptional field theory. J. High Energy Phys. 2019, 10, 165.
[CrossRef]
75. Cheung, C.; O’Connell, D. Amplitudes and spinor-helicity in six dimensions. J. High Energy Phys. 2009, 2009, 075. [CrossRef]
76. Bern, Z.; Carrasco, J.J.; Dennen, T.; Huang, Y.T.; Ita, H. Generalized unitarity and six-dimensional helicity. Phys. Rev. D 2011,
83, 085022. [CrossRef]
77. Chester, D. Bern-Carrasco-Johansson relations for one-loop QCD integral coefficients. Phys. Rev. D 2016, 93, 065047. [CrossRef]
78. Babu, K.S.; Barr, S.M.; Kyae, B. Family unification in five and six dimensions. Phys. Rev. D 2002, 65, 115008. [CrossRef]
79. Kojima, K.; Takenaga, K.; Yamashita, T. The standard model gauge symmetry from higher-rank unified groups in grand
gauge-Higgs unification models. J. High Energy Phys. 2017, 2017, 1–35. [CrossRef]
80. Sezgin, E. Super Yang-Mills in (11, 3) dimensions. Phys. Lett. B 1997, 403, 265–272. [CrossRef]
81. Bars, I. A case for 14 dimensions. Phys. Lett. B 1997, 403, 257–264. [CrossRef]
82. Nesti, F.; Percacci, R. Gravi-weak unification. J. Phys. A Math. Theor. 2008, 41, 075405. [CrossRef]
83. Alexander, S.H. Isogravity: Toward an electroweak and gravitational unification. arXiv 2007, arXiv:0706.4481.
Particles 2023, 6 170
84. Percacci, R. Mixing internal and spacetime transformations: Some examples and counterexamples. J. Phys. A Math. Theor. 2008,
41, 335403. [CrossRef]
85. Das, C.R.; Laperashvili, L.V.; Tureanu, A. Graviweak unification, invisible universe and dark energy. Int. J. Mod. Phys. A 2013,
28, 1350085. [CrossRef]
86. Froggatt, C.D.; Das, C.R.; Laperashvili, L.V.; Nielsen, H.B.; Tureanu, A. Gravi-weak unification and multiple point principle. arXiv
2013, arXiv:1311.4413.
87. Das, C.R.; Laperashvili, L.V. Graviweak unification in the visible and invisible universe and inflation from the Higgs field false
vacuum. arXiv 2014, arXiv:1409.1115.
88. Laperashvili, L.V.; Nielsen, H.B.; Tureanu, A. Standard model and graviweak unification with (super) renormalizable gravity.
Part I: Visible and invisible sectors of the universe. Int. J. Mod. Phys. A 2015, 30, 1550044. [CrossRef]
89. Laperashvili, L.V.; Nielsen, H.B.; Sidharth, B.G. Planck scale physics, gravi-weak unification and the Higgs inflation. arXiv 2015,
arXiv:1503.03911.
90. Das, C.R.; Laperashvili, L.V. False vacuum Higgs inflation and the graviweak unification. arXiv 2015, arXiv:1506.08366.
91. Sidharth, B.G.; Das, C.R.; Laperashvili, L.V.; Nielsen, H.B. Gravi-weak unification and the black-hole-hedgehog’s solution with
magnetic field contribution. Int. J. Mod. Phys. A 2018, 33, 1850188. [CrossRef]
92. Nesti, F.; Percacci, R. Chirality in unified theories of gravity. Phys. Rev. D 2010, 81, 025010. [CrossRef]
93. Percacci, R. Gravity from a particle physicists’ perspective. arXiv 2009, arXiv:0910.5167.
94. Lisi, A.G.; Smolin, L.; Speziale, S. Unification of gravity, gauge fields and Higgs bosons. J. Phys. A Math. Theor. 2010, 43, 445401.
[CrossRef]
95. Rios, M.; Marrani, A.; Chester, D. Geometry of exceptional super Yang-Mills theories. Phys. Rev. D 2019, 99, 046004. [CrossRef]
96. Rios, M.; Marrani, A.; Chester, D. Exceptional super Yang-Mills in 27+ 3 and worldvolume M-theory. Phys. Lett. B 2020,
808, 135674. [CrossRef]
97. Bern, Z.; Carrasco, J.J.M.; Johansson, H. New relations for gauge-theory amplitudes. Phys. Rev. D 2008, 78, 085011. [CrossRef]
98. Bern, Z.; Dennen, T.; Huang, Y.T.; Kiermaier, M. Gravity as the square of gauge theory. Phys. Rev. D 2010, 82, 065003. [CrossRef]
99. Bern, Z.; Carrasco, J.J.M.; Dixon, L.J.; Johansson, H.; Roiban, R. Simplifying multiloop integrands and ultraviolet divergences of
gauge theory and gravity amplitudes. Phys. Rev. D 2012, 85, 105014. [CrossRef]
100. Bern, Z.; Davies, S.; Dennen, T.; Huang, Y.T.; Nohle, J. Color-kinematics duality for pure Yang-Mills and gravity at one and two
loops. Phys. Rev. D 2015, 92, 045041. [CrossRef]
101. Bern, Z.; Davies, S.; Nohle, J. Double-copy constructions and unitarity cuts. Phys. Rev. D 2016, 93, 105015. [CrossRef]
102. Monteiro, R.; O’Connell, D.; White, C.D. Black holes and the double copy. J. High Energy Phys. 2014, 2014, 1–23. [CrossRef]
103. Ridgway, A.K.; Wise, M.B. Static Spherically Symmetric Kerr-Schild Metrics and Implications for the Classical Double Copy.
arXiv 2015, arXiv:1512.02243.
104. Chester, D. Radiative double copy for Einstein-Yang-Mills theory. Phys. Rev. D 2018, 97, 084025. [CrossRef]
105. Chiodaroli, M.; Günaydin, M.; Johansson, H.; Roiban, R. Gauged supergravities and spontaneous supersymmetry breaking from
the double copy construction. Phys. Rev. Lett. 2018, 120, 171601. [CrossRef]
106. Azevedo, T.; Chiodaroli, M.; Johansson, H.; Schlotterer, O. Heterotic and bosonic string amplitudes via field theory. J. High Energy
Phys. 2018, 2018, 1–42. [CrossRef]
107. Cho, W.; Lee, K. Heterotic Kerr-Schild double field theory and classical double copy. J. High Energy Phys. 2019, 2019, 1–30.
[CrossRef]
108. Rudychev, I.; Sezgin, E. Superparticles in D> 11. Phys. Lett. 1997, B415, 363. [CrossRef]
109. Rudychev, I.; Sezgin, E.; Sundell, P. Supersymmetry in dimensions beyond eleven. Nucl. Phys. B 1998, 68, 285–294. [CrossRef]
110. Popławski, N.J. Nonsingular Dirac particles in spacetime with torsion. Phys. Lett. B 2010, 690, 73. [CrossRef]
111. Popławski, N. Noncommutative momentum and torsional regularization. Found. Phys. 2020, 50, 900–923. [CrossRef]
112. Popławski, N. Torsional regularization of vertex function. arXiv 2018, arXiv:1807.07068.
113. Bern, Z.; Chi, H.H.; Dixon, L.; Edison, A. Two-loop renormalization of quantum gravity simplified. Phys. Rev. D 2017, 95, 046013.
[CrossRef]
114. MacDowell, S.W.; Mansouri, F. Unified geometric theory of gravity and supergravity. Phys. Rev. Lett. 1977, 38, 739. [CrossRef]
115. Wise, D.K. MacDowell–Mansouri gravity and Cartan geometry. Class. Quantum Gravity 2010, 27, 155010. [CrossRef]
116. Bjorken, J. Darkness: What comprises empty space? Annalen der Physik 2013, 525, A67–A79. [CrossRef]
117. Aydemir, U. A scale at 10 MeV, gravitational topological vacuum, and large extra dimensions. Universe 2018, 4, 80. [CrossRef]
118. Krasnov, K.; Percacci, R. Gravity and unification: A review. Class. Quantum Gravity 2018, 35, 143001. [CrossRef]
119. Distler, J.; Garibaldi, S. There is no “theory of everything” inside E8. Commun. Math. Phys. 2010, 298, 419–436. [CrossRef]
120. Maalampi, J.; Roos, M. Physics of mirror fermions. Phys. Rep. 1990, 186, 53–96. [CrossRef]
121. Mukai, S. Simple Lie algebra and Legendre variety. Nagoya Suri Forum ¯ 1996, 3, 1–12.
122. Truini, P. Exceptional Lie algebras, SU (3), and Jordan pairs. Pac. J. Math. 2012, 260, 227–243. [CrossRef]
123. Marrani, A.; Truini, P. Exceptional lie algebras at the very foundations of space and time. P-Adic Numbers Ultrametric Anal. Appl.
2016, 8, 68–86. [CrossRef]
124. Slansky, R. Group theory for unified model building. Phys. Rep. 1981, 79, 1–128. [CrossRef]
125. Baez, J.; Huerta, J. The algebra of grand unified theories. Bull. Am. Math. Soc. 2010, 47, 483–552. [CrossRef]
Particles 2023, 6 171
126. Barr, S.M. A new symmetry breaking pattern for SO (10) and proton decay. Phys. Lett. B 1982, 112, 219–222. [CrossRef]
127. Derendinger, J.P.; Kim, J.E.; Nanopoulos, D.V. Anti-su (5). Phys. Lett. B 1984, 139, 170–176. [CrossRef]
128. Antoniadis, I.; Ellis, J.; Hagelin, J.S.; Nanopoulos, D.V. Supersymmetric flipped SU (5) revitalized. Phys. Lett. B 1987, 194, 231–235.
[CrossRef]
129. Tamvakis, K. Flipped so (10). Phys. Lett. B 1988, 201, 95–100. [CrossRef]
130. Antoniadis, I.; Ellis, J.R.; Hagelin, J.S.; Nanopoulos, D.V. The flipped SU (5) x U (1) string model revamped. Phys. Lett. B 1989, 231,
65–74. [CrossRef]
131. Lopez, J.L.; Nanopoulos, D.V. Flipped SU(5): Origins and Recent Developments. arXiv 1991, arXiv:9110036.
132. Huang, C.S.; Li, T.; Liu, C.; Shock, J.P.; Wu, F.; Wu, Y.L. Embedding flipped SU (5) into SO (10). J. High Energy Phys. 2006, 2006, 035.
[CrossRef]
133. Chen, C.M.; Chung, Y.C. Flipped SU (5) GUTs from E 8 singularities in F-theory. J. High Energy Phys. 2011, 2011, 49. [CrossRef]
134. Ellis, J.; Garcia, M.A.; Nagata, N.; Nanopoulos, D.V.; Olive, K.A. Symmetry breaking and reheating after inflation in no-scale
flipped SU (5). J. Cosmol. Astropart. Phys. 2019, 2019, 9. [CrossRef]
135. Croon, D.; Gonzalo, T.E.; Graf, L.; Košnik, N.; White, G. GUT physics in the era of the LHC. Front. Phys. 2019, 7, 76. [CrossRef]
136. Maekawa, N.; Yamashita, T. Flipped SO (10) model. Phys. Lett. B 2003, 567, 330–338. [CrossRef]
137. Bertolini, S.; Di Luzio, L.; Malinský, M. Minimal flipped S O (10) U (1) supersymmetric Higgs model. Phys. Rev. D 2011, 83, 035002.
[CrossRef]
138. Dubois-Violette, M. Exceptional quantum geometry and particle physics. Nucl. Phys. B 2016, 912, 426–449. [CrossRef]
139. Todorov, I.; Dubois-Violette, M. Deducing the symmetry of the standard model from the automorphism and structure groups of
the exceptional Jordan algebra. Int. J. Mod. Phys. A 2018, 33, 1850118. [CrossRef]
140. Dubois-Violette, M.; Todorov, I. Exceptional quantum geometry and particle physics II. Nucl. Phys. B 2019, 938, 751–761.
[CrossRef]
141. Schwichtenberg, J. Dark matter in E6 Grand unification. J. High Energy Phys. 2018, 2018, 1–25. [CrossRef]
142. de Rujula, A.; Georg, H.; Glashow, S.L. Fifth Workshop on Grand Unification; Kang, K., Fried, H., Frampton, F., Eds.; World Scientific:
Singapore, 1984.
143. Babu, K.S.; He, X.G.; Pakvasa, S. Neutrino masses and proton decay modes in SU (3)× SU (3)× SU (3) trinification. Phys. Rev. D
1986, 33, 763. [CrossRef]
144. Lazarides, G.; Panagiotakopoulos, C. MSSM from SUSY trinification. Phys. Lett. B 1994, 336, 190–193. [CrossRef]
145. Lazarides, G.; Panagiotakopoulos, C. Minimal supersymmetric standard model and large tan from SUSY trinification. Phys. Rev.
D 1995, 51, 2486. [CrossRef]
146. Kim, J.E. Z3 orbifold construction of SU (3) 3 GUT with sin2W0= 38. Phys. Lett. B 2003, 564, 35–41. [CrossRef]
147. Willenbrock, S. Triplicated trinification. Phys. Lett. B 2003, 561, 130–134. [CrossRef]
148. Carone, C.D.; Conroy, J.M. Higgsless grand unified theory breaking and trinification. Phys. Rev. D 2004, 70, 075013. [CrossRef]
149. Hetzel, J. Phenomenology of a left-right-symmetric model inspired by the trinification model. arXiv 2015, arXiv:1504.06739.
150. Camargo-Molina, J.E.; Morais, A.P.; Pasechnik, R.; Wessén, J. On a radiative origin of the Standard Model from Trinification. J.
High Energy Phys. 2016, 2016, 1–40. [CrossRef]
151. Babu, K.S.; Bajc, B.; Nemevšek, M.; Tavartkiladze, Z. Trinification at the TeV scale. AIP Conf. Proc. 2017, 1900, 020002.
152. Fukugita, M.; Yanagida, T.; Yoshimura, M. NN oscillation without left-right symmetry. Phys. Lett. B 1982, 109, 369–372. [CrossRef]
153. Majumdar, P. NN oscillations in an SU (6) GUT: With and without supersymmetry. Phys. Lett. B 1983, 121, 25–29. [CrossRef]
154. Tabata, K.; Umemura, I.; Yamamoto, K. A realistic SU (6) GUT with dynamical generation of gauge hierarchy. Prog. Theor. Phys.
1984, 71, 615–632. [CrossRef]
155. Hartanto, A.; Handoko, L.T. Grand unified theory based on the SU (6) symmetry. Phys. Rev. D 2005, 71, 095013. [CrossRef]
156. Huang, C.S.; Li, W.J.; Wu, X.H. E6 GUT through effects of dimension-5 operators. J. Phys. Commun. 2017, 1, 055025. [CrossRef]
157. Kawase, H.; Maekawa, N. Flavor structure of E 6 GUT models. Prog. Theor. Phys. 2010, 123, 941–955. [CrossRef]
158. Truini, P.; Rios, M.; Marrani, A. The Magic Star of Exceptional Periodicity. arXiv 2017, arXiv:1711.07881.
159. McCrimmon, K. A Taste of Jordan Algebras; Springer: New York, NY, USA, 2004.
160. Wilczek, F.; Zee, A. Families from spinors. Phys. Rev. D 1982, 25, 553. [CrossRef]
161. BenTov, Y.; Zee, A. Origin of families and S O (18) grand unification. Phys. Rev. D 2016, 93, 065036. [CrossRef]
162. Reig, M.; Valle, J.W.; Vaquera-Araujo, C.A.; Wilczek, F. A model of comprehensive unification. Phys. Lett. B 2017, 774, 667–670.
[CrossRef]
163. Reig, M.; Valle, J.W.; Wilczek, F. SO (3) family symmetry and axions. Phys. Rev. D 2018, 98, 095008. [CrossRef]
164. De Graaf, W.A.; Marrani, A. Real forms of embeddings of maximal reductive subalgebras of the complex simple Lie algebras of
rank up to 8. J. Phys. A Math. Theor. 2020, 53, 155203. [CrossRef]
165. Floerchinger, S. Real Clifford algebras and their spinors for relativistic fermions. Universe 2021, 7, 168. [CrossRef]
166. King, S.F. Predicting neutrino parameters from SO (3) family symmetry and quark-lepton unification. J. High Energy Phys. 2005,
2005, 105. [CrossRef]
167. Wilson, R.A. Subgroups of Clifford algebras. arXiv 2020, arXiv:2011.05171.
168. Wilson, R.A.; Dray, T.E.V.I.A.N.; Manogue, C.A. An octonionic construction of E8 and the Lie algebra magic square. arXiv 2022,
arXiv:2204.04996.
Particles 2023, 6 172
169. Manogue, C.A.; Dray, T.; Wilson, R.A. Octions: An E8 description of the Standard Model. arXiv 2022, arXiv:2204.05310.
170. Gogberashvili, M.; Sakhelashvili, O. Geometrical Applications of Split Octonions. arXiv 2015, arXiv:1506.01012.
171. Marrani, A.; Corradetti, D.; Chester, D.; Aschheim, R.; Irwin, K. A magic approach to octonionic Rosenfeld spaces. arXiv 2022,
arXiv:2212.06426.
172. Ivanov, E.A.; Niederle, J. Gauge formulation of gravitation theories. I. The Poincaré, de Sitter, and conformal cases. Phys. Rev. D
1982, 25, 976. [CrossRef]
173. Günaydin, M.; Sierra, G.; Townsend, P.K. Exceptional supergravity theories and the magic square. Phys. Lett. B 1983, 133, 72–76.
174. Günaydin, M.; Sierra, G.; Townsend, P.K. The geometry of N = 2 Maxwell-Einstein supergravity and Jordan algebras. Nucl. Phys.
B 1984, 242, 244–268. [CrossRef]
175. Kawai, H.; Lewellen, D.C.; Tye, S.H. A relation between tree amplitudes of closed and open strings. Nucl. Phys. B 1986, 26, 1–23.
[CrossRef]
176. Cheung, C.; Remmen, G.N. Twofold symmetries of the pure gravity action. J. High Energy Phys. 2017, 2017, 1–22. [CrossRef]
177. Cheung, C.; Remmen, G.N. Hidden simplicity of the gravity action. J. High Energy Phys. 2017, 2017, 1–18. [CrossRef]
178. Chu, C.S.; Giataganas, D. AdS/dS CFT correspondence. Phys. Rev. D 2016, 94, 106013. [CrossRef]
179. Langacker, P. Grand unified theories and proton decay. Phys. Rep. 1981, 72, 185–385. [CrossRef]
180. Chisholm, J.S.R.; Farwell, R.S. Clifford Algebras and Their Applications in Mathematical Physics: Proceedings of Second Workshop Held at
Montpellier, France, 1989; Springer: Dordrecht, The Netherlands, 1992; pp. 363–370.
181. Krasnov, K. Spontaneous symmetry breaking and gravity. Phys. Rev. D 2012, 85, 125023. [CrossRef]
182. Das, S.; Faizal, M. Dimensional reduction via a novel Higgs mechanism. Gen. Relativ. Gravit. 2018, 50, 87. [CrossRef]
183. Goldberger, W.D.; Grinstein, B.; Skiba, W. Distinguishing the Higgs boson from the dilaton at the Large Hadron Collider. Phys.
Rev. Lett. 2008, 100, 111802. [CrossRef] [PubMed]
184. Dijkgraaf, R.; Verlinde, E.; Verlinde, H. BPS quantization of the five-brane. Nucl. Phys. B 1997, 486, 89–113. [CrossRef]
185. Hestenes, D. Space-time structure of weak and electromagnetic interactions. Found. Phys. 1982, 12, 153–168. [CrossRef]
186. Chisholm, J.S.R.; Farwell, R.S. Electroweak spin gauge theories and the frame field. J. Phys. A Math. Gen. 1987, 20, 6561. [CrossRef]
187. Trayling, G.; Baylis, W.E. A geometric basis for the standard-model gauge group. J. Phys. A Math. Gen. 2001, 34, 3309. [CrossRef]
188. Hestenes, D. Gauge gravity and electroweak theory. In Proceedings of the Eleventh Marcel Grossmann Meeting: On Recent
Developments in Theoretical and Experimental General Relativity, Gravitation and Relativistic Field Theories, Berlin, Germany,
23–29 July 2008.
189. Sugamoto, A. 4d gauge theory and gravity generated from 3d gauge theory and gravity at high energy. Prog. Theor. Phys. 2002,
107, 793–804. [CrossRef]
190. Todorov, I.; Drenska, S. Octonions, Exceptional Jordan Algebra and The Role of The Group F4
in Particle Physics. Adv. Appl.
Clifford Algebr. 2018, 28, 82. [CrossRef]
191. Krasnov, K. SO (9) characterization of the standard model gauge group. J. Math. Phys. 2021, 62, 021703. [CrossRef]
192. Furey, C. Three generations, two unbroken gauge symmetries, and one eight-dimensional algebra. Phys. Lett. B 2018, 785, 84–89.
[CrossRef]
193. Todorov, I. Exceptional Quantum Algebra for the Standard Model of Particle Physics. Springer Proc. Math. Stat. 2019, 335, 29–52.
194. Bern, Z.; Carrasco, J.J.M.; Johansson, H. Perturbative quantum gravity as a double copy of gauge theory. Phys. Rev. Lett. 2010,
105, 061602. [CrossRef] [PubMed]
195. Baez, J.C.; Huerta, J. Division algebras and supersymmetry I. Proc. Symp. Pure Maths. 2010, 81, 65.
196. Truini, P.; Marrani, A.; Rios, M. Magic star and exceptional periodicity: An approach to quantum gravity. J. Phys. Conf. Ser. 2019,
1194, 012106. [CrossRef]
197. Vafa, C. Evidence for F-theory. Nucl. Phys. B 1996, 469, 403–415. [CrossRef]
198. Bars, I. S theory. Phys. Rev. 1997, D55, 2373.
199. Bars, I.; Kuo, Y.C. Super Yang-Mills theory in 10+ 2 dimensions, The 2T-physics Source for N= 4 SYM and M (atrix) Theory. arXiv
2010, arXiv:1008.4761.
Disclaimer/Publisher’s Note: The statements, opinions and data contained in all publications are solely those of the individual
author(s) and contributor(s) and not of MDPI and/or the editor(s). MDPI and/or the editor(s) disclaim responsibility for any injury to
people or property resulting from any ideas, methods, instructions or products referred to in the content.