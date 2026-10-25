The Standard Model, The Exceptional Jordan Algebra, and Triality
Latham Boyle
Perimeter Institute for Theoretical Physics, Waterloo, Ontario, Canada, N2L 2Y5
(Dated: June 2020)
Jordan, Wigner and von Neumann classified the possible algebras of quantum mechanical observables, and found they fell into 4 “ordinary” families, plus one remarkable outlier: the exceptional Jordan algebra. We point out an intriguing relationship between the complexification of this algebra and the standard model of particle physics, its minimal left-right-symmetric
SU(3) × SU(2)L × SU(2)R × U(1) extension, and Spin(10) unification. This suggests a geometric
interpretation, where a single generation of standard model fermions is described by the tangent
space (C ⊗ O)
2
of the complex octonionic projective plane, and the existence of three generations is
related to SO(8) triality.
INTRODUCTION
Many basic questions about the standard model of particle physics remain open. For example:
• (i) Where does the standard model gauge group
GSM = [SU(3)C ×SU(2)L×U(1)Y ]/Z6 come from?
• (ii) Why does each generation of standard model
fermions (including a right-handed neutrino in each
generation) transform according to the following
strange representation of GSM:
ρSM = (3, 2,+
1
6
) ⊕ (¯3, 1,+
1
3
) ⊕ (¯3, 1,−
2
3
)
⊕ (1, 2,−
1
2
) ⊕ (1, 1,+ 1 ) ⊕ ( 1, 1, 0) ? (1)
• (iii) Why are there three generations of standard
model fermions (i.e. three copies of ρSM)?
Soon after the standard model fell into place, physicists had an important insight into question (ii): they
noticed that if GSM were embedded in certain simpler,
more unified groups like SU(5) [1] or Spin(10) [2, 3],
then the standard model fermions would simultaneously
organize themselves into simpler, more unified representations of those groups (see [4] for an introduction). Most
strikingly, they found that if GSM were embedded in the
simple group Spin(10), then each generation of 16 standard model fermions would also be precisely described by
a single 16-dimensional complex irrep (the Weyl spinor)
of Spin(10) so that, after restricting Spin(10) to its subgroup GSM, this single irrep would decompose precisely
into the desired representation ρSM! It is hard to believe
that this is a coincidence, and more likely that it is an
important clue about the standard model and what lies
beyond it, although the correct interpretation of this clue
(and, in particular, whether it points to a grand-unified
gauge theory in four-dimensional spacetime, as physicists
originally believed in the 1970s) is still unclear.
Recently, as we review in the next section, Todorov
and Dubois-Violette [5] pointed out an intriguing new
connection between the standard model and the exceptional Jordan algebra h3(O), which may be a new clue
about questions (i) and (iii). Indeed, they propose h3(O)
as the structure underlying the standard model [6–10].
Here we make a new proposal, inspired by their clue.
In brief, we suggest that h3(O) should be replaced by
its complexification h
C
3
(O). As we will see, this change:
(i) incorporates the earlier Spin(10) insight; (ii) embeds
GSM and ρSM in a left-right (“LR”) symmetric extension
based on SU(3)×SU(2)L ×SU(2)R ×U(1) which (as we
review) has recently been shown to neatly explain several observational facts [11–13]); and (iii) suggests a new
geometric interpretation of the standard model fermions,
based on E6, triality, and the “magic square.”
REVIEW: GSM FROM h3(O)
In this section, we review the main result in [5], and
its interpretation [14].
First, we must introduce the octonions O and the exceptional Jordan algebra h3(O). For a more in-depth introduction to these topics, see the excellent review [15].
The octonions O. A celebrated theorem states that
there are only four normed division algebras: the real
numbers R, the complex numbers C, the quaterions
H, and the octonions O (which are 1-, 2-, 4-, and 8-
dimensional, respectively). Just as a complex number
z ∈ C may be written z = a0 + a1i, and a quaternion
q ∈ H may be written q = a0 + a1i + a2j + a3k, an
octonion x ∈ O may be written
x = a0 + a1i + a2j + a3k + a4l + a5 il + a6 jl + a7 kl (2)
where the aµ (µ = 0, . . . , 7) are real coefficients, each
of the seven imaginary units {i, j, k, l, il, jl, kl} squares
to −1, and the product of any two distinct imaginary
units gives a third imaginary unit, according to the rule
shown by the “Fano plane” in Fig. 1. The octonion x has
conjugate x
∗ given by negating the ai (for i = 1, . . . , 7).
The exceptional Jordan algebra h3(O). Soon after
the discovery of quantum mechanics, Jordan characterized the possible algebras of quantum mechanical observarXiv:2006.16265v1 [hep-th] 29 Jun 2020
2
FIG. 1: Fano plane summarizing octonionic multiplication,
and our conventions. See Sec. 2.1 in [15] for more explanation.
ables; and these “Euclidean Jordan algebras” were then
classified by Jordan, Wigner and von Neumann (JWvN)
[16]. Much as Killing and Cartan classified the simple
Lie algebras into 4 infinite families (An, Bn, Cn and Dn)
and 5 exceptional cases (G2, F4, E6, E7 and E8), JWvN
classified the simple Euclidean Jordan algebras into 4 infinite families and one outlier: the exceptional Jordan
algebra. This is the algebra h3(O) of hermitian 3 × 3
matrices with octonionic entries
y =


α1 x3 x
∗
2
x
∗
3 α2 x1
x2 x
∗
1 α3

 (αi ∈ R, xi ∈ O) (3)
and with the product y1 ◦ y2 of two elements y1, y2 ∈
h3(O) given by half their matrix anti-commutator:
y1 ◦ y2 ≡
1
2
(y1y2 + y2y1). (4)
Automorphisms of h3(O). The automorphisms of
h3(O) form the exceptional Lie group F4 [15, 17]. Among
these automorphisms, we now describe two natural subgroups, H1 and H2, which intersect to form GSM.
To describe the first subgroup, H1, we start by choosing an embedding of C in O: without loss of generality,
we choose the imaginary unit l ∈ O to coincide with the
imaginary unit in C. Then, writing the octonion (2) as
x = (a0+a4l)+i(a1+a5l)+j(a2+a6l)+k(a3+a7l) (5)
we can associate each element x ∈ O with an element
z + Z~ ∈ C ⊕ C
3
, where
z ≡ a0 + a4l ∈ C, Z~ ≡


a1 + a5l
a2 + a6l
a3 + a7l

 ∈ C
3
. (6)
This same choice associates each of the three octonions
xi ∈ O in (15) with an element zi + Z~
i ∈ C ⊕ C
3
, so that
we can associate the element y ∈ h3(O) with an element
yˆ + m ∈ h3(C) ⊕ M3(C) where
yˆ ≡


α1 z3 z
∗
2
z
∗
3 α2 z1
z2 z
∗
1 α3

∈h3(C), m≡(Z~
1Z~
2Z~
3)∈M3(C). (7)
The general automorphism of h3(O) that preserves this
embedding of C in O is then (see Thrm. 2.12.2 in [17])
yˆ → V yVˆ
†
, m → UmV †
(8)
where U and V are arbitrary elements of SU(3). Since
the automorphism is unchanged by the transformation
{U, V } → e
2πi/3{U, V }, these automorphisms form the
subgroup H1 = [SU(3) × SU(3)]/Z3.
To describe the second subgroup, H2, note that there is
a duality between the exceptional Jordan algebra h3(O)
and a geometric object: the octonionic projective plane
(or “Moufang plane”) OP2
[15, 18]. In particular, the
points in OP2
correspond to the rank-one idempotents
in h3(O), and the isometries of OP2
correspond to the
automorphisms of h3(O). In particular, the isometries of
OP2
that fix a point correspond to the automorphisms of
h3(O) which fix a rank-one idempotent Π which, without
loss of generality, we can take to be
Π =


0 0 0
0 0 0
0 0 1

 . (9)
These form the subgroup H2 =Spin(9) (Thrm 2.7.4 [17]).
Todorov and Dubois-Violette’s result. The intersection of these two subgroups consists of the automorphisms that simultaneously preserve the embedding of C
in O, and also preserve the idempotent Π. These are
the automorphisms of the form (8) with the additional
property that V ∈ SU(3) has the block diagonal form
V =

ϕv 0
0 ϕ
−2

(10)
where v ∈ SU(2) and ϕ ∈ U(1). Thus, an element
{U, v, ϕ} ∈ SU(3)×SU(2)×U(1) determines an automorphism in H1 ∩ H2; but this automorphism is unchanged
by the transformation {U, v, ϕ} → {U, −v, −ϕ} or by
the transformation {U, v, ϕ} → {e
2πi/3U, v, e
2πi/3ϕ}. So
the intersection H1 ∩ H2 is precisely the standard model
gauge group GSM = [SU(3) × SU(2) × U(1)]/Z6, which
is the key result in Ref. [5].
Baez’s Interpretation. Baez gave a suggestive interpretation of this result [14]. First note that the automorphisms in H2 are those that fix a copy of h2(O)
within h3(O), while those in H1 ∩ H2 = GSM also fix a
copy of h2(C) within h2(O). Next note that h2(O) is a
10-dimensional vector space, and the 2 × 2 matrix determinant equips this space with a natural quadratic form
of signature (1, 9). In other words, h2(O) may be identified with 10d Minkowski spacetime M10; and, by the
3
same token, h2(C) may be identified with 4d Minkowski
spacetime M4. In this sense, we may interpret Todorov
and Dubois-Violette’s result [5] as saying:
If we fix a copy of M10 inside h3(O), and also fix a
copy of M4 inside M10, the residual symmetry is GSM!
This way of phrasing the result is strikingly suggestive. Moreover, as reviewed in [15], SO(8) triality plays
a fundamental underlying role in the exceptional Jordan
algebra and, as emphasized in [6–10], it is tempting to
speculate that this phenomenon underlies the existence
of three generations of standard model fermions. (We
will have more to say about this below.)
This completes our review of previous observations:
taken together, they are an intriguing hint that the exceptional Jordan algebra is related to the standard model.
LEFT-RIGHT (LR) SYMMETRY FROM h
C
3 (O)
Let us take this hint seriously, and see where it leads.
A natural question is how the standard model fermions,
with their peculiar representation (1), fit into the picture?
Refs. [6–10] have made a few different proposals in this
regard [33]. Here we are led to a different proposal.
To motivate our solution, let us start with a problem:
we have seen that the symmetry underlying h3(O) (or
its subalgebra h2(O)) is F4 (or its subgroup Spin(9)),
and both of these groups contain GSM. But there is
a reason that one ordinarily does not encounter unified
theories based on these gauge groups: they only have
real or pseudo-real representations, while the standard
model representation (1) is complex, and complex representations are needed in order to construct a chiral
gauge theory. (A “complex” representation is one that
is not equivalent to its complex conjugate representation.) Extending from the automorphism groups (F4 and
Spin(9)) to the corresponding “structure groups” (E6,−26
and Spin(9, 1)) is no help, as the relevant representations
(27 and 16) are still not complex [15].
How, then, should we obtain the desired complex representation from the exceptional Jordan algebra? A clue
is that, among the five compact exceptional groups, E6 is
the only one with complex representations [34]. Can we
obtain compact E6 from the exceptional Jordan algebra?
Yes, but we must switch from h3(O) (a 27-dimensional
algebra over the field R of real scalars), to its complexification h
C
3
(O) (the corresponding 27-dimensional algebra
over the field C of complex scalars). Indeed, E6 is most
elegantly defined as the group of invertible linear transformations from h
C
3
(O) to itself, that preserve its natural
inner product and determinant (see Section 3.1 in [17]).
Next we define subgroups (H˜
1 and H˜
2) of E6 that parallel the previous section’s subgroups (H1 and H2) of F4.
Before we describe these subgroups in detail, we must
be careful to distinguish two different copies of the complex numbers: one copy C is embedded in O (with imaginary unit given as before by the imaginary octonion l),
while the other copy C is the field of complex scalars
(whose imaginary unit we will denote by I). We should
also be careful to distinguish between three types of conjugation: conjugation in the field of complex scalars C,
which we denote by z → z¯; conjugation in O (and hence
also conjugation in C) which we denote, as before, by
x → x
∗
; and conjugation in O combined with matrix
transposition, which we denote by A → A† = (A∗
)
T
.
H˜
1 is defined in direct analogy with H1: just as H1 is
the subgroup of F4 transformations (of h3(O)) that preserve the embedding of C in O, H˜
1 is the subgroup of E6
transformations (of h
C
3
(O)) that preserve the embedding
of C in O. Let us describe this subgroup concretely. As
before, we can write an element y ∈ h
C
3
(O) as in Eq. (15),
except now the three αi and xi are elements of R
C and
OC (the complexifications of R and O); and, as before,
we can split each such element y into ˆy + m, except now
yˆ and m are elements of h
C
3
(C) and MC
3
(C) (the complexifications of h3(C) and M3(C)). Now, if we define
ι ≡
1
2
(1 + Il) and V (VL, VR) ≡ VL¯ι + VRι (11)
then the subgroup H˜
1 of the E6 transformations of h
C
3
(O)
that preserve the embedding of C in O is given (Thrm.
3.13.5 in [17]) by the following generalization of Eq. (8) :
hˆ →V (VL, VR)hVˆ (VL, VR)
†
, m→UmV¯ (VL, VR)
†
(12)
where U, VL and VR are arbitrary elements of SU(3)
(3 × 3 matrices whose elements are valued in the octonion sub-algebra C = {a0 + a4l}). Since this transformation is unchanged by the transformation {U, VL, VR} →
e
2πi/3{U, VL, VR}, these automorphisms form the subgroup H˜
1 = [SU(3) × SU(3) × SU(3)]/Z3.
H˜
2 is defined in direct analogy with H2: just as H2
is the subgroup of F4 transformations that preserve the
rank-one idempotent (9), H˜
2 is the subgroup of E6 transformations that preserve the rank-one idempotent (9).
This subgroup is H˜
2 = Spin(10) (Thrm 3.10.4 in [17]).
LR-symmetric gauge group: GLR. In the previous
section, we reviewed the main result in [5]: within h3(O),
H1 ∩ H2 = GSM. Now let us consider the analogous
intersection H˜
1 ∩ H˜
2: these are the transformations of
the form (12) with the additional property that A and B
both have the block diagonal form:
VL =

ϕ vL 0
0 ϕ
−2

VR =

ϕ vR 0
0 ϕ
−2

(13)
where vL, vR ∈ SU(2) and ϕ ∈ U(1). Thus, an element
{U, vL, vR, ϕ} ∈ SU(3)×SU(2)L ×SU(2)R ×U(1) determines a transformation in H˜
1 ∩ H˜
2; but this transformation is unchanged by the replacement {U, vL, vR, ϕ} →
{U, −vL, −vR, , −ϕ} or the replacement {U, vL, vR, ϕ} →
{e
2πi/3U, vL, vR, e
2πi/3ϕ}. So H˜
1 ∩ H˜
2 = GLR where
GLR = [SU(3) × SU(2)L × SU(2)R × U(1)]/Z6 (14)
4
is the widely-studied minimal left-right-symmetric extension of GSM. This is one of our key new results.
LR-symmetric representation: ρLR. Under E6,
the elements of h
C
3
(O) transform as a single complex
irrep, the 27 of E6. When restricted to the subgroup
H˜
2 = Spin(10), 27 splits into 1 ⊕ 10 ⊕ 16 as follows:
y =


α1 x3 x
∗
2
x
∗
3 α2 x1
x2 x
∗
1 α3

 (αi ∈ R
C , xi ∈ O
C ). (15)
In particular, the column (or row) in violet transforms as
the 16 of Spin(10) – i.e. just like a single generation of
fermions in Spin(10) grand unification. When we further
restrict from Spin(10) to its subgroup H˜
1 ∩ H˜
2 = GLR,
the 16 of Spin(10) further splits into the representation
ρLR = (3, 2, 1, +
1
6
) ⊕ (¯3, 1, 2, −
1
6
)
⊕ (1, 2, 1, −
1
2
) ⊕ (1, 1, 2, +
1
2
). (16)
LR-symmetric model. But GLR (14) and ρLR (16)
are precisely the gauge group and fermion representation
in the minimal left-right symmetric extension of the standard model [26]. A particularly appealing version of this
model [11–13] has two Higgs fields, HL and HR, matter
content neatly summarized as follows
SU(3) SU(2)L SU(2)R U(1)
q
i
L
3 2 1 +1/6
q
i
R 3 1 2 +1/6
l
i
L
, HL 1 2 1 −1/2
l
i
R, HR 1 1 2 −1/2
(17)
and a Z2 symmetry under the combined action of spatial
parity and the exchange {q
i
L
, li
L
, HL} ↔ {q
i
R, li
R, HR}. If
the VEV of HR is much higher than the electroweak scale,
then below this scale, the theory reduces to the standard
model, with gauge group GSM, fermion representation
ρSM, and the usual Higgs field (HL). As shown in [11–
13], this model is not only experimentally viable, but
can simultaneously: (i) explain the vanishing of the Higgs
coupling λ at ∼ 1010 GeV; (ii) provide an elegant solution
to the strong-CP problem [27]; (iii) give precise gaugecoupling unification; and (iv) account for dark matter
and the cosmological matter/anti-matter asymmetry.
THE MAGIC SQUARE AND TRIALITY
The preceding ideas may be given a geometric interpretation, via the intriguing “magic square” construction [15].
The magic square maps each pair of normed division
algebras (K, K˜ ) to a Lie group M(K, K˜ ), which may be
interpreted as the symmetry group of the “Rosenfeld projective plane” (K ⊗ K˜ )P
2
[15]. The construction may be
elegantly formulated in terms of triality: the Lie algebra
m(K, K˜ ) corresponding to M(K, K˜ ) has the form [28, 29]
m(K, K˜ )=t(K)+t(K˜ )+(K⊗K˜ )1+(K⊗K˜ )2+(K⊗K˜ )3,(18)
where t(K) is the triality algebra of K, and the Lie bracket
on the right-hand side is defined e.g. in Section 4.3 of [29].
In particular, E6 arises as M(C, O) and is interpreted
as the symmetry group of the complex octonionic projective plane (C ⊗ O)P
2
. Using t(C) = u(1) + u(1) and
t(O)=so(8), Eq. (18) then becomes [15, 30]
e6=u(1)+so(2)+so(8)+(C⊗O)+(C⊗O)
2
(19a)
=u(1) + so(10) + (C ⊗ O)
2
. (19b)
To interpret this equation, we recall the perspective of
Klein (or Cartan) geometry [31, 32], where a symmetric
space is a coset space X = G/H, with G the symmetry
group of X, and H the subgroup that stabilizes a point.
First recall how this perspective applies to (“external”)
spacetime geometry M4: we can regard Minkowski space
M4 as Gext/Hext, where Gext = ISO(3, 1) is the Poincare
group, and Hext = SO(3, 1) is the Lorentz group. At the
Lie algebra level, we start from the full Poincare algebra
iso(3, 1) = so(3, 1) + p, remove the stabilizer subalgebra
so(3, 1), and then the remaining translation generators p
form the tangent space to M4, and automatically transform as the 4d (vector) irrep of Hext = SO(3, 1).
The same perspective provides a closely parallel account of the (“internal”) geometry (C⊗O)P
2
: we can regard the complex octonionic projective plane (C ⊗ O)P
2
as Gint/Hint, where Gint = E6, and Hint = [U(1) ×
Spin(10)]/Z4 [15, 17]. At the Lie algebra level, we start
from Eq. (19b) for e6, remove the stabilizer subalgebra
u(1)+so(10), and then the remaining generators (C⊗O)
2
form the tangent space to (C ⊗ O)P
2
, and automatically
transform as the 16d irrep of Hint.
Note that Hint is the subgroup of Gint that stabilizes
the rank-one idempotent Π in Eq. (9) up to a phase (see
Lemma 3.10.1 in [17]) while, as before, Spin(10) < Hint
is the subgroup that stabilizes Π precisely, and GLR <
Spin(10) is the subgroup that also stabilizes the embedding of C in O. Thus, the tangent space (C ⊗ O)
2 of
(C ⊗ O)P
2
transforms precisely as the 16 of Spin(10), as
the representation ρLR of GLR, and as the representation
ρSM of GSM – i.e. just as desired for a single generation
of standard model fermions.
Much as Hint = SO(3, 1) is promoted to a local lorentz
symmetry, mixing the four components in a tetrad, Hext
(or Spin(10), or GLR, or GSM) is promoted to a local
gauge symmetry, mixing the 16 fermions in a generation.
Note that, in rewriting (18) in the form (19b) we had
to choose one of the three copies of (C ⊗ O) in (19a)
to include in so(10); but these three copies of (C ⊗ O)
are permuted by so(8) triality symmetry in (19a) [15, 28,
29]. In this sense, if the standard model fermions really
correspond to the tangent space (C⊗O)
2 of (C ⊗ O)P
2
,
5
as we have suggested, then they inevitably arise in three
triality-related ways when constructing (C ⊗ O)P
2
from
E6. It is natural to suspect that this is the origin of
the three generations of fermions in the standard model.
This topic will be further explored in a follow-up paper.
Many questions remain about the ideas presented here,
but we feel our results already provide intriguing evidence
that h
C
3
(O), (C⊗O)P
2
, and the related objects discussed
above, are intimately connected to the standard model.
Acknowledgements. I thank Ben Albert, Shane
Farnsworth and Ivan Todorov for conversations. Research at the Perimeter Institute is supported by the
Government of Canada through the Department of Innovation, Science and Economic Development and by the
Province of Ontario through the Ministry of Research
and Innovation.
[1] H. Georgi and S. Glashow, Phys. Rev. Lett. 32, 438-441
(1974) doi:10.1103/PhysRevLett.32.438
[2] H. Georgi, AIP Conf. Proc. 23, 575-582 (1975)
doi:10.1063/1.2947450
[3] H. Fritzsch and P. Minkowski, Annals Phys. 93, 193-266
(1975) doi:10.1016/0003-4916(75)90211-0
[4] J. C. Baez and J. Huerta, Bull. Am. Math. Soc.
47, 483-552 (2010) doi:10.1090/S0273-0979-10-01294-2
[arXiv:0904.1556 [hep-th]].
[5] I. Todorov and M. Dubois-Violette, Int. J.
Mod. Phys. A 33, no.20, 1850118 (2018)
doi:10.1142/S0217751X1850118X [arXiv:1806.09450
[hep-th]].
[6] M. Dubois-Violette, Nucl. Phys. B 912, 426-449 (2016)
doi:10.1016/j.nuclphysb.2016.04.018 [arXiv:1604.01247
[math.QA]].
[7] I. Todorov and S. Drenska, Adv. Appl. Clifford Algebras 28, no. 4, 82 (2018) doi:10.1007/s00006-018-0899-y
[arXiv:1805.06739 [hep-th]].
[8] M. Dubois-Violette and I. Todorov, “Exceptional quantum geometry and particle physics II,” Nucl. Phys. B
938, 751-761 (2019) doi:10.1016/j.nuclphysb.2018.12.012
[arXiv:1808.08110 [hep-th]].
[9] I. Todorov, [arXiv:1911.13124 [hep-th]].
[10] M. Dubois-Violette and I. Todorov, [arXiv:2003.06591
[hep-th]].
[11] L. J. Hall and K. Harigaya, “Implications of Higgs Discovery for the Strong CP Problem and Unification,”
JHEP 10, 130 (2018) doi:10.1007/JHEP10(2018)130
[arXiv:1803.08119 [hep-ph]].
[12] L. J. Hall and K. Harigaya, “Higgs Parity Grand Unification,” JHEP 11, 033 (2019)
doi:10.1007/JHEP11(2019)033 [arXiv:1905.12722 [hepph]].
[13] J. A. Dror, D. Dunsky, L. J. Hall and K. Harigaya,
“Sterile Neutrino Dark Matter in Left-Right Theories,”
[arXiv:2004.09511 [hep-ph]].
[14] J. C. Baez, “Exceptional Quantum Geometry and
Particle Physics,” The n-Category Cafe, 27 Aug.
2018, https://golem.ph.utexas.edu/category/2018/
08/exceptional_quantum_geometry_a.html
[15] J. C. Baez, “The Octonions,” Bull. Am. Math. Soc.
39, 145-205 (2002) doi:10.1090/S0273-0979-01-00934-X
[arXiv:math/0105155 [math.RA]].
[16] P. Jordan, J. von Neumann and E. P. Wigner, Annals
Math. 35, 29 (1934). doi:10.2307/1968117
[17] I. Yokota, “Exceptional Lie Groups,” [arXiv:0902.0431
[math.DG]].
[18] R. Moufang, Abh. Math. Sem. Hamburg 9, 207222
(1933).
[19] M. Gunaydin and F. Gursey, J. Math. Phys. 14, 1651-
1667 (1973) doi:10.1063/1.1666240
[20] M. Gunaydin and F. Gursey, Phys. Rev. D 9, 3387 (1974)
doi:10.1103/PhysRevD.9.3387
[21] G. M. Dixon, Division Algebras: Octonions, Quaternions, Complex Numbers and the Algebraic Design of
Physics, Vol. 290. Springer (2013).
[22] C.Furey, Phys. Lett. B 785, 84 (2018) [arXiv:1910.08395
[hep-th]].
[23] L. Boyle and S. Farnsworth, [arXiv:1910.11888 [hep-th]].
[24] S. Farnsworth, [arXiv:2003.01708 [hep-th]].
[25] F. Gursey, P. Ramond and P. Sikivie, Phys. Lett. B 60,
177-180 (1976) doi:10.1016/0370-2693(76)90417-2
[26] R. N. Mohapatra and J. C. Pati, Phys. Rev. D 11, 566-
571 (1975) doi:10.1103/PhysRevD.11.566
[27] K. Babu and R. N. Mohapatra, Phys. Rev. D 41, 1286
(1990) doi:10.1103/PhysRevD.41.1286
[28] P. Ramond, “Introduction to exceptional Lie groups and
algebras,” No. CALT-68-577. 1976 (unpublished).
[29] C. H. Barton and A. Sudbery, “Magic squares and matrix
models of Lie algebras.” Advances in Mathematics 180.2
(2003): 596-647 [arXiv:math/0203010 [math.RA]].
[30] J. F. Adams, Lectures on Exceptional Lie Groups, eds. Z.
Mahmud, M. Mimira, U. Chicago Press (1996).
[31] R. W. Sharpe, Differential geometry: Cartan’s generalization of Klein’s Erlangen program, Springer (2000).
[32] D. K. Wise, Class. Quant. Grav. 27, 155010
(2010) doi:10.1088/0264-9381/27/15/155010 [arXiv:grqc/0611154 [gr-qc]].
[33] Also see [19–24] for various other proposals about how
the octonions and/or Jordan algebras are related to the
standard model.
[34] For this reason, E6 has long been considered as a candidate grand unified gauge group [25]; but in our paper,
E6 will appear in a different way.