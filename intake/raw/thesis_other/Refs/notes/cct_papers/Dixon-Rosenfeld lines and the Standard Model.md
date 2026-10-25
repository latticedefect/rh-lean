Eur. Phys. J. C (2023) 83:849
https://doi.org/10.1140/epjc/s10052-023-12006-8
Regular Article - Theoretical Physics
Dixon-Rosenfeld lines and the Standard Model
David Chester1,a , Alessio Marrani2,b, Daniele Corradetti3,c, Raymond Aschheim1,d, Klee Irwin1,e
1 Quantum Gravity Research, Topanga Canyon Rd 101 S, Topanga, CA 90290, USA
2 Instituto de Física Teorica, Departamento de Física, Universidad de Murcia, Campus de Espinardo, 30100 Murcia, Spain
3 Departamento de Matemática, Universidade do Algarve, Campus de Gambelas, 8005-139 Faro, Portugal
Received: 30 March 2023 / Accepted: 5 September 2023 / Published online: 22 September 2023
© The Author(s) 2023
Abstract We present three new coset manifolds named
Dixon-Rosenfeld lines that are similar to Rosenfeld projective lines except over the Dixon algebra C⊗H⊗O. Three different Lie groups are found as isometry groups of these coset
manifolds using Tits’ formula. We demonstrate how Standard
Model interactions with the Dixon algebra in recent work
from Furey and Hughes can be uplifted to tensor products
of division algebras and Jordan algebras for a single generation of fermions. The Freudenthal–Tits construction clarifies
how the three Dixon-Rosenfeld projective lines are contained
within C ⊗ H ⊗ J2(O), O ⊗ J2(C ⊗ H), and C ⊗ O ⊗ J2(H).
Contents
1 Introduction and motivation ............. 1
1.1 Tensor products on unital composition algebras 2
1.2 The Dixon algebra ............... 2
2 Dixon-Rosenfeld lines ................ 3
2.1 Dixon lines as coset manifold ......... 3
2.2 Tits’ magic formula ............... 4
2.3 Three isometry groups ............. 4
2.4 Three Dixon lines ................ 7
3 Relationship with octonionic Rosenfeld lines .... 9
4 Projective lines over C ⊗ H via C ⊗ J2(H) . . . . . 11
4.1 Generalized minimal left ideals of C ⊗ H . . . 11
4.2 Generalized minimal left ideals of C ⊗ J2(H) . 11
5 Projective lines over C ⊗ O via C ⊗ J2(O) . . . . . 12
a e-mail: DavidC@QuantumGravityResearch.org (corresponding
author)
b e-mail: alessio.marrani@um.es (corresponding author)
c e-mail: a55944@ualg.pt (corresponding author)
d e-mail: Raymond@QuantumGravityResearch.org (corresponding
author)
e e-mail: Klee@QuantumGravityResearch.org (corresponding author)
5.1 Minimal left ideals of Cl(6) via chain algebra
C ⊗ ←−
O . . . . . . . . . . . . . . . . . . . . . 12
5.2 Uplift of Cl(6) in C ⊗ ←−−− J2(O) . . . . . . . . . . 13
6 Projective lines over C ⊗ H ⊗ O . . . . . . . . . . 15
6.1 One generation from C ⊗ H ⊗ O . . . . . . . . 15
6.2 Uplift to C ⊗ H ⊗ J2(O) . . . . . . . . . . . . 16
6.3 Uplift to O ⊗ J2(C ⊗ H) . . . . . . . . . . . . 17
6.4 Uplift to C ⊗ O ⊗ J2(H) . . . . . . . . . . . . 18
7 Conclusions . . . . . . . . . . . . . . . . . . . . . 18
Appendix A: J2(C ⊗ H) as 4 × 4 complex matrices . . 19
Appendix B: Demonstration of der(J2 (C ⊗ H)) ∼= su(4) 20
Appendix C: Demonstration that the algebra aII given
by Tits’ formula does not contain the Dixon algebra
T with a 3 representation of der(H) . . . . . . . . . 22
References . . . . . . . . . . . . . . . . . . . . . . . . 23
1 Introduction and motivation
We focus on the definition of three coset manifolds of dimension 64 that we call Dixon-Rosenfeld lines. Each contains
an isometry group whose Lie algebra is obtained from Tits’
magic formula. These three constructions are obtained similarly to how projective lines are obtained over R, C, H and
O; therefore, they can be thought of as “generalized” projective lines over the Dixon algebra T ≡ C ⊗ H ⊗ O in the
sense presented by Rosenfeld in [41–43].
The division algebras have been used for a wide variety of
applications in physics [5,10,32,37,39,47]. In 1973, Gürsey
and Günaydin discussed the relationship of octonions and
split octonions to QCD [32,33]. Later, Dixon introduced the
algebra T ≡ C ⊗ H ⊗ O for a single generation of fermions
in the Standard Model [13–17]. This line of investigation
was revived when Furey further explored the Standard Model
with the Dixon algebra [22–28] and Castro introduced gravi123
849 Page 2 of 24 Eur. Phys. J. C (2023) 83 :849
tational models involving the Dixon algebra [7–9].1 Recently,
Furey and Hughes focused on Weyl spinors for one generation of the Standard Model fermions with T [29,30].
Our work on Dixon-Rosenfeld lines defines three homogeneous spaces that locally embed a representation of T to
encode one generation of fermions in the Standard Model.
Section 2 shows that three coset manifolds of real dimension
64 are possible, giving three non-simple Lie algebras as isometry groups that are obtained from Tits formula. Section 3
analyzes the relationship between the new Dixon-Rosenfeld
lines with the Rosenfeld lines. Section 4 uplifts scalar, spinor,
vector, and 2-form representations of the Lorentz group representations with C ⊗ H from Furey [22] to C ⊗ J2(O).
Section 5 uplifts the Standard Model fermionic charge sector
described by Furey with C ⊗ O [24] to C ⊗ J2(O). Section 6 uplifts recent work by Furey and Hughes for encoding
Standard Model interactions with C ⊗ H ⊗ O [29] to the
three different realizations of the Dixon-Rosenfeld lines via
C ⊗ H ⊗ J2(O), O ⊗ J2(C ⊗ H), and C ⊗ O ⊗ J2(H). Section 7 concludes with a summary of our work and outlines
prospects for future work.
1.1 Tensor products on unital composition algebras
An algebra is a vector space X with a bilinear multiplication. Different properties of the multiplication give rise to
numerous kind of algebras. Indeed, for what it will be used
in the following sections, an algebra X is said to be commutative if xy = yx for every x, y ∈ X, is associative if
satisfies x (yz) = (xy)z, is alternative if x(yx) = (xy)x,
flexible if x(yy) = (xy)y and, finally, power-associative if
x(xx) = (xx)x and (xx)(xx) = ((xx)x)x. It is worth noting that the last four proprieties are progressive and proper
refinements of associativity, i.e.
associative ⇒ alternative ⇒ flexible ⇒ power-associative.
Every algebra has a zero element 0 ∈ X, since X has to be
a group in respect to the sum, but if it also does not have zero
divisors, then X is called a division algebra, i.e. if xy = 0
then or x = 0 or y = 0. While the zero element is always
present in any algebra, if it exists an element 1 ∈ X such that
1x = x1 = x for all x ∈ X then the algebra is unital. Finally,
if we can define over X an involution, called conjugation, and
a quadratic form N, called norm, such that
N (x) = x x, (1)
N (xy) = N (x) N (y), (2)
1 While Gürsey and Günaydin explored the use of split octonions Os
for quarks, Furey clarified how C ⊗ O leads to quarks and leptons [22],
which contains both O and Os as subalgebras. QCD gauges the compact
SU(3), which is a maximal subgroup of the automorphism group over
the octonions Aut(O) = G2.
Table 1 Ordinality, commutativity, associativity, alternativity, flexibility, and power associativity are summarized for the division algebras
Algebra Ord Comm Ass Alter Flex Pow. Ass
R Yes Yes Yes Yes Yes Yes
C No Yes Yes Yes Yes Yes
H No No Yes Yes Yes Yes
O No No No Yes Yes Yes
with x, y ∈ X and x as the conjugate of x, then the algebra
is called a composition algebra.
A well-known theorem due to Hurwitz [34] states that R,
C, H and O are the only four normed division algebras that
are also unital and composition [4,19]. More specifically,
R is also totally ordered, commutative and associative, C is
just commutative and associative, H is only associative and,
finally, O is only alternative, as summarized in Table 1.
Since all four normed division algebras are vector spaces
over the field of reals R we are able to define a tensor product A ⊗ B of two normed division algebras, with a bilinear
product defined by
(a ⊗ b)(c ⊗ d) = ac ⊗ bd, (3)
where a, c ∈ A and b, d ∈ B. The resulting tensor products are well known tensor algebras called C⊗C Bicomplex,
C⊗H Biquaternions, H⊗H Quaterquaternions, C⊗O Bioctonions, H ⊗ O Quateroctonions and O ⊗ O Octooctonions.
By the definition of the product, it is clear that all algebras
involving the Octonions are not associative. Moreover, while
Bioctonions C⊗O is an alternative algebra, Quateroctonions
H ⊗ O and Octooctonions O ⊗ O are not alternative nor
power-associative. Every alternative algebra tensor a commutative algebra yields again to an alternative algebra, so
that with few additional efforts we can easily find all properties for triple tensor products listed in Table 2.
1.2 The Dixon algebra
TheDixon AlgebraTis theR-linear tensor product of the four
normed division algebras, i.e. R⊗C⊗H⊗O or equivalently
C ⊗ H ⊗ O, with linear product defined by
(z ⊗ q ⊗ w)

z ⊗ q ⊗ w

= zz ⊗ qq ⊗ ww
, (4)
with z,z ∈ C, q, q ∈ H and w, w ∈ O. From the previous
formula it is evident that T is unital with unit element 1 =
1 ⊗ 1 ⊗ 1. As a real vector space, the Dixon Algebra has an
R64 decomposition for which every element t is of the form
t = 
63
α=0
t
α z ⊗ q ⊗ w, (5)
123
Eur. Phys. J. C (2023) 83 :849 Page 3 of 24 849
Table 2 Commutativity, associativity, alternativity, flexibility and
power associativity of two and three tensor products of normed division
algebras R, C, H and O are shown. The split version of the algebras
obeys the same property of the division version
Algebra Comm Ass Alter Flex Pow. Ass
C ⊗ C Yes Yes Yes Yes Yes
C ⊗ H No Yes Yes Yes Yes
H ⊗ H No Yes Yes Yes Yes
C ⊗ O No No Yes Yes Yes
H ⊗ O No No No No No
O ⊗ O No No No No No
C ⊗ C ⊗ C Yes Yes Yes Yes Yes
C ⊗ C ⊗ H Yes Yes Yes Yes Yes
C ⊗ H ⊗ H No Yes Yes Yes Yes
H ⊗ H ⊗ H No Yes Yes Yes Yes
C ⊗ C ⊗ O No No Yes Yes Yes
C ⊗ H ⊗ O No No No No No
where tα ∈ R, and z, q,w are elements of a basis for C,
H, O respectively, i.e. z ∈ {1, I}, q ∈ {1,i, j, k} and w ∈
{1, e1, ..., e7} with
I 2 = i
2 = j
2 = k2 = e2
α =−1, (6)
[I ,i] = [I , j] = [I , k] = [I , eα] = 0, (7)
[eα,i] = [eα, j] = [eα, k] = 0, (8)
and the other rules of multiplication given in Fig. 1.
It is straightforward to see that every element in the set
D = {(Iq ± 1),(Ieα ± 1), (qeα ± 1) : q ∈ {i, j, k}},
(9)
is a zero divisor and therefore T is not a division algebra.
Moreover, the Dixon algebra is not commutative, neither
associative, nor alternative or flexible and, finally, not even
power-associative, i.e. in general x (xx) 	= (xx) x.
Nevertheless, it is possible to define a quadratic norm N
over T, starting from the decomposition in Eq. (5), i.e.
N (t) = 
63
α=0

t
α2 , (10)
with an associated polar form 
·, · given by the symmetric
bilinear form
2 
t1, t2 = N (t1 + t2) − N (t1) − N (t2). (11)
2 Dixon-Rosenfeld lines
The geometrical motivation for defining Dixon-Rosenfeld
lines as coset manifolds relies on the study of the octonionic planes explored by Tits, Freudenthal and Rosenfeld in
a series of seminal works [21,41,46,50] that led to a geometric interpretation of Lie algebras and to the construction of
the Tits-Freudenthal Magic Square. While Freudenthal interpreted the entries of the Magic Square as different forms of
automorphisms of the projective plane such as isometries,
collineations, homography etc., Rosenfeld thought of every
row of the magic square as the Lie algebra of the isometry groups of a “generalized” projective plane over a tensorial product of Hurwitz algebras [41] (see also [38] for a
recent systematic review). In fact, tensor products over Hurwitz algebras are not division algebras, which therefore do
not allow the definition of a projective plane in a strict sense.
Nevertheless, later works of Atsuyama proved the insight of
Rosenfeld to be correct and that it is possible to use these algebras to define projective planes in a “wider sense” [1,3,36]. A
similar analysis was then carried out for generalized projective lines making use the Tits-Freudenthal Magic Square of
order two instead of three, thus relating the resulting Lie algebras with isometries of generalized projective lines, instead
of planes (see [38], for more details).
2.1 Dixon lines as coset manifold
Coset manifolds arise from coset spaces over a Lie group G
given by an equivalence relation of the type
g ∼ g ⇐⇒ gh = g
, (12)
where g, g ∈ G and h ∈ H and H is a closed subgroup
of G. In this case, the coset space G/H, obtained from the
equivalence classes gH, inherits a manifold structure from
G and is therefore a manifold of dimension
dim (G/H) = dim (G) − dim (H). (13)
Moreover, G/H can be endowed with invariant metrics such
that all elements of the original group G are isometries of the
constructed metric [20,38]. More specifically, the structure
constants of the Lie algebra g of the Lie group G define
completely the metric and therefore all the metric-dependent
tensors, such as the curvature tensor, the Ricci tensor, etc.
Finally, the coset space G/H is a homogeneous manifold by
construction, i.e. the group G acts transitively, and itsisotropy
subgroup is precisely H, i.e. the group H is such that for any
given point p in the manifold hp = p. Therefore, for our
purposes in the definition of the Dixon-Rosenfeld lines, it
will be sufficient to define the isometry group and the isotropy
123
849 Page 4 of 24 Eur. Phys. J. C (2023) 83 :849
Fig. 1 Multiplication rule of
Octonions O (right),
Quaternions H (middle) and
Complex C (left)
group of the coset manifold to have them completely defined
in its topological and metrical descriptions.
2.2 Tits’ magic formula
We now proceed defining three Dixon projective lines as
three different coset spaces of real dimension 64 obtained
from three isometry algebras aI , aII and aIII making the
use of Tits’ magic formula [46] for n = 2, i.e.
L2 (A,B) = der(A) ⊕ der(J2 (B)) ⊕
A ⊗ J 
2 (B)

, (14)
where A,B are alternative algebras and J2 (B) is a Jordan
algebra over Hermitian two by two matrices.2 Brackets on
L2 (A,B) can be defined following notation in [6, sec. 3] for
which, given the an algebra A, we define
X = X − 1
2
Tr(X) 1, (15)
as the projection of an element of the algebra in the subspace
orthogonal to the identity denoted as 1. We then define J 
2 (B)
the algebra obtained by such elements with the product •
given by the projection back on the subspace orthogonal to
the identity of the Jordan product, i.e.
X • Y  = X · Y  − 2

X
, Y 

1, (16)
where as usual, we intended X ·Y = XY +YX and 
X, Y  = 1
2Tr(X · Y ) for every X, Y ∈ J2 (B). With this notation, the
vector space (14) is endowed with the following brackets [6]
1. The usual brackets on the Lie subalgebra der(A) ⊕
der(J2 (B)).
2. When a ∈ der(A) ⊕ der(J2 (B)) and A ∈ A ⊗ J 
2 (B)
then
[a, A] = a (A). (17)
2 After [6], when A = O (see case II below), the formula (14) has
der(A) replaced by so(A
).
3. When a ⊗ A, b ⊗ B ∈ A ⊗ J 
2 (B) then
[a ⊗ A, b ⊗ B] = 1
2 
A, B Da,b − 
a, b[L A, L B]
+
1
2 [a, b] ⊗ (A • B), (18)
where Lx and Rx are the left and right action on the
algebra and Dx,y is given by
Dx,y = 
Lx , Ly

+ 
Lx , Ry

+ 
Rx , Ry

. (19)
Applying now formula (19) to the Jordan algebra with left
and right Jordan product, the left and right products are the
same and
DX,Y = 3 [L X , RY ] . (20)
and
DX,Y (Z) = 3 [X, Z, Y ] = 3[[X, Y ], Z]. (21)
2.3 Three isometry groups
Tits’ formula is the most general formula compared to those
of Vinberg [50], Atsuyama [2], Santander and Herranz [45],
Barton and Sudbery [6], and Elduque [18] since it does not
require the use of two composition algebras, but only the use
of an alternative algebra and a Jordan algebra obtained from
another alternative algebra.
Next, we consider all tensor products of the form A ⊗
J2(B) with A andBalternative such that A⊗Bcorresponds to
the Dixon algebra C⊗H⊗O. Since H⊗O is not alternative,
the possible candidates can be a priori only related with the
following four different A and B, i.e.
I : A = (C ⊗ H), B = O, (22)
II : A = O, B = (C ⊗ H), (23)
III : A = (C ⊗ O), B = H, (24)
and, finally, A = H,B = (C ⊗ O). However the latter case,
i.e. A = H,B = (C ⊗ O), would need the existence of a
123
Eur. Phys. J. C (2023) 83 :849 Page 5 of 24 849
Table 3 Isometry and isotropy Lie algebras of the three Dixon-Rosenfeld lines. For TP1
II , the “minimal” enhancement (51) is considered
TP1
I TP1
II TP1
III
isom so9 ⊕ su2 ⊕ (9, 2 · 3 + 1) so7 ⊕ so6 ⊕ 3 · (7, 4) ⊕ (1, 1) g2 ⊕ so5 ⊕ (2 · 7 + 1, 5)
isot so8 ⊕ su2 ⊕ (1, 2 · 3 + 1) so7 ⊕ su2 ⊕ (7, 3 + 1) ⊕ (1, 5) g2 ⊕ su2 ⊕ (2 · 7 + 1, 1) ⊕ (1, 3)
Jordan algebra J2 (C ⊗ O) over bioctonions C ⊗ O, which
is not possible.3
We are therefore left with only three different possibilities,
i.e.
aI = L2 (C ⊗ H, O),
aII = L2 (O, C ⊗ H),
aIII = L2 (C ⊗ O, H).
(25)
We will now discuss how, due to the three possible cases
in Eq. (25), there exist three “homogeneous realizations”
of the Dixon-Rosenfeld projective line TP1, which will be
distinguished by the subscript I, II and III, respectively.
We start and observe that
der(C ⊗ H)  der(C) ⊕ der(H)  der(H)  su2, (26)
such that
C ⊗ H  (2 · 1) ⊗ (1 + 3) = 2 · (1 ⊕ 3) of su2, (27)
implying that the imaginary biquaternions are
(C ⊗ H)
  1 ⊕ 2 · 3 of su2. (28)
This can be understood by observing that
C  {1, I}
H  {1,i, j, k}
⎫
⎬
⎭
⇒ C ⊗ H 
⎧
⎨
⎩
1, I

1⊕1
,i, j, k   
3
, Ii, Ij, Ik    3
⎫
⎬
⎭ .
(29)
Note that der(C ⊗ H) is next-to-maximal into der(O)  g2,
because it can be obtained by a chain of two maximal (and
symmetric) embeddings,
g2 ⊃ su2 ⊕ su2 ⊃ su2,d ,
3 We excluded on purpose the cases where the involution on Hermitian
matrices does not involve whole blocks of imaginary units in the algebra,
giving rise to C ⊗ J2(O) and O ⊗ J2(C), for which the analogy with
Rosenfeld construction does not hold. Alternatively, one might consider
an involution given by the composition of the conjugation of C and the
conjugation of O, or also an involution flipping all imaginary units of
C ⊗ O; while the former yields to non-real diagonal elements of the
corresponding Hermitian 2 × 2 matrices over C ⊗ O, the latter has real
diagonal elements. However, we checked that in both cases the resulting
rank-2 Hermitian matrices do not form a Jordan algebra satisfying the
Jordan identity.
7 = (1, 3) + (2, 2) = 3 + 3 + 1,
14 = (3, 1) + (1, 3) + (4, 2) = 3 · 3 + 5, (30)
or equivalently by a chain of two maximal (one nonsymmetric and one symmetric) embeddings,
g2 ⊃ su3 ⊃ su2,P,
7 = 3 + 3 + 1 = 3 + 3 + 1,
14 = 3 + 3 + 8 = 3 · 3 + 5. (31)
In all cases, the Dixon algebraT will have the same covariant realization in terms of
der(T)  der(C ⊗ H) ⊕ der(O)  der(H) ⊕ der(O)
 su2 ⊕ g2, (32)
i.e.
T T

TP1
I

T

TP1
II 
T

TP1
III 
 2 · (3 + 1, 7 + 1) of su2 ⊕ g2, (33)
which can enjoy the following enhancements of (manifest)
covariance,
T  2 · (1 + 3, 7 + 1) of su2 ⊕ so7 (34)
 2 · (1 + 3, 8v) of su2 ⊕ so8. (35)
I. In the case A = C ⊗ H and B = O, Tits’ formula (14)
yields (cf.( 26))
aI = L2 (C ⊗ H, O) = isom
TP1
I

:= der(C ⊗ H) ⊕ der(J2(O)) ⊕ (C ⊗ H)
 ⊗ J 
2(O)
= su2 ⊕ so9 ⊕ (1 + 2 · 3, 9), (36)
because
der(J2(O)) = so9, (37)
J 
2(O)  9, (38)
The Lie algebra isom
TP1
I

has therefore dimension
3 + 36 + 63 = 102.
II. In the case A = O and B = C ⊗ H, after the treatment
given in Sec. 8 of [6], Tits’ formula (14) gets der(O)
replaced by so
O

, and thus one obtains
aII = L2 (O, C ⊗ H) = isom 
TP1
II 
123
849 Page 6 of 24 Eur. Phys. J. C (2023) 83 :849
:= so
O

⊕ der(J2(C ⊗ H)) ⊕ O ⊗ J 
2(C ⊗ H).
(39)
J2(C ⊗ H) is a rank-2 Jordan algebra, defined as the
algebra of 2×2 matrices over C⊗H (cf. (27) and (29))
which are Hermitian with respect to the involution ı
given by the composition of the conjugation of C and
of the conjugation of H:
ı :
⎧
⎨
⎩
I →−I;
i, j, k →−i, − j, −k;
Ii, Ij, Ik → Ii, Ij, Ik.
(40)
Interestingly, this implies that the diagonal elements of
the matrices of J2(C⊗H) are non-real, being of the form
d = d1 + Iid2 + Ijd3 + Ikd4, with d1, d2, d3, d4 ∈ R,
and4 (Ii)
2 = (Ij)
2 = (Ik)
2 = 1. Thus, with respect to
der(C ⊗ H)  su2 (26), J2(C ⊗ H) fit into the following representations:
J2(C⊗H) 
⎛
⎝
1 ⊕ 3 2 · (1 ⊕ 3)
∗ 1 ⊕ 3
⎞
⎠  4 ·(1 ⊕ 3) of su2,
(41)
yielding for the traceless part that
J 
2(C ⊗ H)  3 · (1 ⊕ 3) of su2. (42)
On the other hand, as proved in Appendix B, it holds
that
der(J2(C ⊗ H))  so6, (43)
and thus (41) and (42) respectively enjoy the following
enhancements5:
J2(C ⊗ H) 
⎛
⎝
44 ⊕ 4
∗ 4
⎞
⎠  4 · 4 of so6; (44)
J 
2(C ⊗ H)  3 · 4 of so6. (45)
Therefore, since
so
O

= so7 = g2 ⊕ 7; (46)
O  7 of so7 = 7 of g2, (47)
4 Despite this, such diagonal elements do not belong to Hs, because the
composite imaginary units Ii, Ij, Ik are not a basis for H
s.
5 (41) resp. (42) can be obtained from (44) resp. (45) by observing that
der(C ⊗ H)  su2 (26) is a diagonal subalgebra of der(J2(C ⊗ H)) 
so6 (43) obtained by the following chain of maximal and symmetric
embeddings: so6  su4 → so4  su2 ⊕ su2
d
→ su2.
formula (39) can be made explicit as follows:
aII = L2 (O, C ⊗ H) = isom 
TP1
II 
= so7 ⊕ so6 ⊕ 3 · (7, 4) (48)
= g2 ⊕ so6 ⊕ 3 · (7, 4) ⊕ (7, 1)
= g2 ⊕ so4 ⊕ 3 · (7, 2, 2) ⊕ (7, 1, 1) ⊕ (1, 3, 3)
= g2 ⊕ su2 ⊕ 3 · (7, 3) ⊕ 4 · (7, 1) ⊕ (1, 5) ⊕ 2
·(1, 3) ⊕ (1, 1). (49)
The last line (49) has a manifest(g2 ⊕ su2)-covariance,
which is the natural one for the Dixon algebra T (cf.
(33)), giving
TaII , (50)
because there is only one singlet (1, 1) in (49). See
Appendix C for a more exhaustive treatment of all su2’s
inside so6.
However, it is anticipated that T ∈ aII . Therefore, there
are two possibilities to resolve this issue. First, it was
asserted above that H corresponds to 1⊕3 of su2, which
led to T ∈ aI . However, C ⊗ H is known to allow for
three different representations of sl2,C [22]. If the spinor
representations were chosen instead, thenT ∈ aII . Second, one may claim that the 2 × 2 Freudenthal–Tits
formula does not apply to the case where A = O and
B = C⊗H. Freudenthal and Tits’ formula was designed
for 3×3, but the 2×2 case already has a precedent of the
formula depending on the algebras chosen, as A = O
leads to a difference from A = C or H in the 2 × 2
case. In this work, we merely claim that a non-simple
Lie algebra aII exists, but we do not fully determine its
precise structure.
Assuming that the Freudenthal–Tits formula does not
apply to The “minimal” enhancement of aII such that
it contains T with 1 ⊕ 3 of su2 amounts to adding a
(g2 ⊕ su2) -singlet generator:
aII −→ aII,enh. := aII ⊕ (1, 1) (51)
= g2 ⊕ su2 ⊕ 3 · (7, 3) ⊕ 4 · (7, 1) ⊕ (1, 5) ⊕ 2
·(1, 3) ⊕ 2 · (1, 1)
= g2 ⊕ su2 ⊕ (7, 3) ⊕ 2 · (7, 1) ⊕ (1, 5) ⊕ T.
(52)
Thanks to (34), the last line (52) enjoys the further symmetry enhancement
123
Eur. Phys. J. C (2023) 83 :849 Page 7 of 24 849
aII,enh. = so7 ⊕ su2 ⊕ (7, 3) ⊕ (7, 1) ⊕ (1, 5) ⊕ T.
(53)
Note however that a further symmetry enhancement to
so8 ⊕ su2 is not possible without breaking T itself.6 If
the Lie algebra aII should be enhanced, then aII,enh. ≡
isom
TP1
II
enh. given by (52) has dimension 21+15+
3 · 28 + 1 = 121. Alternatively, it is possible that aII
is 120-dimensional such that H ∈ T contains spinor
representations, such as 2 ⊕ 2 of der(H) = su2.
III. Finally, in the case A = C ⊗ O (non-associative) and
B = H, Tits’ formula (14) yields
aIII = L2 (C ⊗ O, H) = isom
TP1
III
:= der(C ⊗ O) ⊕ der(J2(H)) ⊕ (C ⊗ O)
 ⊗ J 
2(H)
= g2 ⊕ so5 ⊕ (2 · 7 + 1, 5), (54)
because
der(J2(H))  so5,
J 
2(H)  5, (55)
and
der(C ⊗ O)  der(O)  g2, (56)
(C ⊗ O)
  2 · 7 + 1. (57)
The Lie algebra isom
TP1
III
has dimension 14+10+
75 = 99.
2.4 Three Dixon lines
A Dixon-Rosenfeld projective line TP1 can be realized as
an homogeneous space of dimension dimRTP1 = dimRT =
64, whose corresponding Lie algebra generators Lie
TP1

relate to the isometry and isotropy Lie algebras as follows:
Lie 
TP1

 isom 
TP1

 isot 
TP1

, (58)
and whose tangent space T
TP1
 carries a isot
TP1

-
covariant realization of T itself.
I By iterated branchings of isom
TP1
I

given by (36), one
obtains
isom
TP1
I

 su2 ⊕ so8 ⊕ (1 ⊕ 2 · 3, 8v + 1) ⊕ (1, 8v)
= su2 ⊕ so7 ⊕ (2 · 3, 7+2 · 1) ⊕ 3 · (1, 7 + 1)
= su2 ⊕ g2 ⊕ (2 · 3, 7+2 · 1) ⊕ (1, 4 · 7+3 · 1)
6 A further (13)-generator would be needed in the r.h.s. of (51).
= su2 ⊕ g2 ⊕ (2 · 3, 7 + 1) ⊕ (2 · 3, 1) ⊕ (2 · 1, 7 + 1)
⊕ (1, 2 · 7 + 1) (59)
=: isot
TP1
I

⊕ c

TP1
I

, (60)
thus implying that
isot
TP1
I

:= su2 ⊕ g2 ⊕ (1 + 2 · 3, 1) ⊕ 2 · (1, 7)
= su2 ⊕ so7 ⊕ (1 + 2 · 3, 1) ⊕ (1, 7)
= su2 ⊕ so8 ⊕ (1 + 2 · 3, 1), (61)
c

TP1
I
  T
TP1
I
 (33)−(35)  2 · (1 + 3, 8v) of su2 ⊕ so8.
(62)
Therefore, one obtains the following (non-symmetric)
presentation of the Dixon projective line TP1
I as a homogeneous space:
TP1
I 
SO9 × SU2  (9, 1 + 2 · 3)
SO8 × SU2  (2 · (1, 3) + (1, 1)), (63)
with
dim 
TP1
I

= 64 = dimT. (64)
The coset (63) is not symmetric, because it can be
checked that

c

TP1
I

,c

TP1
I

 4 · (1 + 3, 8v) ⊗a (1 + 3, 8v)  isot
TP1
I

, (65)
where subscript “a” denotes anti-symmetrization of the
tensor product throughout.
II From (48) and (52), the “minimally” enhanced isom

TP1
II
enh. reads
isom 
TP1
II 
enh.
=: isot 
TP1
II 
⊕ c

TP1
II 
, (66)
with
isot 
TP1
II 
:= so7 ⊕ su2 ⊕ (7, 3) ⊕ (7, 1) ⊕ (1, 5),
(67)
c

TP1
II 
 T

TP1
II  (34)
 T

TP1
I

. (68)
Thence, one obtains the following (non-symmetric) presentation of the Dixon projective line TP1
II as a homogeneous space:
TP1
II 
SO7 × SO6  (3 · (7, 4) ⊕ (1, 1))
SO7 × SU2  ((7, 3 + 1) ⊕ (1, 5)), (69)
123
849 Page 8 of 24 Eur. Phys. J. C (2023) 83 :849
once again with
dim 
TP1
II 
= 64 = dimT. (70)
The coset (69) is not symmetric, because it can be
checked that

c

TP1
II 
,c

TP1
II 
 4 · (1 + 3, 7 + 1) ⊗a (1 + 3, 7 + 1)
 isot 
TP1
II 
. (71)
III By iterated branchings of isom
TP1
III
, given by (54),
one obtains
isom 
TP1
III 
= g2 ⊕ su2 ⊕ su2 ⊕ (1, 2, 2)
⊕ (2 · 7 + 1, 2, 2) ⊕ (2 · 7 + 1, 1, 1)
= g2 ⊕ su2,d ⊕ 2 · (1, 3) ⊕ (1, 1) ⊕ (2 · 7 + 1, 3)
⊕2 · (2 · 7 + 1, 1)
: isot 
TP1
III 
⊕ c

TP1
III 
, (72)
thus implying that
isot 
TP1
III 
: g2 ⊕ su2 ⊕ (2 · 7 + 1, 1) ⊕ (1, 3),
(73)
c

TP1
III 
 T

TP1
III  (33),(68)
 T

TP1
I

,
(74)
and therefore leading to the following (non-symmetric)
presentation of the Dixon projective line TP1
III as a
homogeneous space:
TP1
III 
G2 × SO5  (2 · 7 + 1, 5)
G2 × SU2  ((2 · 7 + 1, 1) + (1, 3)), (75)
once again with
dim 
TP1
III 
= 64 = dimT. (76)
The coset (75) is not symmetric, because it can be
checked that

c

TP1
III 
,c

TP1
III 
 4 · (7 + 1, 3 + 1) ⊗a (7 + 1, 3 + 1)
 isot 
TP1
III 
. (77)
Remark The above analysis yields the following isometry
algebras:
isom 
TP1
I

dimR=102
 g2 ⊕ su2 ⊕ 2 · (7, 3) ⊕ 4 · (1, 3)
⊕4 · (7, 1) ⊕ 3 · (1, 1), (78)
isom 
TP1
II 
enh. dimR=121
 g2 ⊕ su2 ⊕ 3 · (7, 3) ⊕ 2 · (1, 3)
⊕4 · (7, 1) ⊕ 2 · (1, 1) ⊕ (1, 5), (79)
isom 
TP1
III 
dimR=99
= g2 ⊕ su2 ⊕ 2 · (7, 3) ⊕ 3 · (1, 3)
⊕4 · (7, 1) ⊕ 3 · (1, 1), (80)
as well as the following isotropy algebras:
isot 
TP1
I

dimR=38
 g2 ⊕ su2 ⊕ 2 · (1, 3) ⊕ 2 · (7, 1) ⊕ (1, 1),
(81)
isot 
TP1
II 
dimR=57
 g2 ⊕ su2 ⊕ (7, 3) ⊕ 2 · (7, 1) ⊕ (1, 5),
(82)
isot 
TP1
III 
dimR=35
= g2 ⊕ su2 ⊕ (1, 3) ⊕ 2 · (7, 1) ⊕ (1, 1),
(83)
which all imply the same coset Lie algebra locally on the tangent space, providing a manifestly (g2 ⊕ su2)-covariant (or,
equivalently, (so7 ⊕ su2)-covariant) realization of the Dixon
algebra T, as given by (33) and (34):
c

TP1
I

 c

TP1
I

 c

TP1
I

 (7 + 1, 2 · 3 + 2 · 1),
(84)

T
TP1
I

 T
TP1
I

 T
TP1
I

 (7 + 1, 2 · 3 + 2 · 1).
(85)
Thus, the three Dixon-Rosenfeld projective lines TP1
I , TP1
II
and TP1
III have slightly different isometry and isotropy Lie
algebras; from the formulæ above, it follows that
isom 
TP1
I

 isom 
TP1
III 
⊕ (1, 3); (86)
isom 
TP1
II 
enh.
 isom 
TP1
III 
; (87)
isom 
TP1
II 
enh.
∩ isom 
TP1
III 
 g2 ⊕ su2 ⊕ 2 · (7, 3) ⊕ 2 · (1, 3)
⊕4 · (7, 1) ⊕ 2 · (1, 1), (88)
and
isot
TP1
I

 isot
TP1
III
⊕ (1, 3); (89)
isot
TP1
II
enh.  isot
TP1
III
; (90)
isot
TP1
II
enh. ∩ isot
TP1
III
 g2 ⊕ su2 ⊕ 2 · (7, 1).
(91)
123
Eur. Phys. J. C (2023) 83 :849 Page 9 of 24 849
However, the set of generators of the isometry Lie group
whose non-linear realization gives rise to the Dixon-Rosenfeld
projective line is the same for TP1
I , TP1
II and TP1
III ; since
such a set of generators also provide a local realization of the
tangent space, one can conclude that TP1
I , TP1
II and TP1
III
are locally isomorphic as homogeneous (non-symmetric)
spaces.
3 Relationship with octonionic Rosenfeld lines
It is interesting to point out the relationship between the
Dixon-Rosenfeld lines and the other octonionic Rosenfeld
lines, whose definition can be found in from an historical
point of view in [42,43] and in a more rigorous definition in
[38]. Let us just recall here the homogeneous space realization of Rosenfeld lines over A ⊗ O, with A = R, C, H, O
(see [11,12,38,42,43]), i.e. for the octonionic projective line
(R ⊗ O) P1, the bioctonionic Rosenfeld line (C ⊗ O) P1,
the quateroctonionic Rosenfeld line(H ⊗ O) P1 and, finally,
for the octooctonionic Rosenfeld line (O ⊗ O) P1:
(R ⊗ O) P1 = SO9
SO8
 S8,
(C ⊗ O) P1 = SO10 × U1
SO8 × U1 × U1

SO10
SO8 × U1
,
(H ⊗ O) P1 = SO12 × Sp2
SO8 × SU2 × SU2 × Sp2

SO12
SO8 × SU2 × SU2
,
(O ⊗ O) P1 = SO16
SO8 × SO8
,
from which it consistently follows that
T
OP1

 8v of so8
 7 + 1 of so7
 7 + 1 of g2,
(92)
T

(C ⊗ O) P1

 8v,+ ⊕ 8v,− of so8 ⊕ u1
 2 · (7 + 1) of so7 (93)
 2 · (7 + 1) of g2,
T

(H ⊗ O) P1

 (8v, 2, 2) of so8 ⊕ su2 ⊕ su2
 (8v, 3 + 1) of so8 ⊕ su2,d (94)
 (7 + 1, 3 + 1) of g2 ⊕ su2,
T
(O ⊗ O) P1

 (8v, 8v) of so8 ⊕ so8
 (7 + 1, 7 + 1) of so7 ⊕ so7
 (7 + 1, 7 + 1) of g2 ⊕ g2.
(95)
which illustrates how the tangent spaces of octonionic projective lines generally carry an enhancement of the symmetry
with respect to the Lie algebra der(A ⊗ O)  der(A) ⊕ g2.
Geometrically, the octonionic projective lines(A ⊗ O) P1
can be regarded as A ⊗ O together with a point at infinity,
and thus as a 8dimRA-sphere, namely as a maximal totally
geodesic sphere in the corresponding octonionic Rosenfeld
projective plane (A ⊗ O) P2 [43]. In the case A = R, such
a “spherical characterization” of octonionic projective lines
is well known, whereas for the other cases (the “genuinely
Rosenfeld” ones) it is less trivial (see e.g. [40]).
We can now study the relations among the DixonRosenfeld lines discussed above and the octonionic Rosenfeld lines. Of course,
dim 
(O ⊗ O) P1

= dim 
TP1
I

= dim 
TP1
II 
= dim 
TP1
III 
= 64. (96)
By recalling (33) and considering the (g2 ⊕ g2)-covariant
representation of the tensor algebra
O ⊗ O  (7 + 1, 7 + 1) of g2 ⊕ g2
der(O)⊕der(O)
, (97)
one observes that, when restricting the first (or, equivalently,
the second) g2 to a su2 subalgebra defined by (30) (or, equivalently, by (31)), the irrepr. 7 of g2 breaks into 2 · 3 + 1 of
su2, and therefore it holds that
O ⊗ O  (7 + 1, 7 + 1)
g2⊕g2der(O)⊕der(O)
g2→su2
 2 · (3 + 1, 7 + 1) su2⊕g2der(C⊗H)⊕der(O)
(33)
 T. (98)
In other words, as resulting from the treatment below, O⊗O
and T are isomorphic as vector spaces (but not as algebras),
with der(O ⊗ O)  der(T): thus, octo-octonions have a
larger derivation algebra than the Dixon algebra, with an
enhancement/restriction expressed by (30) or, equivalently,
by (31).
I From (36) and (61), one respectively obtains
isom 
(O ⊗ O) P1

 so16 = so9 ⊕ so7 ⊕ (9, 7)
= so9 ⊕ g2 ⊕ (9, 7) ⊕ (1, 7)
= (30) or (31) ... = so9 ⊕ su2 ⊕ (9, 1 + 2 · 3)
⊕ (1,2 · 3 + 1) ⊕ 2 · (1, 3) ⊕ (1, 5)
= so8 ⊕ su2 ⊕ (8v + 1, 1 + 2 · 3) ⊕ (1,2 · 3 + 1)
⊕2 · (1, 3) ⊕ (1, 5) ⊕ (8v, 1)
= so7 ⊕ su2 ⊕ (7 + 2 · 1, 1 + 2 · 3) ⊕ (1,2 · 3 + 1)
⊕2 · (1, 3) ⊕ (1, 5) ⊕ (2 · 7 + 1, 1)
= so7 ⊕ su2 ⊕ 2 · (7, 3) ⊕ 8 · (1, 3)
123
849 Page 10 of 24 Eur. Phys. J. C (2023) 83 :849
⊕3 · (7, 1) ⊕ 4 · (1, 1) ⊕ (1, 5)
 isom 
TP1
I

⊕ 4 · (1, 3) ⊕ (1, 1) ⊕ (1, 5), (99)
and
isot
(O ⊗ O) P1
 so8 ⊕ so8 = so8 ⊕ so7 ⊕ (1, 7)
= so8 ⊕ g2 ⊕ 2 · (1, 7)
= (30) or (31) ... = so8 ⊕ su2 ⊕ 2 · (1, 1 + 2 · 3)
⊕2 · (1, 3) ⊕ (1, 5)
= so7 ⊕ su2 ⊕ 2 · (1, 1) ⊕ 6 · (1, 3) ⊕ (1, 5) ⊕ (7, 1)
 isot
TP1
I

⊕ 4 · (1, 3) ⊕ (1, 1) ⊕ (1, 5). (100)
Thus, it holds that
isom 
TP1
I

 isom 
(O ⊗ O) P1

, (101)
isot 
TP1
I

 isot 
(O ⊗ O) P1

, (102)
and
c

(O ⊗ O) P1

: isom 
(O ⊗ O) P1

isot 
(O ⊗ O) P1

=

isom 
TP1
I

⊕ (5 + 4 · 3 + 1, 1)



isot 
TP1
I

⊕ (5 + 4 · 3 + 1, 1)

 isom 
TP1
I

 isot 
TP1
I

: c

TP1
I

. (103)
II Analogously, from (53) and (67), one respectively obtains
isom 
(O ⊗ O) P1

 isom 
TP1
II 
enh.
; (104)
isom 
(O ⊗ O) P1

∩ isom 
TP1
II 
enh.
 so7 ⊕ su2 ⊕ 2 · (7, 3) ⊕ 2 · (1, 3)
⊕3 · (7, 1) ⊕ 2 · (1, 1) ⊕ (1, 5), (105)
and
isot 
(O ⊗ O) P1

 isot 
TP1
II 
; (106)
isot 
(O ⊗ O) P1

∩ isot 
TP1
II 
 so7 ⊕ su2 ⊕ (7, 1) ⊕ (1, 5). (107)
However,
c

(O ⊗ O) P1

: isom 
(O ⊗ O) P1

isot 
(O ⊗ O) P1

 isom 
TP1
II 
enh.
 isot 
TP1
II 
: c

TP1
II 
. (108)
III Again, from (54) and (73), one respectively obtains
isom 
(O ⊗ O) P1

 isom 
TP1
III 
⊕ 5 · (1, 3) ⊕ 2 · (7, 1)
⊕ (1, 1) ⊕ (1, 5), (109)
and
isot 
(O ⊗ O) P1

= so7 ⊕ su2 ⊕ 2 · (1, 1)
⊕6 · (1, 3) ⊕ (1, 5) ⊕ (7, 1)
 isot 
TP1
III 
⊕ 5 · (1, 3) ⊕ 2 · (7, 1)
⊕ (1, 1) ⊕ (1, 5). (110)
Thus, it holds that
isom 
TP1
III 
 isom 
(O ⊗ O) P1

, (111)
isot 
TP1
III 
 isot 
(O ⊗ O) P1

, (112)
and
c

(O ⊗ O) P1

: isom 
(O ⊗ O) P1

 isot 
(O ⊗ O) P1

=

isom 
TP1
III 
⊕ 5 · (1, 3) ⊕ 2 · (7, 1) ⊕ (1, 1) ⊕ (1, 5)



isot 
TP1
I

⊕ 5 · (1, 3) ⊕ 2 · (7, 1) ⊕ (1, 1) ⊕ (1, 5)

 isom 
TP1
III 
 isot 
TP1
III 
: c

TP1
III 
. (113)
In other words, the Dixon-Rosenfeld projective lines TP1
I
and TP1
III have the isometry resp. isotropy Lie algebra
strictly contained in the isometry resp. isotropy Lie algebra of
the octo-octonionic projective line (O ⊗ O) P1, whereas the
Dixon-Rosenfeld projective line TP1
II does not contain nor
is contained into (O ⊗ O) P1. Nonetheless, as pointed out
above, the set of generators of the isometry Lie group whose
non-linear realization gives rise to the Dixon-Rosenfeld projective line is the same for TP1
I , TP1
II and TP1
III ; thus, one
can conclude that all such spaces are locally isomorphic as
homogeneous spaces:
T

TP1
I

 T

TP1
II 
 T

TP1
III 
 T

(O ⊗ O) P1

.
(114)
It is interesting to remark that this holds notwithstanding
the fact that, while the three Dixon-Rosenfeld projective
123
Eur. Phys. J. C (2023) 83 :849 Page 11 of 24 849
lines have non-symmetric presentations, the octo-octonionic
Rosenfeld projective line is a symmetric space.
4 Projective lines over C ⊗ H via C ⊗ J2(H)
4.1 Generalized minimal left ideals of C ⊗ H
In pursuing the Standard Model physics of C ⊗ H ⊗ O,
Furey started by considering generalized minimal left ideals
of C⊗H and demonstrated how scalar, chiral spinors, vector,
and 2-form representations of the Lorentz spacetime group
may be identified [22]. Given some algebra g, a (generalized)
minimal ideal i ⊂ g is a subalgebra where m(a, v) ∈ i for
all a ∈ g and v ∈ i with m as a (generalized) multiplication.
The generalized minimal left ideal that Furey considered for
spinors from g = C ⊗ H is
m1(a, v) = v = avP + a∗vP∗ (115)
where P = (1+Ik)/2 such that P∗ = (1−Ik)/2 are projectors satisfying P2 = P, P∗2 = P∗, and PP∗ = P∗P = 0.
The 4-vectors (1-forms) were found as generalized minimal
ideals via the the following generalized multiplication,
m2(a, v) = v = ava†, (116)
where a† =ˆa∗ is used just for this subsection when a ∈
C ⊗ H, withˆ and ∗ denoting the quaternionic and complex
conjugate, respectively. The symbol † is used throughout as
a Hermitian conjugate of the algebra, but the explicit mathematical operation will differ depending on the algebra under
consideration. The scalars and field strength (2-forms) were
found as generalized minimal ideals via the generalized multiplication below,
m3(a, v) = v = avaˆ. (117)
Focusing on the spinors, a Dirac spinor ψD as an element
of C ⊗ H is decomposed into left- and right-chiral (Weyl)
spinors ψL and ψR as minimal left ideals with respect to
Eq. (115),
ψL = v1 = (c1 + c3 j) P
= 1
2
c1,1 + c1,2 I

−
c3,2 − c3,1 I

i
+
c3,1 + c3,2 I

j −
c1,2 − c1,1 I

k

,
ψR = v2 = (c2 − c4 j) P∗
= 1
2
c2,1 + c2,2 I

−
c4,2 − c4,1 I

i
−
c4,1 + c4,2 I

j +
c2,2 − c2,1 I

k

, (118)
where ci for i = 1,... 4 are complex coefficients ci = ci,1 +
ci,2 I. Since C ⊗ H is associative, it is straightforward to
verify that ψL P = ψL ,ψR P∗ = ψR, and ψL P∗ = ψR P =
0. Additionally, the Lorentz transformations can be found
as the exponentiation of linear combinations of vectors and
bivectors of Cl(3).
The basis of minimal ideals is less clear with C ⊗ H
and improved with reference to another basis spanned by

P, P∗, jP, jˆP∗, IP, IP∗, IjP, I jˆP∗
. To provide a dictionary of various representations used by Furey for the
spinor minimal ideal bases [22–24], consider
P = [↑ L] = | ↑
↑ | = ↑↑ = 1 + Ik
2 ,
P∗ = [↓ R] = | ↓
↓ | = ↓↓ = 1 − Ik
2 ,
jP = [↓ L] = | ↓
↑ | = ↓↑ = j + Ii
2 = α,
jˆP∗ =− jP∗ = [↑ R] = | ↑
↓ | = ↑↓ = − j + Ii
2 = α†.
(119)
We found it convenient to confirm that ψL and ψR are minimal left ideals in Mathematica when converting to the basis
above (along with the four elements multiplied by I ). The
following anti-commutation relations can be found,

α, α†

= 1,
{α, α}= 0, 
α†,α†

= 0. (120)
Note that Ii and Ij act as bases of Cl(2).
4.2 Generalized minimal left ideals of C ⊗ J2(H)
To build up to projective lines of C ⊗ H ⊗ O, the physics
of spinors for C ⊗ H are uplifted to C ⊗ J2(H). The C ⊗ H
spinors are also embedded into C ⊗ J2(H) by placing ψD
in the upper-right component and adding by its quaternionic
Hermitian conjugate to obtain an element of C ⊗ J2(H),
ψD → J (ψD) ≡
0 ψD
00
+
0 ψD
00 †
=
 0 ψD
ψˆ D 0

.
(121)
Note that here † denotes matrix transpose and quaternionic
conjugation.
This brings in a complication for generalizing P, as 2 × 2
matrices admit two projectors as idempotents, yet C⊗ J2(H)
does not contain P = (1 + Ik)/2 on any diagonal elements.
The action of C⊗H must occur on the off-diagonals. Despite
not giving projectors, the bases are embedded as follows
P → JP ≡ J (P) =
 0 P
Pˆ 0

= 1
2
 01 + Ik
1 − Ik 0

,
123
849 Page 12 of 24 Eur. Phys. J. C (2023) 83 :849
P∗ → JP∗ ≡ J

P∗
=
 0 P∗
P† 0

= 1
2
 01 − Ik
1 + Ik 0

,
jP → JjP ≡ J (jP) =
 0 jP
− jP 0

= 1
2
 0 j + Ii
− j − Ii 0

,
jˆP∗ → JjˆP∗ ≡ J

jˆP∗
=
 0 jˆP∗
jP∗ 0

= 1
2
 0 − j + Ii
j − Ii 0

.
(122)
A new generalized multiplication was identified for
spinors as elements of C ⊗ J2(H) by taking the Jordan product with two matrices from the right to replace P and P∗ in
Eq. (115),
m4(a, v) = 2

((A ◦ v) ◦ JP∗ ) ◦ JP −
(A ◦ v) ◦ JjˆP∗

◦ JjP
+ ((A ◦ v) ◦ JP ) ◦ JP∗ −
(A ◦ v) ◦ JjP
◦ Jjˆ∗

.
(123)
where a ∈ C ⊗ J2(H) and a ◦ b = (ab + ba)/2 is the
Jordan product. We verified in Mathematica that m4(a, v)
gives spinorial ideals for arbitrary a ∈ C ⊗ J2(H). Since
C ⊗ J2(H) is larger than the piece of C ⊗ H embedded in
C⊗ J2(H), the existence of such a generalized ideal may hold
for the entire algebra constructed from the Dixon-Rosenfeld
line via the Freudenthal–Tits construction.
For Hermitian and anti-Hermitian vectors, the following
generalized multiplication rule is found,
m5(a, v) = (a ◦ v) ◦ˆa∗ + a ◦

v ◦ˆa∗
, (124)
where m5 is identified as a Jordan anti-associator. If a is
chosen to be a purely off-diagonal element of C ⊗ J2(H),
then m5 leads to an element of i for v as a Hermitian or antiHermitian vector. If a is chosen as an arbitrary element of
C ⊗ J2(H), then the Hermitian vector uplifted to C ⊗ J2(H)
develops a purely real diagonal term, while the antiHermitian
vector uplifted develops a purely imaginary diagonal term. It
is also anticipated that diagonals of C ⊗ J2(H) not found in
C ⊗ H should be purely bosonic, which motivates a higherdimensional Hermitian and anti-Hermitian vector to be found
as ideals of C ⊗ J2(H).
For scalars and two-forms, the following generalized multiplication rule is found with a Jordan anti-associator and
slightly different conjugation,
m6(a, v) = (a ◦ v) ◦ˆa + a ◦ (v ◦ˆa). (125)
It turns out that the 2-form uplifted to C⊗ J2(H)is a minimal
ideal, while the scalar uplifted must be generalized to include
a complex diagonal.
For concreteness, the left- and right-chiral spinors embedded in C ⊗ J2(H) as minimal ideals of m4 in Eq. (123) are
JψL =
 0 (c1 + c3 j) P
c1P∗ − c3P 0

JψR =
 0 (c2 − c4 j) P∗
c2P + c4P∗ 0

. (126)
The vectors hμ and pseudo-vectors gμ for μ = 0, 1, 2, 3
represented as elements of C ⊗ H to be used with Eq. (124)
are generalized to the following minimal ideals of C⊗ J2(H)
with diagonal components
Jh =
 h4 h0 I + h1i + h2 j + h3k
h0 I − h1i − h2 j − h3kh5

,
Jg =
 g4 Ig0 + g1iI + g2 jI + g3kI
g0 − g1iI − g2 jI − g3kI g5 I

,
(127)
where h4, h5, g4, and g5 are scalar degrees of freedom found
on the diagonals of the minimal ideals that extend the 4-
vector and 4-pseudo-vector. The scalars φ and 2-forms F
embedded in C⊗ J2(H) with Eq. (125) are found as minimal
ideals when a complex diagonal is added to the scalars
Jφ =
φ3 + φ4 I φ1 + φ2 I
φ1 − φ2 I φ5 + φ6 I

,
JF =
 0 JF,12
JF,21 0

,
JF,12 = F32i + F13 j + F21k + F01iI + F02 jI + F03kI,
JF,21 =−F32i − F13 j − F21k − F01iI − F02 jI − F03kI.
(128)
One may anticipate that the vector, spinor, and conjugate
spinor representations can be embedded in the three independent off-diagonal components of C ⊗ J3(H), but this is
left for future work.
5 Projective lines over C ⊗ O via C ⊗ J2(O)
5.1 Minimal left ideals of Cl(6) via chain algebra C ⊗ ←−
O
To establish our conventions for octonions, we review the
complexification of the octonionic chain algebra applied
to raising and lowering operators for SU(3)c × U(1)em
fermionic charge states [22,24]. ForC⊗O, we use I and ei for
i = 1,..., 7 as the imaginary units. To convert from Furey’s
octonionic basis to ours, take {e1, e2, e3, e4, e5, e6, e7} →
{e2, e3, e6, e1, e5, e7, −e4}. A system of ladder operators
was constructed from the complexification of the octonionic
chain algebra C ⊗ ←−
O ∼= Cl(6), which allows contact with
SU(3)c × U(1)em [25]. Due to the nonassociative nature of
the octonions, the following association of multiplication is
always assumed, where an arbitrary element f ∈ C⊗O must
be considered,

αi,αj

:= 
αi,αj
 f = αi

αj f

+ αj (αi f ). (129)
123
Eur. Phys. J. C (2023) 83 :849 Page 13 of 24 849
If a∗ refers to complex conjugation and a˜ refers to octonionic
conjugation, denote a† =˜a∗ as the Hermitian conjugate only
when acting on a ∈ C ⊗ O.
Our basis of raising and lowering operators is chosen as
α1 = q1 = 1
2 (−e5 + Ie1),α†
1 =−q∗
1 = 1
2 (e5 + Ie1),
α2 = q2 = 1
2 (−e6 + Ie2),α†
2 =−q∗
2 = 1
2 (e6 + Ie2),
α3 = q3 = 1
2 (−e7 + Ie3),α†
3 =−q∗
3 = 1
2 (e7 + Ie3).
(130)
With this basis, we explicitly confirmed in Mathematica that
the following relations hold,

αi,α†
j

f = δij f,

αi,αj
 f = 0, 
α†
i ,α†
j

f = 0 (131)
It was also confirmed that 
α∗
i , α˜ j
 = δij . For later convenience, a leptonic sector of operators is also introduced as
α0 = Il∗ = 1
2 (−e4 + I), α˜ 0 = Il = 1
2 (e4 + I).
(132)
Due to the non-associativity of octonions, acting from the
left once does not span all of the possible transformations,
which motivates nested multiplication. This naturally motivates C ⊗ ←−
O as the octonionic chain algebra corresponding to Cl(6). This chooses −e4 as a pseudoscalar, such that
the k-vector decomposition of Cl(6) is spanned by 1-vectors
{Ie2, Ie3, Ie6, Ie1, Ie5, Ie7}.
Next, a nilpotent object ω = α1α2α3 is introduced, where
the parentheses of the chain algebra mentioned above is
assumed below. The Hermitian conjugate is ω† = α†
3α†
2α†
1.
The state vc = ωω† is considered roughly as a vacuum
state (perhaps renormalized with weak isospin up), since
αiωω† = 0. Fermionic charge states of isospin up are identified as minimal left ideals via
Su ≡ νωω† + d¯rα†
1ωω† + d¯gα†
2ωω† + d¯bα†
3ωω†
+ urα†
3α†
2ωω† + ugα†
1α†
3ωω† + ubα†
2α†
1ωω†
+¯eα†
3α†
2α†
1ωω†, (133)
where ν, d¯i
, ui
, and e¯ are complex coefficients. The weak
isospin down states are found by building off of v∗
c = ω†ω,
giving
Sd ≡¯νω†ω − drα1ω†ω − dgα2ω†ω − dbα3ω†ω
+¯urα3α2ω†ω +¯ugα1α3ω†ω +¯ubα2α1ω†ω
+ eα1α2α3ω†ω. (134)
These algebraic operators represent charge states associated
with one generation of the Standard Model with reference to
SU(3)c × U(1)em.
A notion of Pauli’s exclusion principle is found, since the
following relations hold,
ωω†ωω† = ωω†,
α†
i ωω†ωω† = α†
i ωω†
α†
i ωω†α†
i ωω† = α†
i α†
jωω†α†
i α†
jωω†
= α†
3α†
2α†
1ωω†α†
3α†
2α†
1ωω† = 0. (135)
The above equations imply that it is impossible to create two
identical fermionic states.
As implied, the three raising/lowering operators are associated with three color charges. Furey also demonstrated that
the electric charge is associated with the mean of the number operators Ni = α†
i αi [25]. To obtain spinors associated with these charge configurations, Furey advocates for
(C ⊗ H) ⊗C (C ⊗ O) = C ⊗ H ⊗ O. Before reviewing
this procedure, we first generalize the results of C ⊗ O to
C ⊗ J2(O).
5.2 Uplift of Cl(6) in C ⊗ ←−−− J2(O)
Next, the analogous raising and lowering operators associated with one generation of the Standard Model are constructed with elements of C ⊗ ←−−− J2(O). Our guiding principle is to take elements of C ⊗ O, place them on the upper
off-diagonal component of C ⊗ ←−−− J2(O), and add the Hermitian octonionic conjugate. We seek a new generalized multiplication that implements the same particle dynamics as
C ⊗ ←−
O . For concreteness, consider J f as an arbitrary element of C ⊗ J2(O),
J f =
 f8 f
˜ff9

=
!
f8 f0 + "7
i=1ei fi
f0 − "7
i=1ei fi f9
#
,
(136)
where fi = fi,0 + Ifi,1 for i = 0, 1,..., 9.
The Jordan product is utilized to restore elements of
C ⊗ J2(O). However, this conflicts with left multiplication
utilized in the chain algebra C ⊗←−
O . The natural multiplication for C⊗←−−− J2(O) used throughout uses a nested commutator
of Jordan products,
m7

J1, J2, J f

≡ J1 ◦

J2 ◦ J f

− J2 ◦

J1 ◦ J f

, (137)
where J1, J2 ∈ C⊗ J2(O) as arbitrary elements. Rather than
having a single element of C ⊗ J2(O) to implement αi and
123
849 Page 14 of 24 Eur. Phys. J. C (2023) 83 :849
α†
j , the multiplication above is utilized. The following C⊗O
variables are first uplifted to elements of C ⊗ J2(O),
Jα0 ≡
 0 α0
α˜ 0 0

= 1
2
 0 −e4 + I
e4 + I 0

,
Jα1 ≡
 0 α1
α˜ 1 0

= 1
2
 0 −e5 + e1 I
e5 − e1 I 0

,
Jα2 ≡
 0 α2
α˜ 2 0

= 1
2
 0 −e6 + e2 I
e6 − e2 I 0

,
Jα3 ≡
 0 α3
α˜ 3 0

= 1
2
 0 −e7 + e3 I
e7 − e3 I 0

,
Jα˜0 ≡
 0 α˜0
α0 0

= 1
2
 0 e4 + I
−e4 + I 0

,
Jα†
1
≡
!
0 α†
1
α˜
†
1 0
#
= 1
2
 0 e5 + e1 I
−e5 − e1 I 0

,
Jα†
2
≡
!
0 α†
2
α˜
†
2 0
#
= 1
2
 0 e6 + e2 I
−e6 − e2 I 0

,
Jα†
3
≡
!
0 α†
3
α˜
†
3 0
#
= 1
2
 0 e7 + e3 I
−e7 − e3 I 0

, (138)
where α0 =−e4 + I was introduced for later convenience.
We also introduce JIαi = IJαi as a shorthand.
These matrices allow for the following nested multiplications to mimic the action of αi and α†
j ,
mα1

J f

= 2

m7

JIα˜0 , Jα1 , J f

+ m7

JIα†
2
, Jα†
3
, J f
 ,
mα2

J f

= 2

m7

JIα˜0 , Jα2 , J f

+ m7

JIα†
3
, Jα†
1
, J f
 ,
mα3

J f

= 2

m7

JIα˜0 , Jα3 , J f

+ m7

JIα†
1
, Jα†
2
, J f
 ,
mα†
1

J f

= 2

m7

JIα0 , Jα†
1
, J f

+ m7

JIα2 , Jα3 , J f

,
mα†
2

J f

= 2

m7

JIα0 , Jα†
2
, J f

+ m7

JIα3 , Jα1 , J f

,
mα†
3

J f

= 2

m7

JIα0 , Jα†
3
, J f

+ m7

JIα1 , Jα2 , J f

.
(139)
The following anticommutation relations were explicitly verified,
$
mαi , mα†
j
%
J f ≡ mαi

mα†
j

J f


+ mα†
j

mαi

J f
 = δij J off
f ,

mαi , mαj

J f ≡ mαi

mαj

J f
 + mαj

mαi

J f
 = 0, $
mα†
i
, mα†
j
%
J f ≡ mα†
i

mα†
j

J f


+ mα†
j

mα†
i

J f

= 0,
(140)
where J off
f contains only the off-diagonal components of J f .
This suffices to generalize the fermionic degrees of freedom
from C ⊗ O since they are uplifted to the off-diagonals of
C ⊗ J2(O).
As an abuse of notation, mαi mαj is shorthand for mαi
mαj

J f
. The nilpotent operator of C ⊗←−−− J2(O) is given by
mω,
mω = mα1mα2mα3 , mω† = mα†
3
mα†
2
mα†
1
(141)
One may verify that mωmω = mω†mω† = 0, while mωmω†
acts on J f to give a generalized minimal ideal of C ⊗←−−− J2(O),
mωmω† J f =
! 0 ωω† f

ωω† f
∗† 0
#
= 1
2
⎛
⎜
⎜
⎝
0 f0 (1 − e4 I)
+ f4 (e4 + I)
f0 (1 + e4 I)
+ f4 (−e4 + I) 0
⎞
⎟
⎟
⎠ , (142)
where f is the upper-right component of J f and
ωω† f
∗†
is a shorthand for the octonionic conjugate. This allows for
the assignment of a neutrino “vacuum” state, which allows
for the following assignments of particles,
mν = mωmω† ,
md¯r = mα†
1
mωmω† , md¯g = mα†
2
mωmω† ,
md¯b = mα†
3
mωmω†
mur = mα†
3
mα†
2
mωmω† , mug = mα†
1
mα†
3
mωmω† ,
mub = mα†
2
mα†
1
mωmω† ,
me¯ = mα†
3
mα†
2
mα†
1
mωmω† , (143)
and
mν¯ = mω†mω,
mdr =−mα1mω†mω, mdg =−mα2mω†mω,
mdb =−mα3mω†mωmu¯r = mα3mα2mω†mω,
mu¯g = mα1mα3mω†mω, mu¯b = mα2mα1mω†mω,
me = mα3mα2mα1mω†mω. (144)
In summary, the collection of weak-isospin up and down
states are
mu

ν, d¯r, d¯g, d¯b, ur, ug, ub, e¯

= νmν + d¯rmd¯r + d¯gmd¯g + d¯bmd¯b
+urmur + ugmug + ubmub +¯eme¯,
md

ν,¯ dr, dg, db, u¯
r, u¯ g, u¯
b, e

=¯νmν¯ + drmdr + dgmdg + dbmdb
+¯urmu¯r +¯ugmu¯g +¯ubmu¯b + eme, (145)
where ν, d¯r, etc. are complex coefficients.
123
Eur. Phys. J. C (2023) 83 :849 Page 15 of 24 849
6 Projective lines over C ⊗ H ⊗ O
6.1 One generation from C ⊗ H ⊗ O
Furey provided a formulation of the electroweak sector [26],
which led to the Standard Model embedded in SU(5) and
allows for U(1)B−L symmetry [28,31]. The construction
relies on identifying Cl(10) = Cl(6) ⊗C Cl(4), which can
be found from a double-sided chain algebra over C⊗H⊗O.
For instance, the left- and right-chiral spinors can be brought
together via ψD = ψR +ψL with the gamma matrices implemented as
γ 0 = 1
(
(
(
Ii,γ 1 = Ii
(
(
( j,γ 2 = Ij
(
(
( j,γ 3 = Ik
(
(
( j,
(146)
where a|b acting on z is azb, which is well-defined when
(az)b = a(zb). This allows for left and right action of C⊗H
to give Cl(4) = Cl(2) ⊗C Cl(2). This idea can be taken
further to give Cl(10) to identify Spin(10) and make contact
with SU(3)× SU(2)×U(1) for the Standard Model. In this
manner, C ⊗ H ⊗ O allows for Spin(10) to act from the
left. While the full Cl(4) spacetime algebra cannot be found,
the remaining right action remarkably picks out SL(2, C) as
SU(2)C.
A collection of left-chiral Weyl spinors in the (2, 1, 16)
representation of SL(2, C)×Spin(10) also contains degrees
of freedom for right-chiral antiparticles with opposite charges
via (1, 2, 16), which leads to a physicist’s convention to
ignore writing down the conjugate representation. Each of
the 16 Weyl spinors is an element of C2. When working with
C ⊗ H ⊗ ←−
O , there are no two-component vectors, so it is
necessary to find two copies of 16. When Furey explored
Cl(10) from C ⊗ H ⊗ ←−
O ,a 16 with its conjugate representation was found, instead of two 16’s to give (2, 1, 16) for
a single generation of Standard Model fermions. This led to
the so-called fermion doubling problem.
Recent work by Furey and Hughes introduced fermions in
the non-associative C ⊗ H ⊗ O algebra to solve this fermion
doubling problem, which can be resolved by taking a slightly
different route to Spin(10), rather than taking bivectors of
Cl(10) [29]. Instead, consider the following generalization
of Pauli matrices,
σi=− ei j|1,σ8=− Ii|1,σ9=− Ik|1,σ10=− I|1,
(147)
where i = 1,..., 7 and {σi,σ8,σ9} allow for a basis of
Cl(9). The ten “generators” σI for I = 1,..., 10 lead to
transformations on f via
1
2
σ[I σ¯ J ]ψ = 1
4 (σI (σ¯ J f ) − σJ (σ¯I f )), (148)
where σ¯a =−σa for a = 1,..., 9 and σ¯10 = σ10. This
allows for Spin(10) to act on a Weyl spinor in the 16 representation instead of two 1-component objects of 16 ⊕ 16 to
resolve the fermion doubling problem.
With αμ = (Il∗, q1, q2, q3) and α∗
μ = (−Il, q∗
1 , q∗
2 , q∗
3 )
for μ = 0, 1, 2, 3 as an electrostrong sector and αβ with
α =↑, ↓ as an electroweak sector, the non-associative algebra C ⊗ H ⊗ O can be used to implement particle states for a
single generation of the Standard Model fermions. We specify the particle states by using the notation and assignments
recently introduced by Furey and Hughes in their solution to
the fermion doubling problem [29], namely
ψ =

V↑
L ↑↑ + V↓
L ↑↓ + E↑
L ↓↑ + E↓
L ↓↓
l
+

E↓∗
R ↑↑ − E↑∗
R ↑↓ − V↓∗
R ↓↑ + V↑∗
R ↓↓
l
∗
−I

Ua↑
L ↑↑ + Ua↓
L ↑↓ + Da↑
L ↓↑ + Da↓
L ↓↓
qa
+I

Da↓∗
R ↑↑ − Da↑∗
R ↑↓ − Ua↓∗
R ↓↑ + Ua↑∗
R ↓↓
q∗
a .
(149)
The coefficients such as V↑
L are complex.
In our conventions, the SU(3) Gell-Mann matrices are
represented as elements of C ⊗ ←−
O given by
1 =− I
2
(e61 − e25), 2 =− I
2
(e21 + e65),
3 =− I
2
(e26 − e15), 4 = I
2
(e35 − e17),
5 =− I
2
(e31 − e57), 6 = I
2
(e27 + e36),
7 = I
2
(e23 + e67), 8 = I
2
√3
(e26 + e15 − e37),
(150)
where eij f stands for ei(e j f ). For the electroweak sector
with SU(2) × U(1) symmetry, the SU(2) generators are
represented in terms of imaginary quaternions and a weak
isospin projector s = (1 − Ie4)/2,
τ9 = I
2
si,τ10 = I
2
sj,τ11 = I
2
sk. (151)
The weak hypercharge is given by
Y =− I
2
1
3 (e15 + e26 + e37) − s∗k

. (152)
Note that all operators from SU(3) × SU(2) × U(1) are
elements of C ⊗ H ⊗ ←−
O and act from the left. The electric
charge operator Q is
Q = τ11 + Y =− I
2
1
3 (e15 + e26 + e37) − k

. (153)
123
849 Page 16 of 24 Eur. Phys. J. C (2023) 83 :849
By separating ψ into ψl + ψq + ψc
ν + ψc
e + ψc
u + ψc
d , the
following fields are found to correspond to the appropriate
representations of the Standard Model,
(1, 2)−1/2 : ψl =

V↑
L ↑↑ + V↓
L ↑↓ + E↑
L ↓↑ + E↓
L ↓↓
l,
(3, 2)1/6 : ψq =−I

Ua↑
L ↑↑ + Ua↓
L ↑↓ + Da↑
L ↓↑ + Da↓
L ↓↓
qa ,
(1, 1)0 : ψc
ν =

−V↓∗
R ↓↑ + V↑∗
R ↓↓
l
∗,
(1, 1)1 : ψc
e =

E↓∗
R ↑↑ − E↑∗
R ↑↓
l
∗
(3, 1)−2/3 : ψc
u = I

−Ua↓∗
R ↓↑ + Ua↑∗
R ↓↓
q∗
a ,
(3, 1)1/3 : ψc
d = I

Da↓∗
R ↑↑ − Da↑∗
R ↑↓
q∗
a , (154)
where we confirmed that the above states have the appropriate
weak hypercharge values as well as weak isospin and electric
charges. Note that complex conjugation leads to the appropriate conjugate states, which turns left(right)-chiral particles
into right(left)-chiral anti-particles. Finally, the largest algebra commuting with so10 derived from C ⊗ H ⊗ ←→O when
considering action from the left and right is given by sl2,C,
which are generated by {1|i, 1| j, 1|k, 1|Ii, 1|Ij, 1|Ik}.
6.2 Uplift to C ⊗ H ⊗ J2(O)
To uplift the physics of C⊗H⊗O to C⊗H⊗ J2(O), we start
by considering f ∈ C ⊗ H ⊗ O uplifted to an off-diagonal
matrix J off
f ∈ C ⊗ H ⊗ J2(O). Our first goal is to understand
how to implement left multiplication of C ⊗ H ⊗ O basis
elements on f by the analogous construction in C ⊗ H ⊗
J2(O) acting on J off
f , where
J off
f =
 0 f
˜f 0

. (155)
For C ⊗ H bases, these can be implemented by mapping the
basis elements to the same elements times the identity matrix.
The same cannot be done for O, as the elements ei must map
to J2(O) via the eight off-diagonal octonionic Pauli matrices
Jei ,
Jei =
 0 ei
e˜i 0

. (156)
To understand how to multiply f from the left by ei generalized to C ⊗ H ⊗ J2(O), the Fano plane is crucial. A
single octonionic unit can always be implemented by multiplying by two units in four different ways. For instance,
e1 = e11 = e2e3 = e4e5 = e7e6. If e1 f is uplifted to J off
e1 f ,
by recalling the definition (137) of nested commutator of Jordan products, a generalized multiplication rule can be found
to give J off
e1 f from J off
f ,
J off
e1 f = me1 (J off
f ) ≡

Je1 , J1, J off
f

◦
+

Je3 , Je2 , J off
f

◦
+

Je5 , Je4 , J off
f

◦
+

Je6 , Je7 , J off
f

◦
,
J off
e2 f = me2 (J off
f ) ≡

Je2 , J1, J off
f

◦
+

Je1 , Je3 , J off
f

◦
+

Je6 , Je4 , J off
f

◦
+

Je7 , Je5 , J off
f

◦
,
J off
e3 f = me3 (J off
f ) ≡

Je3 , J1, J off
f

◦
+

Je2 , Je1 , J off
f

◦
+

Je7 , Je4 , J off
f

◦
+

Je5 , Je6 , J off
f

◦
,
J off
e4 f = me4 (J off
f ) ≡

Je4 , J1, J off
f

◦
+

Je1 , Je5 , J off
f

◦
+

Je2 , Je6 , J off
f

◦
+

Je3 , Je7 , J off
f

◦
,
J off
e5 f = me5 (J off
f ) ≡

Je5 , J1, J off
f

◦
+

Je4 , Je1 , J off
f

◦
+

Je2 , Je7 , J off
f

◦
+

Je3 , Je6 , J off
f

◦
,
J off
e6 f = me6 (J off
f ) ≡

Je6 , J1, J off
f

◦
+

Je4 , Je2 , J off
f

◦
+

Je7 , Je1 , J off
f

◦
+

Je3 , Je5 , J off
f

◦
,
J off
e7 f = me7 (J off
f ) ≡

Je7 , J1, J off
f

◦
+

Je4 , Je3 , J off
f

◦
+

Je1 , Je6 , J off
f

◦
+

Je5 , Je2 , J off
f

◦
.
(157)
Above, J1 represents the uplift of 1 to the real traceless symmetric 2 × 2 matrix, not an arbitrary element. Even though
we are implementing octonionic multiplication, the above
relations hold for f ∈ C ⊗ H ⊗ O. This allows for a representation of the Gell-Mann matrices in terms of elements of
C ⊗ H ⊗ ←−−− J2(O),
m1 =− I
2
(me6me1 − me2me5 ),
m2 =− I
2
(me2me1 + me6me5 ),
m3 =− I
2
(me2me6 − me1me5 ),
m4 = I
2
(me3me5 − me1me7 ),
m5 =− I
2
(me3me1 − me5me7 ),
m6 = I
2
(me2me7 + me3me6 ),
m7 = I
2
(me2me3 + me6me7 ),
m8 = I
2
√3
(me2me6 + me1me5 − 2me3me7 ), (158)
where m1 (J off
f ) =− I
2 (me6 (me1 (J off
f )) − me2 (me5 (J off
f )))
more precisely. From here, particle states associated with
elements of C⊗H⊗Ocan be uplifted to C⊗H⊗J2(O). It was
confirmed that the SU(3) generators above annihilate leptons
and apply color rotations to the quarks in the appropriate
manner.
123
Eur. Phys. J. C (2023) 83 :849 Page 17 of 24 849
The same relations found in C⊗H⊗O for SU(2)×U(1)
generators are also found by the appropriate uplift to C ⊗
H ⊗ ←−−− J2(O). The appropriate left action of g ∈ C ⊗ H on f
uplifted to J off
f can be found simply by taking gJ off
f , since
the diagonal elements of C ⊗ H ⊗ J2(O) can contain C ⊗ H.
Uplifting the generators of SU(2) × U(1) therefore gives
mτ9 = i
4

I + me4

, mτ10 = j
4

I + me4

,
mτ11 = k
4

I + me4

,
mY =−1
2
 I
3

me1me5 + me2me6 + me3me7

− k
2

I − me4


,
(159)
where all multiplication is assumed to act from the left. Similarly, the electric charge operator becomes
mQ = mτ11 + mY
=− I
2
1
3

me1me5 + me2me6 + me3me7

− k

.
(160)
The fermionic states in the C ⊗ H ⊗ J2(O) are identified
as
(1, 2)−1/2 : Jψl =

V↑
L ↑↑ + V↓
L ↑↓ + E↑
L ↓↑ + E↓
L ↓↓
Jl,
(3, 2)1/6 : Jψq =−I

Ua↑
L ↑↑ + Ua↓
L ↑↓ + Da↑
L ↓↑
+Da↓
L ↓↓
Jqa ,
(1, 1)0 : Jψc
ν =

−V↓∗
R ↓↑ + V↑∗
R ↓↓
Jl∗ ,
(1, 1)1 : Jψc
e =

E↓∗
R ↑↑ − E↑∗
R ↑↓
Jl∗
(3, 1)−2/3 : Jψc
u = I

−Ua↓∗
R ↓↑ + Ua↑∗
R ↓↓
Jq∗
a ,
(3, 1)1/3 : Jψc
d = I

Da↓∗
R ↑↑ − Da↑∗
R ↑↓
Jq∗
a , (161)
where in our conventions, the C ⊗ O quantities such as l and
qa are uplifted explicitly to give
Jl = 1
2
 01 − e4 I
1 + e4 I 0

,
Jl∗ = 1
2
 01 + e4 I
1 − e4 I 0

,
Jq1 = 1
2
 0 −e5 + e1 I
e5 − e1 I 0

,
Jq∗
1 = 1
2
 0 −e5 − e1 I
e5 + e1 I 0

,
Jq2 = 1
2
 0 −e6 + e2 I
e6 − e2 I 0

,
Jq∗
2 = 1
2
 0 −e6 − e2 I
e6 + e2 I 0

,
Jq3 = 1
2
 0 −e7 + e3 I
e7 − e3 I 0

,
Jq∗
3 = 1
2
 0 −e7 − e3 I
e7 + e3 I 0

. (162)
It was confirmed that mτ11 , mY , and mQ give the appropriate
eigenvalues for these states.
6.3 Uplift to O ⊗ J2(C ⊗ H)
Next, we seek to obtain the physics of C⊗H⊗O by uplifting
to O⊗ J2(C⊗H). The Hermitian conjugate of O⊗ J2(C⊗H)
takes conjugation with respect to both C and H. Uplifting an
element f ∈ C ⊗ H ⊗ O to J off
f ∈ O ⊗ J2(C ⊗ H) is given
by
J off
f =
 0 f
ˆf ∗ 0

, (163)
where f ∗ is the complex conjugate and ˆf is the quaternionic
conjugate. Finding the corresponding left action of C⊗H⊗O
within O ⊗ J2(C ⊗ H) is straightforward for O, yet requires
care with C ⊗ H.
Left multiplication of I on f uplifted to J off
If must be
implemented with the nested Jordan commutator product
(137),
J off
If = mI(J off
f ) ≡{JI , J1, J off
f }◦. (164)
This holds for arbitrary elements f ∈ C ⊗ H ⊗ O. The
analogous relationship for imaginary quaternionic units are
J off
if = mi(J off
f ) ≡{Ji, J1, J off
f }◦ +{Jk , Jj, J off
f }◦,
J off
jf = m j(J off
f ) ≡{Jj, J1, J off
f }◦ +{Ji, Jk , J off
f }◦,
J off
kf = mk (J off
f ) ≡{Jk , J1, J off
f }◦ +{Jj, Ji, J off
f }◦. (165)
The corresponding uplift of left multiplication by imaginary
octonions is given by left multiplication, such that J off
ei f =
ei J off
f .
From here, the uplift of the fermionic states and the action
of bosonic operators on the fermions is similar to the previous
discussion on C ⊗ H ⊗ J2(O). To highlight this uplift with
more detail and for a specific example, consider ψc
e as a leftchiral positron and weak isospin singlet,
ψc
ν =

E↓∗
R ↑↑ − E↑∗
R ↑↓
l
∗
= 1
4

E↓∗
R (1 + Ik + e4 I − e4k) + E↑∗
R
× (− j + Ii − e4i − e4 Ij)

. (166)
123
849 Page 18 of 24 Eur. Phys. J. C (2023) 83 :849
Uplifting to O ⊗ J2(C ⊗ H) explicitly gives
Jψc
ν =
⎛
⎝
0

E↓∗
R ↑↑ − E↑∗
R ↑↓
l
∗

E↓
R↑↑ − E↑
R↓↑
l 0
⎞
⎠

E↓∗
R ↑↑ − E↑∗
R ↑↓
l
∗
= 1
4

E↓∗
R (1 + Ik + e4 I − e4k) + E↑∗
R
× (− j + Ii − e4i − e4 Ij)


E↓
R↑↑ − E↑
R↓↑
l
= 1
4

E↓
R (1 + Ik − e4 I + e4k)
+E↑
R (j + Ii + e4i − e4 Ij)

. (167)
The action of the Gell–Mann generators uplifted to O ⊗
J2(C ⊗ H) is
m1 =−mI
2 (e61 − e25), m2 =−mI
2 (e21 + e65),
m3 =−mI
2 (e26 − e15), m4 = mI
2 (e35 − e17),
m5 =−mI
2 (e31 − e57), m6 = mI
2 (e27 + e36),
m7 = mI
2 (e23 + e67), m8 = mI
2
√3
(e26 + e15 − e37).
(168)
The electroweak generators are given by
mτ9 = mI
2 msmi, mτ10 = mI
2 msm j,
mτ11 = mI
2 msmk ,
mY =−mI
2
1
3 (e15 + e26 + e37) − ms∗mk

, (169)
where
ms(J f ) = 1
2 (1 − e4mI) J f , ms∗ (J f ) = 1
2 (1 + e4mI) J f .
(170)
The electric charge operator is given by
mQ = mτ11 + mY =−mI
2
1
3 (e15 + e26 + e37) − mk

.
(171)
The action of these generators leads to the expected results
when acting on Jψc
ν . For instance, all of the SU(3) generators
vanish and Jψc
ν is an eigenstate of mτ11 and mY ,
mi(Jψc
ν ) = 0,
mτ11 (Jψc
ν ) = 0,
mY (Jψc
ν ) = 1Jψc
ν ,
mQ(Jψc
ν ) = 1Jψc
ν , (172)
where 1 is found as an eigenvalue for electric charge and
weak hypercharge with the left-chiral positron.
6.4 Uplift to C ⊗ O ⊗ J2(H)
Finally, the physics of C⊗H⊗O is uplifted to C⊗O⊗J2(H).
Uplifting an element f ∈ C⊗H⊗O to J off
f ∈ C⊗O⊗ J2(H)
is given by
J off
f =
 0 f
ˆf 0

, (173)
where, as above, ˆf denotes the quaternionic conjugation of
f . From here, it is clear that the uplift of left multiplication by
imaginary quaternionic units is identical to Eq. (165). Less
care is needed with the complex numbers and octonions, as
they are on the diagonals of C ⊗ O ⊗ J2(H).
The action of the Gell–Mann generators uplifted to C ⊗
O ⊗ J2(H) is identical to Eq. (150). The electroweak generators are given by
mτ9 = I
2
smi, mτ10 = I
2
sm j, mτ11 = I
2
smk ,
mY =− I
2
1
3 (e15 + e26 + e37) − s∗mk

. (174)
The electric charge operator is given by
mQ = mτ11 + mY =− I
2
1
3 (e15 + e26 + e37) − mk

.
(175)
The fermions of C⊗H⊗O can be uplifted to C⊗O⊗ J2(H)
via Eq. (173) and the generators shown above can be found
to act appropriately on the fermionic states.
7 Conclusions
In this work, we showed how to construct three homogeneous spaces that, following Rosenfeld’s interpretation of
the Magic Square, correspond to his “generalized” projective lines over the Dixon algebra, C ⊗ H ⊗ O. Such spaces
are obtained from three non-simple Lie algebras obtained
from Tits’ construction for the Freudenthal Magic Square.
The quotient space of these isometry groups modded out
by derivations lead to C ⊗ H ⊗ J2 (O), O ⊗ J2 (C ⊗ H),
and C ⊗ O ⊗ J2 (H), which contains the three newly
found Dixon-Rosenfeld projective lines. The physics of
C ⊗ H ⊗ O can be uplifted to each of these extended Jordan algebras and the generators of SU(3) × SU(2) × U(1)
for the Standard Model can be uplifted into a (nested)
123
Eur. Phys. J. C (2023) 83 :849 Page 19 of 24 849
chain algebra over ←−−−−−−−−−− C ⊗ H ⊗ J2 (O),
←−−−−−−−−−− O ⊗ J2 (C ⊗ H), and ←−−−−−−−−−− C ⊗ O ⊗ J2 (H). We provided explicit states for one generation of fermions in the standard model within these projective lines, including operators for gauge boson interactions
and identification of charges.
While non-simple Lie algebras were found from the
Dixon-Rosenfeld projective lines and one generation of the
Standard Model fermions were embedded into these projective lines, further work is needed to see if the appropriate
representations of the Standard Model are contained within
the corresponding isometry groups. For instance, while the
bosonic interactions with fermions were demonstrated to be
in the chain algebras over division algebras tensored with Jordan algebras and various SU(3)× SU(2)×U(1) groups can
be found in the derivation groups, the representations with
respect to these groups do not isolate the Standard Model
fermionic representations and charges. This is similar to how
Spin(9), SU(3)×SU(3), and F4 are not GUT groups, but the
octonions and F4 have been used to encode Standard Model
fermions [35,48,49].
It appears that the Freudenthal–Tits formula should work
for A = O and B = C ⊗ H to give a Lie algebra aII . However, there is not a single formula for the 2×2 case, as setting
A = O already leads to a difference. Here, we articulated the
structure of J2(C ⊗ H) and found der(J2(C ⊗ H)). However, applying the 2 × 2 analogue of the Freudenthal–Tits
construction did not lead to the anticipated representations
of T with respect to der(T). To further complicate matters,
it is known that C ⊗ H can lead to multiple representations.
For now, we merely claim that some non-simple Lie algebra
aII exists that contains at least 120 dimensions. By exploring the 3 × 3 case in future work, we hope to gain a further
understanding of the true definition of aII .
Additional work is needed to see if other subalgebras of
these non-simple Lie algebras exist that can isolate the appropriate representation theory for the Standard Model. Otherwise, chain algebras such as ←−−−−−− A ⊗ J2(B) may lead to Clifford
algebras that would be large enough to contain the Standard
Model gauge group, just as C ⊗ H ⊗ ←−
O can lead to Cl(10).
In future work, we seek to investigate the notion of DixonRosenfeld projective planes to see if this may provide applications for three generations of the Standard Model fermions
with C ⊗ H ⊗ O. Interactions with the Higgs boson would
also be worth exploring, which has been discussed recently
[30].
Acknowledgements Thanks to Cohl Furey for countless helpful discussions related to C ⊗ H ⊗ O and Mia Hughes for additional support. Thanks to Richard Clawson, Dugan Hammock, and Garrett Lisi
for discussions on Clifford algebras and minimal ideals. The work of
D. Corradetti is supported by a grant of the Quantum Gravity Research
Institute. The work of AM is supported by a “Maria Zambrano” distinguished researcher fellowship, financed by the European Union within
the NextGenerationEU program.
Data Availability Statement This manuscript has no associated data or
the data will not be deposited. [Authors’ comment: This is a theoretical
study without experimental data. Mathematica code is available upon
request from the Authors.]
Open Access This article is licensed under a Creative Commons Attribution 4.0 International License, which permits use, sharing, adaptation,
distribution and reproduction in any medium or format, as long as you
give appropriate credit to the original author(s) and the source, provide a link to the Creative Commons licence, and indicate if changes
were made. The images or other third party material in this article
are included in the article’s Creative Commons licence, unless indicated otherwise in a credit line to the material. If material is not
included in the article’s Creative Commons licence and your intended
use is not permitted by statutory regulation or exceeds the permitted use, you will need to obtain permission directly from the copyright holder. To view a copy of this licence, visit http://creativecomm
ons.org/licenses/by/4.0/.
Funded by SCOAP3. SCOAP3 supports the goals of the International
Year of Basic Sciences for Sustainable Development.
Appendix A: J2(C ⊗ H) as 4 × 4 complex matrices
The Jordan algebra J2(C ⊗ H) is 16-dimensional and can be
expressed in terms of a set of matrices in M4(C). We review
this isomorphism and determine the action of the double conjugation with respect to C and H in the language of 4 × 4
complex matrices. Before introducing J2(C ⊗ H), we first
clarify how the double conjugation of C ⊗ H with respect to
C and H leads to a 4-dimensional element and specify how
this maps into the isomorphism with M2(C).
First, f ∈ C ⊗ H is recast in M( f ) ∈ M2(C) by the
following isomorphism, using our notation of (29) and (118):
f =
c1,1 + c1,2 I

+
c2,1 + c2,2 I

i
+
c3,1 + c3,2 I

j +
c4,1 + c4,2 I

k
=
⎧
⎨
⎩
1, I

1⊕1
,i, j, k   
3
, Ii, Ij, Ik    3
⎫
⎬
⎭ .
× 
c1,1, c1,2, c2,1, c2,2, c3,1, c3,2, c4,1, c4,2
T
 M( f ) =
⎛
⎜
⎜
⎝
c1,1 − c2,2 + ic3,1 − c4,2 + i

c1,2 + c2,1
c3,2 + c4,1

−c3,1 − c4,2 + ic1,1 + c2,2 + i

c4,1 − c3,2
c1,2 − c2,1

⎞
⎟
⎟
⎠ .
(176)
Next, we clarify how double conjugation of C⊗H maps into
M2(C),
ˆf ∗ =
c1,1 − c1,2 I

+
−c2,1 + c2,2 I

i
+
−c3,1 + c3,2 I

j +
−c4,1 + c4,2 I

k
 M( f )
 =
⎛
⎜
⎜
⎝
c1,1 − c2,2 − i −c3,1 − c4,2 − i

c1,2 + c2,1
c4,1 − c3,2

c3,1 − c4,2 − ic1,1 + c2,2 − i

c3,2 + c4,1
c1,2 − c2,1

⎞
⎟
⎟
⎠ .
123
849 Page 20 of 24 Eur. Phys. J. C (2023) 83 :849
(177)
As shown above, ˆf ∗ ∼= M( f )
.
By using the conventions of conjugation as shown in
Eqs. (115) and (116), we find a “real” element of 4 dimensions by
r = 1
2

f + ˆf ∗

= c1,1 + c2,2 Ii + c3,2 Ij + c4,2 Ik,
M(r) = M
1
2

f + ˆf ∗

= 1
2

M( f ) + M( f )

.
(178)
A 16-dim representation of X ∈ J2 (C ⊗ H) is built as a
Hermitian block-matrix in M(X) ∈ M4(C),
X =
 rf
ˆf ∗ s

,
∼= M(X) =
! M(r) M( f )
M( f )
 M(s)
#
. (179)
where r and s real with respect to the double conjugation on
C⊗H, leading to r and s as 4-dimensional elements spanning
{1, Ii, Ij, Ik} withM(r) =
 r1,1 − r2,2 −r4,2 + ir3,2
−r4,2 − ir3,2 r1,1 + r2,2

∈ H2(C), while M( f ) ∈ M2(C). As such, we refer to X as
X(r,s, f ).
Appendix B: Demonstration of der ( J2 (C ⊗ H)) ∼= su(4)
The derivation of an alternative algebra is defined ([44] page
77) as a Bracket algebra satisfying the Leibniz rule, and a
theorem shows it is of the form
DX,Y =[L X , LY ]+[L X , RY ]+[RX , RY ]. (180)
When the Jordan algebra is not only alternative but is commutative, L X = RX and the inner derivations are ([44] page
92)
DX,Y =[L X , LY ]. (181)
A derivation parameterized by X and Y applied to an element
Z ∈ J2 (C ⊗ H) gives
DX,Y (Z) =[L X , LY ](Z) = L X (LY (Z)) − LY (L X (Z))
= X.(Y.Z) − Y.(X.Z) = X.(Z.Y ) − (X.Z).Y
= −[X, Z, Y ], (182)
where [X, Z, Y ] is the Jordan associator, sandwiching Z
between X and Y .
A pair X,Y ∈ J2 (C ⊗ H) elements: X(r,s, f ) ∼=
M
 rf
ˆf ∗ s
 and Y (R, S, F) ∼= M
 RF
Fˆ ∗ S
 is
bracketed by a commutator to give an anti-hermitian matrix
in M4(C). Though, (182) is rewritten from note (2) page
7 and introducing i two times, the derivation becomes
a bracket commutator between Hermitian matrices, and
der(J2 (C ⊗ H)) is represented by the Hermitian matrix δ,
δ = i[X, Y ]= δ(ρ , σ, φ) ∼=
! M(ρ) M(φ)
M(φ) M(σ )#
,
DX,Y (Z) = −[X, Z, Y ]= i[i[X, Y ], Z]= i[δ, Z].
(183)
Next, consider the embedding of J2(C ⊗ H) in M4(C) to
find the commutator of two elements, defined below as block
matrices using (179):
[M(X),M(Y )]
=
)! M(r) M( f )
M( f )
 M(s)
#
,
! M(R) M(F)
M(F)
 M(S)
#*
(184)
The commutator of these two matrices leads to
[M(X),M(Y )]=−i
! M(ρ) M(φ)
M(φ) M(σ )#
. (185)
The block 2 × 2 matrices are given by
M(ρ) =
 ρ1,1 − ρ2,2 −ρ4,2 + iρ3,2
−ρ4,2 − iρ3,2 ρ1,1 + ρ2,2

,
M(σ ) =
 σ1,1 − σ2,2 −σ4,2 + iσ3,2
−σ4,2 − iσ3,2 σ1,1 + σ2,2

,
M(φ) =
⎛
⎜
⎜
⎝
φ1,1 − φ2,2 + i φ3,1 − φ4,2 + i

φ1,2 + φ2,1
φ3,2 + φ4,1

−φ3,1 − φ4,2 + i φ1,1 + φ2,2 + i

φ4,1 − φ3,2
φ1,2 − φ2,1

⎞
⎟
⎟
⎠ . (186)
The solution for the matrix components above are found
by plugging Eq. (184) into Eq. (185) to give
ρ1,1 =− f1,2F1,1 + f1,1F1,2 − f2,2F2,1 + f2,1F2,2
− f3,2F3,1 + f3,1F3,2 − f4,2F4,1 + f4,1F4,2,
ρ2,2 = f2,1F1,1 + f2,2F1,2 − f1,1F2,1 − f1,2F2,2
+ f4,1F3,1 + f4,2F3,2 − f3,1F4,1 − f3,2F4,2
+r4,2R3,2 − r3,2R4,2,
ρ3,2 = f3,1F1,1 + f3,2F1,2 − f4,1F2,1 − f4,2F2,2
− f1,1F3,1 − f1,2F3,2 + f2,1F4,1 + f2,2F4,2
−r4,2R2,2 + r2,2R4,2,
ρ4,2 = f4,1F1,1 + f4,2F1,2 + f3,1F2,1 + f3,2F2,2
− f2,1F3,1 − f2,2F3,2 − f1,1F4,1 − f1,2F4,2
+r3,2R2,2 − r2,2R3,2,
σ1,1 = f1,2F1,1 − f1,1F1,2 + f2,2F2,1 − f2,1F2,2
+ f3,2F3,1 − f3,1F3,2 + f4,2F4,1 − f4,1F4,2,
123
Eur. Phys. J. C (2023) 83 :849 Page 21 of 24 849
σ2,2 =− f2,1F1,1 − f2,2F1,2 + f1,1F2,1 + f1,2F2,2
+ f4,1F3,1 + f4,2F3,2 − f3,1F4,1 − f3,2F4,2
+s4,2 S3,2 − s3,2 S4,2,
σ3,2 =− f3,1F1,1 − f3,2F1,2 − f4,1F2,1 − f4,2F2,2
+ f1,1F3,1 + f1,2F3,2 + f2,1F4,1 + f2,2F4,2
−s4,2 S2,2 + s2,2 S4,2,
σ4,2 =− f4,1F1,1 − f4,2F1,2 + f3,1F2,1 + f3,2F2,2
− f2,1F3,1 − f2,2F3,2 + f1,1F4,1 + f1,2F4,2
+s3,2 S2,2 − s2,2 S3,2,
φ1,1 =−1
2
(r1,1F1,2 − r2,2F2,1 − r3,2F3,1 − r4,2F4,1
−R1,1 f1,2 + R2,2 f2,1 + R3,2 f3,1 + R4,2 f4,1
. − s1,1F1,2 + s2,2F2,1 + s3,2F3,1 + s4,2F4,1
+S1,1 f1,2 − S2,2 f2,1 − S3,2 f3,1 − S4,2 f4,1),
φ1,2 = 1
2

r1,1F1,1 + r2,2F2,2 + r3,2F3,2 + r4,2F4,2
−R1,1 f1,1 − R2,2 f2,2 − R3,2 f3,2 − R4,2 f4,2
−s1,1F1,1 − s2,2F2,2 − s3,2F3,2 − s4,2F4,2
+S1,1 f1,1 + S2,2 f2,2 + S3,2 f3,2 + S4,2 f4,2

, (187)
where the solutions to the other six φi,j can be found similarly.
Next, consider the trace of this 4 × 4 matrix M(δ) by
considering the traces of M(ρ) and M(σ ),
Tr(M(ρ)) =−Tr(M(σ )) = 2ρ1,1. (188)
Since Tr(M(δ)) = Tr(M(ρ))+Tr(M(σ )) = 0, it is derived
that the 4×4 matrices are traceless. While ρi,j , σi,j , and τi,j
lead to 16 degrees of freedom, since ρ1,1 =−σ1,1, there are
15 linearly independent elements, which form a basis for the
Hermitian traceless generators of su4,
L1 =
 10 0 0
01 0 0
00 −10
00 0 −1

, L2 =
1000
0 −10 0
0010
000 −1

,
L3 =
 10 00
0 −100
00 −10
00 01

, L4 =
00 01
00 −10
0 −100
10 00

,
L5 =
! 000 −1
00 −10
0 −10 0 −10 0 0 #
, L6 =
 0 00 i
00 i 0
0 −i 00 −i 0 00

,
L7 =
 000 i
00 −i 0
0 i 00 −i 000

, L8 =
 00 −10
0001
−10 0 0
0100

,
L9 =
0010
0001
1000
0100

, L10 =
00 −i 0
00 0 −i
i 00 0
0 i 00

,
L11 =
 00 i 0
0 00 −i −i 00 0
0 i 00

, L12 =
01 0 0
10 0 0
00 0 −1
00 −10

,
L13 =
! 0 −10 0 −10 0 0
000 −1
00 −10 #
, L14 =
 0 i 00 −i 000
000 i
00 −i 0

,
L15 =
 0 i 00 −i 00 0
0 00 −i
00 i 0

. (189)
Next, we demonstrate that a collection of matrices Xa
and Yb lead to L A → La,b = i
2 [Xa, Yb]. While there is not
a unique set of matrices, we found a small collection of Xa
for a = 1,..., 4 and Yb for b = 1,... 12 that lead to the 15
generators L A. Xa are given by
X1 = X(0, 0, 1) = X(0, 0, f1,1 = 1),
X2 = X(0, 0, I) = X(0, 0, f1,2 = 1),
X3 = X(jI, − jI, 0) = X(r3,2 =−1,s3,2 = 1, 0),
X4 = X(−kI, kI, 0) = X(r4,2 =−1,s4,2 = 1, 0). (190)
12 elements Y1 to Y12 in J2 (C ⊗ H) are given by
Y1 = Y (0, 0, 1) = Y (0, 0, F1,1 = 1),
Y2 = Y (0, 0, I) = Y (0, 0, F1,2 = 1),
Y3 = Y (jI, − jI, 0) = Y (R3,2 =−S3,2 = 1),
Y4 = Y (−kI, kI, 0) = Y (−R4,2 = S4,2 = 1),
Y5 = Y (0, 0,i) = Y (0, 0, F2,1 = 1),
Y6 = Y (0, 0, j) = Y (0, 0, F3,1 =−1), (191)
Y7 = Y (0, 0, k) = Y (0, 0, F4,1 = 1),
Y8 = Y (iI, −iI, 0) = Y (R2,2 =−S2,2 = 1),
Y9 = Y (2, 0, 0) = Y (R1,1 = 2, 0, 0),
Y10 = Y (2iI, 0, 0) = Y (R2,2 = 2, 0, 0),
Y11 = Y (2 jI, 0, 0) = Y (R3,2 = 2, 0, 0),
Y12 = Y (2kI, 0, 0) = Y (R4,2 = 2, 0, 0). (192)
These Yb can be combined with Xa to give the generators of
su4. we build from them the 15 pairs La,b = i
2 [Xa, Yb] from
the following index pairs {a, b}:
L1 = L1,2, L2 = L4,3, L3 = L1,5, L4 = L1,11,
L5 = L2,12, L6 = L1,12, L7 = L2,11, L8 = L2,10,
L9 = L2,9, L10 = L1,9,
L11 = L1,10, L12 = L1,7, L13 = L3,8
L14 = L4,8 L15 = L1,6. (193)
The three Cartan generators of su4 are the three first
expressed above, diagonal and commuting. By construction
as commutators of Hermitian matrices scaled by the imaginary factor i, the matrices La,b are all Hermitian, and span at
most the 16-dimensional space u4, but from the property that
ρ1,1 + σ1,1 = 0 and that M(δ) is traceless, the non-traceless
generator of u4 can not be obtained as a derivation La,b, and
therefore the derivation of J2 (C ⊗ H) is su4.
123
849 Page 22 of 24 Eur. Phys. J. C (2023) 83 :849
Appendix C: Demonstration that the algebra aII given
by Tits’ formula does not contain the Dixon algebra T
with a 3 representation of der(H)
Theorem The algebra aII given by Tits’ formula does not
contain the Dixon algebra T = C ⊗ H ⊗ O when H ⊂
T corresponds to the representations 3 ⊕ 1 with respect to
der(H) = su2.
Proof By applying Tits’ formula (with Barton-Sudbery’s
modification), one obtains
aII = L2 (O, C ⊗ H) = isom 
TP1
II 
:= so
O

⊕ der(J2(C ⊗ H)) ⊕ O ⊗ J 
2(C ⊗ H)
= so7 ⊕ so6 ⊕ 3 · (7, 4)
= g2 ⊕ so6 ⊕ 3 · (7, 4) ⊕ (7, 1). (194)
We also recall that
T := R ⊗ C ⊗ H ⊗ O  2 · (7 + 1, 3 + 1) of der(T)
= g2 ⊕ su2. (195)
Let us now find all su2 subalgebras of so6 in (194):
1.
so6 → su2,I ⊕ su2,II
symm I↔II
→
$
su2,I or II;
su2,d ; (196)
15 = (3, 1) + (1, 3) + (3, 3) =
$
4 · 3 + 3 · 1;
5 + 3 · 3 + 1; (197)
4 = (2, 2) =
$
2 · 2;
3 + 1, (198)
such that (194) can be further branched as
aII = g2 ⊕ su2,I ⊕ su2,II ⊕ (1, 3, 3)
⊕3 · (7, 2, 2) ⊕ (7, 1, 1)
=
⎧
⎪⎪⎪⎪⎪⎪⎨
⎪⎪⎪⎪⎪⎪⎩
g2 ⊕ su2,I or II ⊕ 3 · (1, 3) ⊕ 3
·(1, 1) ⊕ 6
·(7, 2) ⊕ (7, 1) T;
g2 ⊕ su2,d ⊕ 2 · (1, 3)
⊕(1, 1) ⊕ (1, 5) ⊕ 3 · (7, 3)
⊕4 · (7, 1) T.
(199)
2.
so6 → so5 →
⎧
⎪⎪⎨
⎪⎪⎩
su2,I ⊕ su2,II
symm I↔II
→
$
su2,I or II;
su2,d ;
su2 (⊕u1);
su2,P;
(200)
15 = 10 + 5 =
⎧
⎪⎪⎪⎪⎨
⎪⎪⎪⎪⎩
(3, 1) + (1, 3) + 2 · (2, 2) + (1, 1)
=
$
3 + 4 · 1 + 4 · 2;
4 · 3 + 3 · 1;
4 · 3 + 3 · 1;
3 + 5 + 7;
(201)
4 = 4 =
⎧
⎪⎪⎨
⎪⎪⎩
(2, 1) + (1, 2) =
$
2 + 2 · 1;
2 · 2;
2 · 2;
4,
(202)
such that (194) can be further branched as
aII = g2 ⊕ so5 ⊕ (1, 5) ⊕ 3 · (7, 4) ⊕ (7, 1)
=
⎧
⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎨
⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎪⎩
g2 ⊕ su2,I ⊕ su2,II
⊕2 · (1, 2, 2) ⊕ (1, 1, 1) ⊕ 3
·(7, 2, 1) ⊕ 3 · (7, 1, 2) ⊕ (7, 1)
=
⎧
⎪⎪⎪⎪⎪⎪⎨
⎪⎪⎪⎪⎪⎪⎩
g2 ⊕ su2,I or II ⊕ 3 · (1, 1) ⊕ 4
·(1, 2) ⊕ (1, 1)
⊕3 · (7, 2) ⊕ 7 · (7, 1) T;
g2 ⊕ su2,d ⊕ 3 · (1, 3) ⊕ 3 · (1, 1) ⊕ 6
·(7, 2) ⊕ (7, 1) T;
g2 ⊕ su2 ⊕ u1 ⊕ 3 · (1, 3) ⊕ 2 · (1, 1) ⊕ 6
·(7, 2) ⊕ (7, 1) T;
g2 ⊕ su2,P ⊕ (1, 5) ⊕ (1, 7) ⊕ 3
·(7, 4) ⊕ (7, 1) T.
(203)
3.
so6 → su2,I ⊕ su2,II
symm I↔II
(⊕u1) →
$
su2,I or II (⊕u1);
su2,d (⊕u1);
(204)
15 = (3, 1) + (1, 3) + (1, 1) + 2 · (2, 2)
=
$
3 + 4 · 1 + 4 · 2;
4 · 3 + 3 · 1; (205)
4 = (2, 1) + (1, 2) =
$
2 + 2 · 1;
2 · 2, (206)
such that (194) can be further branched as
aII = g2 ⊕ su2,I ⊕ su2,II (⊕u1) ⊕ 2 · (1, 2, 2)
⊕3 · (7, 2, 1) + 3 · (7, 1, 2) ⊕ (7, 1, 1)
=
⎧
⎪⎪⎨
⎪⎪⎩
g2 ⊕ su2,I or II (⊕u1) ⊕ 3 · (1, 1) ⊕ 4
·(1, 2) ⊕ 3 · (7, 2) + 7 · (7, 1) T;
g2 ⊕ su2,d (⊕u1) ⊕ 3 · (1, 3) ⊕ 2 · (1, 1) ⊕ 6
·(7, 2) ⊕ (7, 1) T.
(207)
123
Eur. Phys. J. C (2023) 83 :849 Page 23 of 24 849
4.
so6 → su3 (⊕u1) →
$
su2 (⊕2u1);
su2,P (⊕u1); (208)
15 = 8 + 1 + 2 · 3 =
$
3 + 4 · 1+4 · 2;
5 + 3 · 3 + 1; (209)
4 = 3 + 1 =
$
2 + 2 · 1;
3 + 1, (210)
such that (194) can be further branched as
aII = g2 ⊕ su3 (⊕u1) ⊕ 2 · (1, 3) ⊕ 3 · (7, 3) ⊕ 4 · (7, 1)
=
⎧
⎪⎪⎨
⎪⎪⎩
g2 ⊕ su2 (⊕2u1) ⊕ 4 · (1, 2) ⊕ 2 · (1, 1) ⊕ 3
·(7, 2) ⊕ 7 · (7, 1) T;
g2 ⊕ su2,P (⊕u1) ⊕ (1, 5) ⊕ 2 · (1, 3) ⊕ 3
·(7, 3) ⊕ 4 · (7, 1) T.
(211)
This concludes the proof that there is no su2  der(C ⊗ H)
subalgebra of so6  der(J2 (C ⊗ H)) such that aII given
by (194) contains the Dixon algebra T (195), presuming that
H ⊂ T contains a 1 ⊕ 3 representation of der(H) = su2.
References
1. M. Atiyah, J. Berndt, Projective planes, Severi varieties and
spheres. Surv. Differ. Geom. 8, 1–27 (2003)
2. K. Atsuyama, Another construction of real simple Lie algebras.
Kodai Math. J. Tome 6(1), 122–133 (1983)
3. K. Atsuyama, Projective spaces in a wider sense. II. Kodai Math.
J. 20(1), 41–52 (1997)
4. J.C. Baez, The octonions (Bull. Amer. Math, Soc, 2002), p. 39
5. J. Baez, J. Huerta, Division Algebras and Supersymmetry I (Proc.
Symp, Pure Maths, 2009), p. 81
6. C.H. Barton, A. Sudbery, Magic squares and matrix models of
Lie algebras. Adv. Math. 180(2), 596–647 (2003). (math/0203010
[math.RA]. See also: C.H. Barton, A. Sudbery, Magic Squares
of Lie Algebras, math/0001083 [math.RA])
7. C. Castro Perelman, RCHO-valued gravity as a grand unified field
theory. Adv. Appl. Clifford Algebras 29(1), 22 (2019)
8. C. Castro Perelman, On CHO-valued gravity, sedenions, hermitian matrix geometry and nonsymmetric Kaluza–Klein theory. Adv.
Appl. Clifford Algebras 29(3), 58 (2019)
9. P.C. Castro, On Jordan–Clifford algebras, three fermion generations with Higgs fields and a SU(3) × SU(2)L × SU(2)R × U(1)
model. Adv. Appl. Clifford Algebras 31(3), 53 (2021)
10. A. Conway, Quaternion treatment of relativistic wave equation.
Proc. R. Soc. Lond. Ser. A Math. Phys. Sci. 162(909), 1 (1937)
11. D. Corradetti, A. Marrani, D. Chester, R. Aschheim, Octonionic
Planes and Real Forms of G2, F4 and E6. Geom. Integr. Quantization 23, 1–18 (2022)
12. D. Corradetti, A. Marrani, D. Chester, R Aschheim, Conjugation Matters. Bioctonionic Veronese Vectors and Cayley-Rosenfeld
Planes (2022). arXiv:2202.02050
13. G.M. Dixon, Algebraic unification. Phys. Rev. D 28, 833 (1983)
14. G.M. Dixon, Algebraic unification: fermionic substructure of
space-time, particle spectrum, and weak mixing. Phys. Rev. D 29,
1276 (1984)
15. G.M. Dixon, A family dependent U(1) charge in algebraic unification. Phys. Lett. B 152, 343 (1985)
16. G.M. Dixon, Derivation of the Standard Model. Il Nuovo Cim. B
105, 349 (1990)
17. G.M. Dixon, Division Algebras: Octonions, Quaternions, Complex
Numbers and the Algebraic Design of Physics (Kluwer Academic
Publishers, Amsterdam, 1994)
18. A. Elduque, The magic square and symmetric compositions. Rev.
Mat. Iberoam. 20(2), 475–491 (2004)
19. A. Elduque, Composition algebras, in Algebra and Applications
I: Non-associative Algebras and Categories, Chapter 2, ed. by A.
Makhlouf (Sciences-Mathematics, ISTE-Wiley, London 2021), p.
27–57
20. P. Fre, A. Fedotov, Groups and Manifolds: Lectures for Physicists with Examples in Mathematica (De Gruyter, Boston, 2017),
pp.323–350
21. H. Freudenthal, Lie groups in the foundations of geometry. Adv.
Math. 1, 145–190 (1965)
22. C. Furey, Unified theory of ideals. Phys. Rev. D 86, 025024 (2012)
23. C. Furey, Generations: three prints, in colour. JHEP 10, 046 (2014)
24. C. Furey, Standard Model physics from an algebra? Ph.D. thesis
(University of Waterloo, 2015)
25. C. Furey, Charge quantization from a number operator. Phys. Lett.
B 742, 195–199 (2015)
26. C. Furey, A demonstration that electroweak theory can violate
parity automatically (leptonic case). Int. J. Mod. Phys. A 33(4),
1830005 (2018)
27. C. Furey, Three generations, two unbroken gauge symmetries, and
one eight-dimensional algebra. Phys. Lett. B 785, 84–89 (2018)
28. C. Furey, SU(3)C × SU(2)L × U(1)Y (×U(1)X ) as a symmetry
of division algebraic ladder operators. Eur. Phys. J. C 78(5), 375
(2018)
29. N. Furey, M.J. Hughes, One generation of Standard Model Weyl
representations as a single copy of R ⊗ C ⊗ H ⊗ O. Phys. Lett. B
827, 136959 (2022)
30. N. Furey, M.J. Hughes, Division algebraic symmetry breaking.
Phys. Lett. B 831, 137186 (2022)
31. N. Gresnigt, The Standard Model particle content with complete
gauge symmetries from the minimal ideals of two Clifford algebras.
Eur. Phys. J. C 80(6), 583 (2020)
32. M. Günaydin, F. Gürsey, Quark structure and the octonions. J.
Math. Phys. 14(11), 1 (1973)
33. M. Günaydin, octonionic Hilbert spaces, the Poincaré group and
SU(3). J. Math. Phys. 17, 1875 (1976)
34. A. Hurwitz, Über die Composition der quadratischen Formen von
beliebig vielen Variabeln, Nachr. Ges. Wiss. Göttingen (1898), p.
309–316
35. K. Krasnov, SO(9) characterization of the Standard Model gauge
group. J. Math. Phys. 62(2), 021703 (2021). https://doi.org/10.
1063/5.0039941. arXiv:1912.11282 [hep-th]
36. J. Landsberg, L. Manivel, The projective geometry of Freudenthal’s
magic square. J. Algebra 239(2), 477–512 (2001)
37. C.A. Manogue, T. Dray, Octonions, E6, and particle physics. J.
Phys. Conf. Ser. 254, 012005 (2010)
38. A. Marrani, D. Corradetti, D. Chester, R. Aschheim, K. Irwin,
A magic approach to octonionic Rosenfeld spaces (2022).
arXiv:2212.06426
39. N. Masi, An exceptional G(2) extension of the Standard Model
from the correspondence with Cayley–Dickson algebras automorphism groups. Sci. Rep. 11, 22528 (2021). https://doi.org/10.1038/
s41598-021-01814-1
40. T. Nagano, M. Sumi, The spheres in symmetric spaces. Hokkaido
Math. J. 20(2), 331–352 (1991)
41. B.A. Rosenfeld, Spaces with exceptional fundamental groups.
Publ. Inst. Math. Nouvelle série Tome 54(68), 97–119 (1993)
123
849 Page 24 of 24 Eur. Phys. J. C (2023) 83 :849
42. B.A. Rosenfeld, Geometry of Lie Groups (Kluwer, Amsterdam,
1997)
43. B.A. Rosenfeld, Geometry of planes over nonassociative algebras.
Acta Appl. Math. 50, 103–110 (1998)
44. R. Schafer, An Introduction to Nonassociative Algebras(Academic
Press, Cambridge, 1966). (OCLC: 316573393)
45. M. Santander, F. Herranz, ‘Cayley–Klein’ schemes for real Lie
algebras and Freudhental magic squares, in Group21. Physical
Applications and Mathematical Aspects of Geometry, Groups and
Algebras, vol. I, ed. by H.D. Doebner, P. Nattermann, W. Scherer,
(World Scientific, Singapore, 1997), p. 151–156
46. J. Tits, Algèbres alternatives, algèbres de Jordan et algèbres de Lie
exceptionnelles. Indag. Math. 28, 223–237 (1966)
47. I. Todorov, M. Dubois-Violette, Deducing the symmetry of the
Standard Model from the automorphism and structure groups of the
exceptional Jordan algebra Int. J. Mod. Phys. A 33(20), 1850118
(2018)
48. I. Todorov, S. Drenska, Octonions, exceptional Jordan algebra and the role of the group F4 in particle physics. Adv.
Appl. Clifford Algebras 28(4), 82 (2018). https://doi.org/10.1007/
s00006-018-0899-y. arXiv:1805.06739 [hep-th]
49. I. Todorov, Exceptional quantum algebra for the Standard Model
of particle physics. Springer Proc. Math. Stat. 335, 29–52 (2019).
https://doi.org/10.1007/978-981-15-7775-8_3. arXiv:1911.13124
[hep-th]
50. E.B. Vinberg, A construction of exceptional Lie groups (Russian).
Tr. Semin. Vek Torn. Tensorn. Anal. 13, 7–9 (1966)
123