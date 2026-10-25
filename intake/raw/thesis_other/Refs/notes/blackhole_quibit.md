Imperial/TP/2012/mjd/3
The black-hole/qubit correspondence: an up-to-date review
L. Borsten,1, ∗ M. J. Duff,1, †
and P. Levay ´
2, ‡
1
Theoretical Physics, Blackett Laboratory, Imperial College London, London SW7 2AZ, United Kingdom
2Department of Theoretical Physics, Institute of Physics,
Budapest University of Technology, H-1521 Budapest, Hungary
(Dated: November 27, 2024)
We give a review of the black-hole/qubit correspondence that incorporates not only the earlier results on
black hole entropy and entanglement measures, seven qubits and the Fano plane, wrapped branes as qubits and
the attractor mechanism as a distillation procedure, but also newer material including error-correcting codes,
Mermin squares, Freudenthal triples and 4-qubit entanglement classification.
PACS numbers: 03.67.-a, 03.65.Ud, 03.65.Ta, 02.40.-k
Contents
1. Introduction 2
2. Cayley’s hyperdeterminant and black hole entropy 3
2.1. Entanglement and three-qubit systems 3
2.2. Three-qubit entanglement and Black Hole Entropy 4
3. E7 and the tripartite entanglement of seven qubits 5
3.1. Embedding the ST U model 5
3.2. E7 in the cyclic representation 6
3.3. E7 and the Hamming code 8
3.4. The structure of the E7 symmetric black hole entropy formula 10
4. E6 and the bipartite entanglement of three qutrits 12
4.1. The Octonions and the cubic invariant 12
4.2. Qutrits and the cubic invariant 14
4.3. The qubic invariant, qutrits and generalized quadrangles 14
4.4. Geometric hyperplanes and truncations 15
4.5. Three-qubit operators and the cubic invariant 17
4.6. Mermin squares 18
5. ST U Black Holes and attractors. 20
5.1. The ST U model 20
5.2. ST U black holes as four-qubit systems 21
5.2.1. Timelike dimensional reduction of the ST U Lagrangian 21
5.2.2. The line element as a four-qubit measure 22
5.2.3. Conserved quantities. A three qubit reformulation. 24
5.3. Static spherically symmetric extremal solutions 26
5.4. Black hole solutions as entangled systems. 27
5.4.1. BPS solutions 27
5.4.2. Non-BPS solutions 27
5.5. Four-qubit entanglement from string theory 29
5.5.1. Extremal black hole solutions and nilpotent orbits 30
5.5.2. Nilpotent orbits of SO(4, 4) 32
5.5.3. Extremal black holes and entanglement classes. 33
∗leron.borsten@imperial.ac.uk
†m.duff@imperial.ac.uk
‡
levay@phy.bme.hu
arXiv:1206.3166v1 [hep-th] 14 Jun 2012
2
5.6. The attractor mechanism for ST U black holes 39
5.6.1. Attractors 39
5.6.2. BPS attractors 41
5.6.3. The distillation procedure for non-BPS attractors 43
6. Entanglement from extra dimensions 45
6.1. Wrapped branes as qubits 45
6.2. Qubits from extra dimensions 46
6.3. Fermionic entanglement from extra dimensions 49
6.4. Other entangled systems from extra dimensions 51
7. The Freudenthal triple system classification of entanglement classes 53
7.1. Three qubit entanglement 53
7.1.1. Entanglement classification 54
7.2. Cubic Jordan algebras 56
7.3. The Freudenthal triple system 56
7.4. The 3-qubit Freudenthal triple system 57
7.4.1. The FTS rank entanglement classes 58
7.4.2. SLOCC orbits 59
7.5. Fermionic entanglement classification from the Freudenthal triple system 60
8. Conclusions 62
Acknowledgement 62
References 62
1. INTRODUCTION
Six years have passed since the realization [1–3] that the apparently separate fields of quantum information [4] and string
theory can be related. When two different branches of theoretical physics share many of the same features, it frequently allows knowledge on one side to provide new insights on the other. This has certainly proved to be the case with string theory
and quantum information as we hope to show in this review. The original correspondence was between the structure of the
Bekenstein-Hawking entropy [5, 6] formulae of certain black hole solutions in string theory, and certain multipartite entanglement measures [7] in quantum information. However, many more striking structural similarities between these fields have since
been uncovered forming what has become known as the “black-hole/qubit correspondence” (BHQC).
As far as the BHQC is concerned the main reason for the occurrence of these striking coincidences seems to be the presence of
similar symmetry structures. Namely, within the field of stringy black holes there are the U-duality groups [8–11], for a review
see [12], and in the field of multipartite entanglement the groups of admissible local manipulations preserving entanglement
type [13, 14]. While in the former case the groups in question are real (in the supergravity approximation) and in the latter they
are complex, in particular instances a suitable complex extension places these stringy dualities in the realm of local multipartite
entanglement transformations. Then the U-duality invariants can be mapped to invariants (entanglement measures) under the
local group of admissible manipulations. Then it is not so surprising that the most obvious invariants that can show up in these
different scenarios are U-duality invariant formulae of the black hole entropy.
This realization paved the way for studying the structure of black-hole entropy formulae via the techniques of entanglement
measures [1–3, 15–17] and three-qubit Pauli operators [18, 19] or, conversely, getting hints for constructing new and physically
interesting measures from the structure of entropy formulae [20, 21]. Another useful aspect of this correspondence is that the
classification problem of certain types of black hole can be mapped to the classification problem of entanglement types of qubit
systems [2, 3, 21–23] .
Apart from clarifying the structure of black-hole entropy formulae, there has been some progress in understanding the dynamical aspects of the moduli, in particular the famous attractor mechanism, in entanglement terms [24–26]. It is known that in
general the entropy of a black hole can depend on the values of moduli or scalar fields, having their origin in the compactification
of extra dimensions. However, for the special case of extremal black holes, having zero Hawking temperature, the values of such
scalar fields are fixed on the black hole horizon in terms of the charges. The crucial point is that the fixed values are independent
of the asymptotic values of such moduli. The radial evolution of the scalar fields starting from the asymptotically Minkowski region to the horizon shows a fixed point behaviour. In the special case of the so called ST U-model [27, 28] it has been shown that
3
such moduli stabilisation can be recast in the language of quantum information as a radial evolution of a three-qubit state depending on the charges, the moduli and the warp factor resulting in a distillation procedure of GHZ (Greenberger-Horne-Zeilinger)
like states on the horizon [3, 29–32].
The BHQC has shed new light on well-known results in quantum entanglement [33] and has clarified previously controversial
issues [22, 23]. The techniques employed in such cases have originated from the string theoretical side. For example, although
Freudenthal triple systems (FTS) [34–36] have been well-known to the supergravity community [37–39], their relevance to
special entangled systems [20, 21, 40] has only recently been realised within the framework of the BHQC. This, in turn, inspired
new applications of the Freudenthal triple system to black holes in the form of Freudenthal and Jordan dualities [41, 42].
In some special cases multiqubit entanglement measures have turned out to be useful for classifying multicenter black hole
solutions [43, 44]. These studies connected the structure of four-qubit invariants [45, 46] to the structure of elliptic curves and
the j invariant [44]. The idea that such objects might play some role in four-qubit systems and the BHQC was first suggested in
[47] and some related discussion also appeared in the supergravity [48] and quantum entanglement [49] literature.
The BHQC attempted to clarify the possible microscopic origin of qubits (and qutrits) in this entanglement based approach.
It has been suggested that in the case of toroidal compactifications the appearance of qubits can be traced back to wrapping
configurations of membranes [50] on noncontractible loops of the extra dimensions. This heuristic picture has been generalised
and made more precise [51] by identifying the Hilbert space where these qubits reside within the cohomology of the extra
dimensions. As a bonus it was also shown [51] that in this special case the phenomenon of flux compactification [52] can also
be included within the realm of the BHQC.
The BHQC combined with the methods of finite geometry have provided a new conceptual framework for understanding the
role of incidence geometries in quantum theory. It has been shown that the structure of certain black hole entropy formulae are
encapsulated in the incidence structure of geometric hyperplanes [53] of finite geometries based on the two, three and four-qubit
Pauli groups [18, 19]. Such groups have already made their debut to quantum error correcting codes [54], objects that have also
been shown to play some role in the black hole attractor mechanism [16, 29, 55]. A surprising result is that Mermin squares
[56] as geometric hyperplanes show up naturally in noncommutative parametrizations of incidence geometries characterising
the structure of black hole entropy formulae. Such results initiated a further study of automorphism groups of finite geometric
structures related to special subgroups of the U-dualities [18, 19, 57, 58], and a systematic study of the Veldkamp space of
geometric hyperplanes for multiple qubits [57].
Though the BHQC is still at its infancy, it has repeatedly proved useful for obtaining interesting results on both sides of the
correspondence by employing the techniques and methods of the other [3, 15–19, 22, 23, 29, 30, 32, 40, 44, 50, 51, 59–61].
Over the past six years joint efforts of two groups culminated in establishing a precise dictionary between the two sides of the
correspondence [55, 59]. The aim of the present review is to give an account of these efforts.
2. CAYLEY’S HYPERDETERMINANT AND BLACK HOLE ENTROPY
2.1. Entanglement and three-qubit systems
Since entanglement may be used in the course of a quantum computation [4], characterising the “amount” of entanglement
possessed by a given state is an important problem. There are several criteria for good measures of entanglement [7]. In
particular, since entanglement is a global phenomenon of a quantum nature (in the sense that it leads to correlations between
spatially separated systems that admit no classical explanation), any good measure should be monotonically decreasing under
local operations (LO) on the constituent systems supplemented by classical communication (CC) between them [7, 13, 14].
LOCC operations cannot create entanglement. Hence, two states that may be stochastically (S) interrelated by an LOCC protocol
have the same entanglement under any good measure [191]. Two states of a k-constituent composite system with Hilbert space
H1 ⊗ · · · ⊗ Hk, dim Hi = ni
, are SLOCC-equivalent if and only if they are related by the subset of invertible local operation
in SLOCC, i.e. elements of GL(n1, C) × · · · × GL(nk, C) [14]. This SLOCC-equivalence group (which we will often refer
to loosely as simply SLOCC) partitions the state space to entanglement classes. Any relative invariant of SLOCC is a good
entanglement measure [62].
For three qubits we have three two-state systems each with Hilbert space C
2
: HA, HB and HC where the labels refer to
Alice, Bob and Charlie. The Hilbert space of the total system is H = C
2 ⊗ C
2 ⊗ C
2
. A three-qubit state of general form can be
represented as
|ψi =
X
ABC=0,1
ψABC |ABCi, |ABCi = |Ai ⊗ |Bi ⊗ |Ci ∈ HA ⊗ HB ⊗ HC . (2.1)
Under SLOCC transformations our state transforms as a (2, 2, 2) namely
|ψi 7→ (A ⊗ B ⊗ C)|ψi, ψABC 7→ AA
A
0
BB
B0
CC
C
0
ψA0B0C0 , A, B, C ∈ GL(2, C). (2.2)
4
Now one can define the quantity (Cayley’s hyperdeterminant) [63, 64]
D(ψ) = [ψ0ψ7 − ψ1ψ6 − ψ2ψ5 − ψ3ψ4]
2 − 4[(ψ1ψ6)(ψ2ψ5) + (ψ2ψ5)(ψ3ψ4) (2.3)
+ (ψ3ψ4)(ψ1ψ6)] + 4ψ1ψ2ψ4ψ7 + 4ψ0ψ3ψ5ψ6
where (ψ0, ψ1, . . . , ψ7) ≡ (ψ000, ψ001, . . . , ψ111), which gives rise to a famous entanglement measure called the three-tangle
[65] which for normalised states satisfies
0 ≤ τABC = 4|D(ψ)| ≤ 1. (2.4)
Under SLOCC transformations D(ψ) transforms as
D(ψ) 7→ (DetA)
2
(DetB)
2
(DetC)
2D(ψ) (2.5)
hence this polynomial is a relative invariant. Notice that the expression of the three-tangle is invariant under permutations
(triality) and the subgroup [SL(2, C)]⊗3 of SLOCC transformations. The physical meaning of the three-tangle is the residual
distributed entanglement not contained in either the pure state or the mixed state entanglement of any bipartite-singlepartite split
[65]. Considerations of distributed entanglement have also been used in connection with attractors of ST U black holes [31].
In this formalism the classification problem of entanglement types amounts to finding the [GL(2, C)]⊗3 orbits of a particular
|ψi. This problem has been solved by mathematicians [64] and later rediscovered by physicists [14]. The result is that apart
from the trivial class with |ψi = 0 we have six SLOCC classes. The four classes that represent states with some degree of
separability are the totally separable states with representative |000i, the biseparable states with (unnormalized) representatives:
|0i ⊗ (|00i + |11i) and two similar states with the qubits cyclically permuted. Three qubits can be entangled in two inequivalent
ways [14], the unnormalized representatives of these classes are the so-called |GHZi and |Wi states with the form
|GHZi = |000i + |111i, |Wi = |001i + |010i + |100i. (2.6)
The important point is that these two classes can be separated from the rest as follows. The GHZ-class is characterised by
D(GHZ) 6= 0, i.e. this state has nonvanishing three-tangle. On the other hand, it can be shown [33] that one can introduce a dual
three-qubit state |ψ˜i which also transforms as a (2, 2, 2) of [GL(2, C)]⊗3
. The dual state is cubic in the original amplitudes of |ψi
and its explicit expression [33] is connected to the so-called trilinear form of the corresponding Freudenthal triple system [33, 36].
Then one can show that the W-class is characterized by the conditions D(W) = 0, |ψ˜i 6= 0. States that are having D = 0 and
|ψ˜i = 0 are either separable or biseparable. There is a nice geometric characterisation of these entanglement classes [3, 66, 67]
in terms of twistors. Notice also that for states in the GHZ-class one can define the new state |ψˆi ≡ |ψ˜i/
p
|D(ψ)|which is a
special case of the Freudenthal dual state which plays an important role in the physics of black holes admitting a Freudenthal
dual [41].
2.2. Three-qubit entanglement and Black Hole Entropy
An interesting subsector of string compactification to four dimensions is provided by the ST U model. This model has a low
energy limit which is described by N = 2 supergravity coupled to three vector multiplets [27, 28, 68, 69]. This model can
be obtained as a consistent truncation of different string theories in a number of ways. One possibility is to take the type IIA
string theory compactified on a Calabi-Yau manifold and then consider a convenient truncation of the N = 2 theory arising as
the low energy limit. As an alternative possibility one can start with the heterotic string on the six torus T
6
. Then the ST U
model arises as a truncation of the resulting N = 4 theory. The ST U model got its name from the names of the three complex
scalar fields (S, T and U), which play different roles in the different interpretations [27]. The ST U model admits extremal black
hole solutions carrying four electric and four magnetic charges. Within the framework of this model the macroscopic black hole
entropy can be calculated [70].
The starting point of the black-hole/qubit correspondence was the observation that if we organize the eight charges of the
solution into a 2 × 2 × 2 array, i.e. a hypermatrix, for BPS (Bogomolnyi-Prasad-Sommerfield) solutions the macroscopic
black hole entropy can be expressed as the negative of the square root of Cayley’s hyperdeterminant [1]. The four electric
(q0, q1, q2, q3) and four magnetic (p
0
, p1
, p2
, p3
) charges, and the amplitudes of an unnormalized three-qubit state as follows
(p
0
, p1
, p2
, p3
, q0, q1, q2, q3) ↔ (ψ0, ψ1, ψ2, ψ4, −ψ7, ψ6, ψ5, ψ3). (2.7)
Then the macroscopic entropy is
S = π
p
−D(ψ) = π
2
p
τABC (ψ). (2.8)
5
From this expression we see that the entropy of such black holes can be related to a tripartite entanglement measure, namely the
three-tangle. Notice, however, these are not three-qubit states, in the conventional sense. First of all, the amplitudes are real and
unnormalized. Moreover, the charges should be also quantized, hence the amplitudes should be integer. To cap all this, for BPS
solutions, for which half of the supersymmetry is conserved, D(ψ) is negative [28].
However, the apparent issue of unnormalized states is not serious since SLOCC transformations do not preserve the norm
in any case. As far as the reality of the amplitudes is concerned, one can regard the three-qubit states as real versions of the
usual qubits called rebits [71]. In this case the SLOCC group should be modified accordingly to three copies of GL(2, R).
Restricting to determinant one transformations what we get is precisely the symmetry group of the ST U model at the classical
level, ie. SL(2, R)
⊗3
. After implementing the (quantum) constraint coming from the usual Dirac-Zwanziger charge quantization
the group we get is the U-duality group of the model namely SL(2, Z)
⊗3
.
Now let us have a look at the constraint D(ψ) < 0. It can be shown that we can relax this constraint as well, provided we
are willing to embark in the rich field of non-BPS black hole solutions [72, 73] for which D(ψ) > 0. Moreover, as discussed in
the paper of Kallosh and Linde [2] there are also solutions for which D(ψ) = 0. These are called small black holes, referring to
the fact that though they have vanishing Bekenstein-Hawking entropy, they can develop a nonvanishing entropy via higher-order
and quantum corrections [74]. The final result of these considerations is that the classification of entanglement types of three
rebits under the SLOCC group [SL(2, R)]⊗3
can be mapped to the classification of different types of black holes solutions in the
ST U model [2, 3, 59] and vice versa.
In summary: the formula for the macroscopic black hole entropy in the ST U model can be expressed in terms of the threetangle which is a triality and U-duality invariant tripartite measure of entanglement as
S =
π
2
p
τABC (ψ) = π
p
|D(ψ)| (2.9)
where |ψi is an unnormalized three-rebit state with amplitudes being the eight quantized charges. Cayley’s hyperdeterminant
is negative for BPS, and positive for non-BPS large black holes. These have nonzero horizon area and nonzero semiclassical
Bekenstein-Hawking entropy. For small black holes we have D(ψ) = 0.
The question left to be answered is whether such rebits can somehow be embedded into the realm of genuine complex threequbit states. Within the framework of conventional quantum information theory this problem has already been discussed [75].
In order to do this also in our black hole context we clearly have to see how other ingredients of the ST U model (namely the
complex scalar fields S, T and U) can be incorporated into the formalism. The introduction of such structures will be discussed
later.
3. E7 AND THE TRIPARTITE ENTANGLEMENT OF SEVEN QUBITS
3.1. Embedding the ST U model
Having discussed the ST U black hole entropy and its connection to three-qubit entanglement, the question now is whether we
can extend our considerations to more general charge configurations. The extremal spherically symmetric black hole solutions
in N = 8 supergravity [8, 9] are defined by 28 + 28 electric/magnetic charges and the entropy formula is given by the square
root of the quartic Cartan-Cremmer-Julia E7(7) invariant [9, 76, 77]
S = π
p
|I4| (3.1)
where the Cartan form
I4 = −Tr(xy)
2 +
1
4
(Trxy)
2 − 4 (Pfx + Pfy) (3.2)
depends on the 8 × 8 antisymmetric quantized charge matrices x and y. The 28 independent components of x and y correspond to electric and magnetic charges, respectively. From an M-theoretic point of view these charges originate from wrapping
configurations of membranes on the extra dimensions, as discussed in section 6.
An alternative (the Cremmer-Julia) form of this invariant is given in terms of the 8 × 8 complex central charge matrix Z
I4 = Tr(ZZ)
2 −
1
4
(TrZZ)
2 + 4(PfZ + PfZ) (3.3)
where the overbars refer to complex conjugation. The definition of the Pfaffian is
PfZ =
1
2
4 · 4! 
ABCDEF GHZABZCDZEF ZGH. (3.4)
6
The relation between the Cremmer-Julia and Cartan forms can be established by using the relation
ZAB = −
1
4
√
2
(x
IJ + iyIJ )(ΓIJ )AB (3.5)
where summation through the indices A, B is implied only for A < B. Here (ΓIJ )AB are the generators of the SO(8) algebra,
where (IJ) are the vector indices (I, J = 0, 1, . . . , 7) and (AB) are the spinor ones (A, B = 0, 1, . . . , 7). Triality of SO(8)
ensures that we can transform between its vector and spinor representations. A consequence of this is that we can also invert the
relation of (3.5) and express x
IJ + iyIJ in terms of the central charge matrix ZAB.
Let
x
01 + iy01 = −ψ7 − iψ0, x34 + iy34 = ψ1 + iψ6 (3.6)
x
26 + iy26 = ψ2 + iψ5, x57 + iy57 = ψ4 + iψ3
where the remaining components of x and y are set to zero. Then a calculation shows that
I4 = −D(ψ) (3.7)
where D(ψ) is Cayley’s hyperdeterminant of (2.3). This result suggests that we should be able to obtain the three-qubit interpretation of the ST U model as a consistent truncation of a larger entangled system living within our N = 8, D = 4 supergravity
theory.
By a transformation of the form Z 7→ U
tZU, where U ∈ SU(8), Z can be brought to the form
Zcanonical =


z1 0 0 0
0 z1 0 0
0 0 z3 0
0 0 0 z4

 ⊗ ε, (3.8)
where ε is the antisymmetric 2 × 2 matrix ε
12 = 1 and all four zj can be chosen to have the same phase, or three of the zi can
be chosen to be real [78]. Our choice of (3.6) can then be related to this canonical form as
z1 =
1
√
8
(−ψ7 + ψ1 + ψ2 + ψ4 + i(−ψ0 + ψ6 + ψ5 + ψ3)), z2 =
1
√
8
(−ψ7 − ψ1 + ψ2 − ψ4 + i(−ψ0 − ψ6 + ψ5 − ψ3))
where z3 and z4 is obtained from z2 by a cyclic permutation of the + sign. As a result of these considerations it can be shown
that the ST U truncation is a natural one related to the canonical form of the central charge matrix [79]. Can we interpret this
truncation as a one arising from some larger entangled system?
3.2. E7 in the cyclic representation
Our success with the three-qubit interpretation of the ST U model is clearly related to the underlying [SL(2, R)]⊗3
symmetry
group of the corresponding N = 2 supergravity which can be related to real states or rebits which also transform as the (2, 2, 2)
of the complex SLOCC subgroup [SL(2, C)]⊗3 of a three-qubit system. However, in the N = 8 context the symmetry group in
question is E7(7) which is not of the product form hence a qubit interpretation seems to be impossible. However, we know that
the 56 charges of the N = 8 model transform as the fundamental 56-dimensional representation of E7(7). We can try to arrange
these 56 charges as the integer-valued amplitudes of a reference state. However, 56 is not a power of 2 so the entanglement
of this reference state if it exists at all should be of unusual kind. A trivial observation is that 56 = 7 × 8 hence the direct
sum of seven copies of three-qubit state spaces produces the right count. Moreover, a multiqubit description is possible if the
complexification E7(C) contains the product of some number of copies of the SLOCC subgroup SL(2, C). Since the rank of
E7 is seven we expect that it should contain seven copies of SL(2, C) groups. Hence this 56-dimensional representation space
might be constructed as some combination of tripartite states of seven qubits. This construction is indeed possible [15, 16]. The
relevant decomposition of the 56 of E7(C) with respect to the [SL(2, C)]⊗7
subgroup is [15]
56 → (2, 2, 1, 2, 1, 1, 1) + (1, 2, 2, 1, 2, 1, 1) + (1, 1, 2, 2, 1, 2, 1)
+ (1, 1, 1, 2, 2, 1, 2) + (2, 1, 1, 1, 2, 2, 1) (3.9)
+ (1, 2, 1, 1, 1, 2, 2) + (2, 1, 2, 1, 1, 1, 2).
While this is clearly not a subspace of the 7-qubit Hilbert space, it is in fact a subspace of seven qutrits closed under SL(2, C)
⊗7 ⊂
SL(3, C)
⊗7
[15], and so admits a conventional interpretation despite the appearance of the direct sum. Let us now formally
7
replace the 2’s with 1’s, and the 1’s with 0’s, and form a 7 × 7 matrix by regarding the seven vectors obtained in this way as its
rows. Let the rows correspond to lines and the columns to points, and the location of a “1” in the corresponding slot correspond
to incidence. Then this correspondence results in the incidence matrix of the Fano plane in the cyclic, or Paley [55], realization.
Changing the roles of rows and columns we obtain the incidence structure of the dual Fano plane. Hence the multiqubit state we
are searching for is a state associated with the incidence geometry of the Fano plane (see Figure (1)).
6
7
2 1
3
4
5
7
6
5 4
3
2
1
7
6
4 5
3
2
1
7 6
5
4
3
1 2
FIG. 1: The Fano plane and its dual.
Let us reproduce here this incidence matrix with the following labelling for the rows (r) and columns (c)


r/c A B C D E F G
a 1 1 0 1 0 0 0
b 0 1 1 0 1 0 0
c 0 0 1 1 0 1 0
d 0 0 0 1 1 0 1
e 1 0 0 0 1 1 0
f 0 1 0 0 0 1 1
g 1 0 1 0 0 0 1


7→


aABD
bBCE
cCDF
dDEG
eEF A
fF GB
gGAC


(3.10)
where we also displayed the important fact that this labelling automatically defines the index structure for the amplitudes of
seven three-qubit states formed out of seven qubits A, B, C, D, E, F, G (Alice, Bob, Charlie, Daisy, Emma, Fred and George).
If we introduce the notation Vijk ≡ Vi ⊗ Vj ⊗ Vk where i, j, k ∈ {A, B, C, D, E, F, G} then the 56 of E7 denoted by H
decomposes as
H = VABD ⊕ VBCE ⊕ VCDF ⊕ VDEG ⊕ VEF A ⊕ VF GB ⊕ VGAC . (3.11)
Clearly this structure encompasses an unusual type of entanglement; entanglement is usually associated with tensor products,
however here we also encounter direct sums. One can regard the seven tripartite sectors as seven superselection sectors corresponding to seven different ST U truncations [15, 16]. This structure is usually referred to in the literature as the tripartite
entanglement of seven qubits. When the amplitudes are reinterpreted as quantized charges the elements of H are states associated to the incidence geometry of the Fano plane. In order to understand which amplitudes of the seven three-qubit states
correspond to electric, and magnetic charges we need to relate the amplitudes of the correspondence of (3.10) to the matrices
x
IJ and yIJ of the Cartan form of (3.2). Using the decimal labelling we obtain the so-called Cartan-Fano dictionary [59].
x
IJ =


0 −a7 −b7 −c7 −d7 −e7 −f7 −g7
a7 0 f1 d4 −c2 g2 −b4 −e1
b7 −f1 0 g1 e4 −d2 a2 −c4
c7 −d4 −g1 0 a1 f4 −e2 b2
d7 c2 −e4 −a1 0 b1 g4 −f2
e7 −g2 d2 −f4 −b1 0 c1 a4
f7 b4 −a2 e2 −g4 −c1 0 d1
g7 e1 c4 −b2 f2 −a4 −d1 0


(3.12)
8
y
IJ =


0 −a0 −b0 −c0 −d0 −e0 −f0 −g0
a0 0 f6 d3 −c5 g5 −b3 −e6
b0 −f6 0 g6 e3 −d5 a5 −c3
c0 −d3 −g6 0 a6 f3 −e5 b5
d0 c5 −e3 −a6 0 b6 g3 −f5
e0 −g5 d5 −f3 −b6 0 c6 a3
f0 b3 −a5 e5 −g3 −c6 0 d6
g0 e6 c3 −b5 f5 −a3 −d6 0


. (3.13)
As explained elsewhere the structure of these matrices is encoded into the structure constants of the dual Fano plane (see the
second of Figure 1) and the structure constants of the octonions [59]. One can now see that the choice of (3.6) corresponds to
identification of |ψi with the three-qubit state |ai with amplitudes aABD, A, B, D = 0, 1 built from the qubits of Alice, Bob and
Daisy, and the remaining 48 amplitudes are zero. This ST U truncation is just one of seven possibilities corresponding to the
three-qubit states |bi, . . . |gi. The quartic invariant I4 truncates to −D(a), · · · − D(g) in these seven possible cases. This relates
the black hole entropies of the seven possible ST U sectors to the corresponding three-tangles of the relevant charge states.
Concerning the seven possible ST U truncations it is important to realise that there is an automorphism α of order seven which
transforms cyclically the amplitudes a, b, . . . g of the relevant three qubit states into each other. Note, α transforms cyclically the
points 1, 2, . . . 7 of the dual Fano plane of Figure 1. One can find an 8 × 8 orthogonal matrix representation D(α) acting on the
central charge as Z 7→ D(α)ZDT
(α). It can be expressed [18] in terms of the “controlled not” (CNOT) operators [4] as
D(α) = (C12C21)(C12C31)C23(C12C31). (3.14)
It can be shown [18] that using Z as given by (3.5) with a convenient representation for the gamma matrices the effect of D(α)
is to rotate the seven groups of three-qubit amplitudes showing up in (3.12)-(3.13) cyclically.
This representation for the automorphism of order seven can be generalized [18, 59] to one for the full automorphism group
of the Fano plane which is P SL2(7). Moreover, it turns out that P SL2(7) can also be represented on the 28 charges regarded
as composites of electric and magnetic ones with their incidence geometry corresponding to the Coxeter graph [18]. This configuration shows up as a subgeometry of an object called the split-Cayley hexagon related to the incidence geometry of the real
three-qubit Pauli group [18, 57]. Now P SL2(7) can be embedded into the Weyl group W(E7), which is a subgroup of the full
U-duality group E7(Z) implementing electric-magnetic duality [80]. The fact that the Weyl-group of E7 is naturally connected
to three-qubit quantum gates was first emphasized by Planat and Kibler [81]. For a recent elaboration on this connection with
a description of W(E7) and three qubits in terms of symplectic transvections [57] see the paper of Cherchiai and van Geemen
[58].
3.3. E7 and the Hamming code
Let us now see yet another realization of the tripartite entanglement of seven qubits living inside E7. This realization is related
to a famous error correcting code: the Hamming code. As a starting point let us consider the matrix of the three-qubit discrete
Fourier transformation i.e. the tensor product H ⊗ H ⊗ H of three Hadamard gates where
H ≡
1
√
2

1 1
1 −1

. (3.15)
Delete now the first column of the matrix H ⊗ H ⊗ H and replace the −1s with 0s in the remaining 8 × 7 matrix. Alternatively
we can replace the +1s with 0s and the −1s with 1s. Then we obtain the following matrices which are complements of each
other


1 1 1 1 1 1 1
0 1 0 1 0 1 0
1 0 0 1 1 0 0
0 0 1 1 0 0 1
1 1 1 0 0 0 0
0 1 0 0 1 0 1
1 0 0 0 0 1 1
0 0 1 0 1 1 0


,


0 0 0 0 0 0 0
1 0 1 0 1 0 1
0 1 1 0 0 1 1
1 1 0 0 1 1 0
0 0 0 1 1 1 1
1 0 1 1 0 1 0
0 1 1 1 1 0 0
1 1 0 1 0 0 1


. (3.16)
9
e
f
g
b
d
C
E
G A F
B
c a
D
FIG. 2: The Hadamard labelling convention for the points and lines of the Fano plane.
One can then regard the rows of these matrices as seven binary digit codewords encoding messages of four digits. For this
purpose let us now regard the first, second and fourth digits as check digits. The remaining ones are the message digits. Hence
for example the codeword (0, 1, 0, 1, 0, 1, 0) encodes the message 0010 and the check digits are 011. If we would like to send
four message bits through a noisy channel we can encode our 16 possible 4 digit message bits into our 16 seven digit long
codewords as discussed above. Let us suppose that the noisy channel has the effect of flipping just one of the seven bits. The
recipient would like to know whether the seven bit sequence has been corrupted or not. Moreover, if it is corrupted she would like
to correct it unambiguously. In order to see that she can perform this task just notice that all of our codewords differ from each
other in at least three digits. If we define the Hamming distance between two codewords as the number of places in which the
codewords differ we see that all pairs of our codewords have distance at least three. Now if one error is made in the transmission
then the received binary sequence will still be closer to the origial one than to any other. As a result the received sequence can
be unambiguously corrected by chosing the codeword from the list which is the closest to it.
Now our aim is to demonstrate that the two matrices of (3.16) related to the codewords of the Hamming code encode another
version of the tripartite entanglement of seven qubits and the structure of the Lie-algebra of E7. Let us first use the first of the
two matrices of (3.16) as the incidence matrix of yet another copy of the Fano plane in the Hadamard parametrization [55]. For
this purpose write the incidence matrix with the following labelling for the rows (r) and columns (c)


r/c A B C D E F G
a 0 1 0 1 0 1 0
b 1 0 0 1 1 0 0
c 0 0 1 1 0 0 1
d 1 1 1 0 0 0 0
e 0 1 0 0 1 0 1
f 1 0 0 0 0 1 1
g 0 0 1 0 1 1 0


7→


aBDF
bADE
cCDG
dABC
eBEG
fAF G
gCEF


(3.17)
where this labelling automatically defines the index structure for the amplitudes of seven three-qubit states formed out of seven
qubits A, B, C, D, E, F, G. This convention also fixes the labelling of lines and points of the Fano plane, see Figure 2.
To the points again we associate qubits and to the lines three-qubit systems with vector spaces VBDF , VADE, . . . VCEF . A
list of these three-qubit Hilbert spaces Hσ , σ ∈ Z3
2 − (000) is given by the correspondence

H001 H010 H011 H100 H101 H110 H111
↔

VBDF VADE VCDG VABC VBEG VAF G VCEF 
.
Now we switch to a new ordering of the spaces Hσ according to the rule (1, 2, 3, 4, 5, 6, 7) →
((100),(010),(110),(001),(101),(011),(111)) which is the reverse binary labelling. This yields our definition for the
representation space of the 56 of E7 in terms of the spaces Hσ as
H = VABC ⊕VADE ⊕ VAF G ⊕ VBDF ⊕ VBEG ⊕ VCDG ⊕ VCEF . (3.18)
In order to shed some light on the possibility of describing also the structure of the Lie-algebra of E7 in terms of data provided
by the Hamming code let us consider the second matrix of (3.16).
The Lie-algebra of E7 has 133 dimensions. We clearly have sl(2)⊕7
as a subalgebra of dimension 7 × 3 = 21. These 21
generators act on H of (3.18) via the well known action of the SLOCC subgroup. To define the remaining 112 generators and
their action on H we consider the complements of the lines of the Fano plane of Figure 2. These seven sets of four points form
seven quadrangles. Since we have already attached to the points of the Fano plane qubits, and this assignment automatically
10
defined our three-qubit states corresponding to the lines, it then follows that the quadrangles define seven four-qubit states. They
form the 112 dimensional complex vector space
W ≡ VDEF G ⊕ VBCF G ⊕ VBCDE ⊕ VACEG ⊕ VACDF ⊕ VABEF ⊕ VABDG (3.19)
which we can use as the space of E7 generators not belonging to the SLOCC subalgebra. Notice that since the complements of
the quadrangles are lines that can be associated to seven three-qubit states one can label each of these 16 dimensional spaces as
W001, W010, . . . W111.
Let us denote the basis vectors of the corresponding four-qubit spaces in the computational base as (TACEG, . . . , TABDG).
A clear indication that we are on the right track for defining the e7 algebra via four-qubit states comes from the possibility of
defining the Lie-bracket on W using,
[TACEG, TBC0F G0 ] = Φ(ACEG, BC0F G0
)εCC0εGG0TABEF (3.20)
where in this example the pair CG is common to both quadrangles, ACEG and BCF G. It can be shown that the explicit form
for Φ is arising from the octonionic multiplication rule that is in turn also encoded into the Hamming code via the structure
of the Fano plane. Adding also the 21 generators of the SLOCC group as an extra vector space W000 one can show that after
introducing the 133 dimensional vector space W ≡ W000 ⊕ W the Lie bracket can be extended using the obvious commutators.
Denoting this extended bracket by [·, ·] one can show [55, 82, 83]
e7 = (W, [ ]). (3.21)
As we see W has a deep connection with the division algebra of octonions. In technical terms e7, as a vector space, has an
octonionic grading [82].
Using this formalism based on the Hamming code one can show that the generators of e7 can be written as combinations of
tripartite entanglement transformations [16, 55]. Some of them are of SLOCC form (those operating in the diagonal blocks),
while others generate correlations between the different tripartite sectors. One can also show that the representation theoretic
details are entirely encoded in a so-called (7, 3, 1) design and its complementary (7, 4, 2) one [55], which correspond to the two
matrices of (3.16) and are related to lines and quadrangles of the smallest finite projective plane: the Fano plane. Moreover,
these designs are described in a unified form via the nontrivial codewords of the Hamming code of (3.16). The Hamming code
in turn is clearly related to the Hadamard matrix (3.15) which is the discrete Fourier transform on three-qubits. We will see in
later sections that such Hadamard transformations on three-qubits also play a role in obtaining a nice characterisation of BPS
and non-BPS solutions of the ST U truncation. This suggests that black hole solutions of more general type might be understood
in a framework related to error correcting codes.
3.4. The structure of the E7 symmetric black hole entropy formula
We have already discussed Cartan’s quartic invariant (3.2) well-known from studies concerning SO(8) supergravity [9, 76, 77].
I4 is the singlet in the tensor product representation 56 × 56 × 56 × 56. Its explicit form in connection with stringy black
holes with their E7(7) symmetric area form [77] is given either in the Cremmer-Julia form [9] in terms of the complex 8 × 8
central charge matrix Z or in the Cartan form [76] in terms of two real 8 × 8 ones x and y containing the quantized electric and
magnetic charges of the black hole. Let us now present its new form in terms of the 56 amplitudes of our seven qubits [15]. In
the Hadamard representation of (3.18) its new expression is
I4 =
1
2
(a
4 + b
4 + c
4 + d
4 + e
4 + f
4 + g
4
) +
2[a
2
b
2 + b
2
c
2 + c
2
d
2 + d
2
e
2 + e
2
f
2 + f
2
g
2 + g
2
a
2 +
a
2
c
2 + b
2
d
2 + c
2
e
2 + d
2
f
2 + e
2
g
2 + f
2
a
2 + g
2
b
2 +
a
2
d
2 + b
2
e
2 + c
2
f
2 + d
2
g
2 + e
2
a
2 + f
2
b
2 + g
2
c
2
]
+8[aceg + bcfg + abef + defg + acdf + bcde + abdg]. (3.22)
Here we have for example
bcde = ε
A1A3 ε
B3B4 ε
C2C3 ε
D1D2 ε
E1E4 ε
G2G4 bA1D1E1
cC2D2G2 dA3B3C3
eB4E4G4
.
The remaining terms can be described in a unified manner by employing the following definition. Let us consider for example
the two three-qubit states |di and |bi with amplitudes dABC and bADE made of five different qubits A, B, C, D, E with qubit A
as the common one. For this situation we define
d
2
b
2 ≡ Q(d, b) = ε
A1A3 ε
B1B2 ε
C1C2 ε
A2A4 ε
D3D4 ε
E3E4 dA1B1C1 dA2B2C2
bA3D3E3
bA4D4E4
.
11
bADE AFG
eBEG
g
CEF
f
aBDF
dABC
cCDG
FIG. 3: The dual Fano plane. To its points now we attached three qubit states with the representative amplitudes indicated. To
the lines we associate the common qubits these tripartite states share.
In this notation
d
4 ≡ Q(d, d) = −2D(d)
i.e. −2 times the usual expression for Cayley’s hyperdeterminant.
Another important observation is that the terms occurring in (3.22) can be understood using the dual Fano plane. To see
this note that the Fano plane is a projective plane hence we can use projective duality to exchange the role of lines and planes.
Originally we attached qubits to the points, and tripartite sysems to the lines of the Fano plane. Now we take the dual perspective,
and attach the tripartite states to the points and qubits to the lines of the dual Fano plane see Figure 3. In the ordinary Fano plane
the fact that three lines intersect in a unique point correspondeds to the fact that any three entangled tripartite systems share a
unique qubit. In the dual perspective this entanglement property corresponds to the geometric one that three points are always
lying on a unique line. For example let us consider the three points corresponding to the tripartite states with amplitudes d, b,
and f. Looking at Figure 3 these amplitudes define the corresponding points lying on the line dbf. This line is defined by the
common qubit these tripartite states share namely qubit A.
In the dual Fano plane we have seven points, with seven tripartite states attached to them. The corresponding entanglement
measures are proportional to seven copies of Cayley’s hyperdeterminant, then in I4 we have the terms a
4
, b4
, c4
, d4
, e4
, f 4
and
g
4
. We also have seven lines with three tripartite states on each of them. We can group the 21 terms of the form a
2
b
2
etc. into
seven groups associated to such lines. They describe the pairwise entanglement between the three different tripartite systems
(sharing a common qubit). For example for the line dbf we have the terms b
2d
2
, d
2f
2
and b
2f
2 describing such pairwise
entanglements. Finally we have seven quadrangles (as complements to the lines) with four entangled tripartite systems giving
rise to the last seven terms in I4.
Apart from immediately identifying the seven different ST U truncations, the form of (3.22) has many other virtues. One of
them is that we can easily understand some of the nontrivial truncations and as an extra bonus we can also quickly realize their
finite geometric meaning. As an example let us consider the decomposition of the 56 of E7
56 → (2, 12) ⊕ (1, 32) (3.23)
with respect to the maximal subgroup SL(2, C) × SO(12, C). Notice that the (2, 12) part of the representation space H consists
of the amplitudes of the form


dABC
bADE
fAF G

 ∈ H(2,12) ≡ VABC ⊕ VADE ⊕ VAF G = VA ⊗ (VBC ⊕ VDE ⊕ VF G) (3.24)
and the (1, 32) part of the ones


aBDF
eBEG
cCDG
gCEF

 ∈ H(1,32) ≡ VBDF ⊕ VBEG ⊕ VCDG ⊕ VCEF . (3.25)
We see that the (2, 12) space consists of all the amplitudes sharing qubit A in common, and the (1, 32) all those excluding qubit
A.
12
It is also clear that by writing our representation space as
VADE ⊕ VA ⊗ (VBC ⊕ VF G) ⊕ VD ⊗ (VBF ⊕ VCG) ⊕ VE ⊗ (VBG ⊕ VCF ). (3.26)
one can easily understand the decomposition
(2, 12) ⊕ (1, 32) → (2, 2, 2, 1) ⊕ (2, 1, 1, 8v) ⊕ (1, 2, 1, 8s) ⊕ (1, 1, 2, 8s) (3.27)
with respect to the inclusion SL(2) × SL(2) × SL(2) × SO(4, 4) ⊂ SL(2) × SO(6, 6).
Let us discuss the meaning of the (2, 12) truncation in the black hole context. In this case the corresponding groups are
real, hence in the supergravity approximation we have SL(2, R) × SO(6, 6). We have in this case 2 × 12 charges. In the
quantum theory they are integer valued and the U-duality group is broken to SL(2, Z) × SO(6, 6, Z). The groups SL(2, Z) and
SO(6, 6, Z) are the S and T duality transformations of toroidally compactified type IIA string theory [11]. For the black hole
solutions in the corresponding models one can obtain entropy formulae that are truncations of (3.22) with integer amplitudes.
Since we have seven lines in the dual Fano plane such truncations can be obtained in seven different ways. As a particular
truncation one can take for example the line dbf in the dual Fano plane. The relevant truncation of I4 interpreted as a measure
of pure state entanglement one can take
τ
(3)
3 = 2|b
4 + d
4 + f
4 + 2(b
2
d
2 + d
2
f
2 + b
2
f
2
)| (3.28)
where the notation τ
(3)
3
indicates that now we have three tripartite states. Now we write the state corresponding to the line dbf
in the form
|ψi =
X
ABCDEF G=0,1
|Ai ⊗ (dABC |BCi + bADE|DEi + fAF G|F Gi). (3.29)
This notation clearly displays that qubit A is entangled with the remaining pairs (BC)(DE)(F G). Recalling that this state
transforms as the (2, 12) of SL(2) × SO(6, 6) we can write,
|ψi =
X
Aµ
ψAµ|Ai ⊗ |µi, A = 0, 1, µ = 1, 2, . . . 12. (3.30)
Introducing the notation
p
µ ≡ ψ0µ =


d0BC
b0DE
f0F G

 , qµ ≡ ψ1µ =


d1BC
b1DE
f1F G

 . (3.31)
In these variables for τ
(3)
3 we get the following expression
τ
(3)
3 = 4|(pp)(qq) − (pq)
2
| (3.32)
where the scalar products above are defined with respect to the 12 × 12 block-diagonal matrix containing three copies of ε ⊗ ε.
Now in the black hole analogy p
µ and q
µ are integer and the measure of entanglement in (3.28) can be related to the black hole
entropy [84]
S =
π
2
q
τ
(3)
3
(3.33)
coming from the truncation of the N = 8 theory with E7(7)(Z) symmetry to N = 4 supergravity coupled to 6 vector multiplets
with SL(2, Z) × SO(6, 6, Z) U-duality. From the string theoretical point of view this sector describes the NS-NS charges. Note,
that in the cyclic representation of (3.11) the formula above can also be reinterpreted as Cayley’s hyperdeterminant over the
imaginary quaternions [59]. For a similar discussion of the (1, 32) truncation of I4 and its interpretation as an entanglement
measure featuring the 32 so called R-R charges we refer the reader to the literature [59].
4. E6 AND THE BIPARTITE ENTANGLEMENT OF THREE QUTRITS
4.1. The Octonions and the cubic invariant
In quantum information one can consider entangled states representing quantum systems with more than two states (qubits).
Apart from qubits the simplest objects to consider are entangled three-state systems called qutrits. A qutrit is an element of
13
C
3
and the corresponding SLOCC group acting on it is GL(3, C). The entanglement measures for such systems should come
from relative invariants under the action of the multipartite local SLOCC group. For example as the simplest relative SLOCC
invariant for a two-qutrit state of the form
|ψi =
X
A,B=0,1,2
ψAB|Ai ⊗ |Bi (4.1)
one can take the determinant Det(ψ) of the 3 × 3 matrix ψAB. This quantity is obviously a relative invariant which is invariant
under the the SL(3, C)×SL(3, C) subgroup of two-qutrit SLOCC transformations. The classification of two-qutrit states is very
simple. Different SLOCC classes are labelled by the rank of the 3 × 3 matrix ψAB.
Based on our experience of relating special entangled systems built from few real qubits (or rebits) to the structure of black
hole entropy formulae for D = 4 supergravity theories with N = 8, 4, 2 supersymmetries the question now is the following: can
we find entangled systems of real qutrits that can be related to black hole entropy formulae of other kind? This generalization is
indeed possible, provided we consider black hole, and black sring solutions in five dimensions [17]. Moreover, we can then also
use these structures in the complex domain, as new entanglement measures of some hypothetical entangled system.
In order to see how these structures arise let us recall that magic N = 2, D = 5 supergravities [37–39, 59] coupled to 5, 8, 14
and 26 vector multiplets with symmetries SL(3, R), SL(3, C), SU?
(6) and E6(−26) can be described by Jordan algebras of 3×3
Hermitian matrices with entries taken from the reals, complexes, quaternions and octonions. It is also known that in these cases
we have black hole solutions that have cubic invariants whose square roots yield the corresponding black hole entropy [85].
Moreover, we can also replace in these Jordan algebras the division algebras by their split versions. For example, in the case of
split octonions we arrive at the N = 8, D = 5 supergravity [86] with 27 Abelian gauge fields transforming in the fundamental
of E6(6). In this theory the corresponding black hole solutions have an E6(6)(Z) symmetric entropy formula [59, 87, 88]. It is
also important to note that the magic N = 2 supergravities associated with the reals, complexes and quaternions can be obtained
as consistent reductions of the N = 8 theory [85] based on the split octonions. On the other hand, the N = 2 supergravity based
on the division algebra of the octonions is exceptional since it cannot be obtained from the split octonionic N = 8 theory by
truncation.
Since in all these cases the black hole entropy is given in terms of a cubic invariant, to relate them to entangled systems of
some kind we need to first understand the structure of these invariants.
An element of a magic cubic Jordan algebra can be represented as a 3 × 3 Hermitian matrix with entries taken from a division
algebra A, i. e. R, C, H or O. Explicitly, we have
J3(Q) =


q1 Qv Qs
Qv q2 Qc
Qs Qc q3

 qi ∈ R, Qv,s,c ∈ A (4.2)
where an overbar refers to conjugation in A. These charge configurations describe electric black holes of the N = 2,
D = 5 magic supergravities [37–39, 59]. In the octonionic case the superscripts of Q refer to the fact that the fundamental
27-dimensional representation of the U-duality group E6(−26) decomposes under the subgroup SO(8) to three 8-dimensional
representations (vector, spinor and conjugate spinor connected by triality) plus three singlets corresponding to the qi
, i = 1, 2, 3.
A general element in this case is of the form Q = Q0 + Q1e1 + · · · + Q7e7, where the imaginary units e1, e2, . . . , e7 satisfy
the rules of the octonionic multiplication table. The norm of an octonion is QQ = (Q0)
2 + · · · + (Q7)
2
. The real part of an
octonion is defined as Re(Q) = 1
2
(Q + Q). The magnetic analogue of J3(Q) is obtained by replacing Q with P referring now
to the magnetic charges. J3(P) describes black strings related to the previous case by electric-magnetic duality.
The black hole entropy is given by the cubic invariant
I3(Q) = q1q2q3 − (q1Q
cQc + q2Q
sQs + q3Q
vQv) + 2Re(Q
vQ
sQ
c
) (4.3)
as
S = π
p
I3(Q) (4.4)
and for the black string we get a similar formula with I3(Q) replaced by I3(P).
In the spit octonionic case Os the norm is defined as
QQ = (Q0)
2 + (Q1)
2 + (Q2)
2 + (Q3)
2 − (Q4)
2 − (Q5)
2 − (Q6)
2 − (Q7)
2
(4.5)
and the group preserving the cubic invariant of the corresponding Jordan algebra is E6(6), which decomposes similarly under
SO(4, 4). This is the case of N = 8 supergravity with duality group E6(6) [89]. In the quantum theory the black hole/string
charges become integer-valued and the relevant 3×3 matrices are defined over the integral octonions and integral split octonions,
respectively. The U-duality groups are in this case broken to E6(−26)(Z) and E6(6)(Z). In all these cases the entropy formula is
given by (4.3)–(4.4), with the norm given by either the usual one or its split analogue (4.5).
14
4.2. Qutrits and the cubic invariant
Since all the N = 2 magic, aside from the octonionic case, supergravities can be obtained as consistent truncations of the
N = 8 split-octonionic case, let us consider the cubic invariant I3 of (4.3) with the U-duality group E6(6). Let us also consider
the decomposition of the 27-dimensional fundamental representation of E6(6) with respect to its [SL(3, R)]⊗3
subgroup,
E6(6) ⊃ SL(3, R)A × SL(3, R)B × SL(3, R)C (4.6)
under which
27 → (3
0
, 3, 1) ⊕ (1, 3
0
, 3
0
) ⊕ (3, 1, 3). (4.7)
The above-given decomposition gives the bipartite entanglement of three-qutrits interpretation [17, 59] of the 27 of E6(6). Just
as the tripartite entanglement of seven qubits was not a subspace of seven qubit, clearly this is not a subspace of the three
qutrits. However, it is a subspace of three 7-dits closed under [SL(3, C)]⊗3 ⊂ [SL(7, C)]⊗7
[17], and so once again admits
a conventional interpretation despite the appearance of the direct sum. Neglecting the details, all we need is three 3 × 3 real
matrices a, b and c with the index structure
a
A
B, bBC , cCA, A, B, C = 0, 1, 2 (4.8)
where the upper indices are transformed according to the (contragredient) 3
0
and the lower ones by 3. The explicit dictionary
between the qutrit amplitudes a, b and c above and the components of the Jordan algebra as given in (4.2) can be found in the
literature [19, 59].
Now the new expression for the cubic invariant I3 of (4.3) is [17]
I3 = DetJ3(Q) = a
3 + b
3 + c
3 + 6abc. (4.9)
Here
a
3 =
1
6
εA1A2A3
ε
B1B2B3 a
A1
B1 a
A2
B2 a
A3
B3
, abc =
1
6
a
A
Bb
BC cCA (4.10)
with similar expressions for b
3
and c
3
. Notice that the terms like a
3 produce just the determinant of the corresponding 3 × 3
matrix. Since each determinant contributes 6 terms, altogether we have 18 terms from the first three terms in (4.9). The fourth
term contains 27 terms hence altogether I3 contains precisely 45 terms. This observation will be of importance for setting up a
finite geometric interpretation [19] of the structure of I3.
The qutrits giving rise to this nice interpretation are again real. After quantization the amplitudes a, b and c are integer, and
the cubic invariant I3 is an E6(6)(Z) invariant.
4.3. The qubic invariant, qutrits and generalized quadrangles
A finite generalized quadrangle of order (s, t), usually denoted GQ(s, t), is an incidence structure S = (P, B,I), where P and
B are disjoint (non-empty) sets of objects, called respectively points and lines, and where I is a symmetric point-line incidence
relation satisfying the following axioms [90]: (i) each point is incident with 1 + t lines (t ≥ 1) and two distinct points are
incident with at most one line; (ii) each line is incident with 1 + s points (s ≥ 1) and two distinct lines are incident with at most
one common point; and (iii) if x is a point and L is a line not incident with x, then there exists a unique pair (y, M) ∈ P × B
for which xIMIyIL; from these axioms it readily follows that |P| = (s + 1)(st + 1) and |B| = (t + 1)(st + 1).
Given two points x and y of S one writes x ∼ y and says that x and y are collinear if there exists a line L of S incident with
both. For any x ∈ P denote x
⊥ = {y ∈ P|y ∼ x} and note that x ∈ x
⊥; obviously, |x
⊥| = 1 + s + st. Given an arbitrary
subset A of P, the perp(-set) of A, A⊥, is defined as A⊥ =
T
{x
⊥|x ∈ A}.
Here we shall be concerned with generalized quadrangles having lines of size three, GQ(2, t). From the above-given restrictions one readily sees that these are of three distinct kinds, namely GQ(2, 1), GQ(2, 2) and GQ(2, 4). GQ(2, 1) is a grid of
9 points on 6 lines. GQ(2, 2) is the smallest thick generalized quadrangle, also known as the “doily.” It is the pentagon-like
object shown within Figure 4. The pairs of numbers clearly show its duad construction. This quadrangle is endowed with 15
points/lines, with each line containing 3 points and, dually, each point being on 3 lines. The last case in the hierarchy is GQ(2, 4),
which possesses 27 points and 45 lines, with lines of size 3 and 5 lines through a point. One of its constructions goes as follows.
One starts with the duad construction of GQ(2, 2), adds 12 more points labelled simply as 1, 2, 3, 4, 5, 6, 1
0
, 2
0
, 3
0
, 4
0
, 5
0
, 6
0
and
defines 30 additional lines as the three-sets {a, b0
, {a, b}} of points, where a, b ∈ {1, 2, 3, 4, 5, 6} and a 6= b. This process is
diagrammatically illustrated, after Polster [91], in Figure 4.
15
6’
6
5’
5
56
25
1
45
4’
36
2’
12
5
14
5’
35
13
24
1’
16
3
56
6
46
2
34
3’
15
6’
26
4
23 FIG. 4: A diagrammatic illustration of the structure of the generalized quadrangle GQ(2, 4) after Polster [91]. In both the
figures, each picture depicts all 27 points (circles). The top picture shows only 19 lines (line segments and arcs of circles) of
GQ(2, 4), with the two points located in the middle of the doily being regarded as lying one above and the other below the
plane the doily is drawn in. 16 out of the missing 26 lines can be obtained by successive rotations of the figure through 72
degrees around the center of the pentagon. The bottom picture shows a couple of lines which go off the doily’s plane; the
remaining 8 lines of this kind are again got by rotating the figure through 72 degrees around the center of the pentagon.
The structure of the generalized quadrangle GQ(2, 4) nicely encapsulates the structure of the cubic invariant I3 up to signs
[19]. Recall that the number of lines (45) matches the number of terms in the explicit expression of the cubic invariant of (4.9).
Writing out explicitly I3 one can deduce the labelling for GQ(2, 4) described in Figure 5.
Notice that the three two-qutrit states of (4.8) partition the 27 points of GQ(2, 4) to 3 disjoint grids, i. e. GQ(2, 1)s. The 27
lines corresponding to the terms of Tr(abc) of (4.9) are of the type like the one a
1
2b
22c21, and the 3 × 6 = 18 terms are coming
from the three 3 × 3 determinants a
3
, b3
, c3
. These terms are of the form b
20b
02b
11. One can check that each of 45 lines of
GQ(2, 4) correspond to exactly one monomial of (4.9).
It is well-known that the automorphism group of the generalized quadrangle GQ(2, 4) is the Weyl group [90] W(E6) of order
51840. This group is a subgroup of the U-duality group E6(6)(Z). For an explicit realization of this subgroup in a quantum
information theoretic setting see [19]. The cubic invariant is also connected to the geometry of smooth (non-singular)) cubic
surfaces [82]. It was Elie Cartan who first realized [92] that the 45 monomials of our cubic form stabilized by W(E6) are in
correspondence with the tritangent planes of the cubic.
4.4. Geometric hyperplanes and truncations
A geometric hyperplane H of a point-line geometry Γ(P, B) is a proper subset of P such that each line of Γ meets H in
one or all points [53]. The only type of hyperplanes featured in GQ(2, 4) are doilies (we have 36 of them) and perp sets (their
number is 27). Moreover, GQ(2, 4) also contains 3 × 40 = 120 grids. However, these are not its geometric hyperplanes [93].
16
c22
c21
c20
c12
c11
c10
c02
c01 c00
b
12
b
20
b
22
b
11
b
10
b
02
b
01
b
00 b
21
a
2
2
a
2
1
a
2
0
a
1
2
a
1
1
a
1
0
a
0
2
a
0
1
a
0
0
FIG. 5: A qutrit labelling of the points of GQ(2, 4). Three different colours (online only) are used to illustrate a triple of grids
partitioning the point set.
(This is quite different from the GQ(2, 2) case, where grids are geometric hyperplanes.) Though they are not hyperplanes, they
have an important property: there exits 40 triples of them, each partitioning the point set of GQ(2, 4).
A decomposition of E6(6) directly related to a doily as a geometric hyperplane sitting inside GQ(2, 4) is the following one
[59, 94]
E6(6) ⊃ SL(2, R) × SL(6, R) (4.11)
under which
27 → (2, 6) ⊕ (1, 15). (4.12)
One can show that under this decomposition I3 schematically factors as
I3 = Pf(A) + u
T Av, (4.13)
where u and v are two six-component vectors and Pf(A) is the Pfaffian of an antisymmetric 6 × 6 matrix with 15 independent
components. Clearly the decomposition above featuring the doily is nicely mapped to the duad construction of GQ(2, 4), see
Figure 4.
The next important type of subconfiguration of GQ(2, 4) is the grid. The decomposition underlying this type of subconfiguration is the one given by (4.6). It is also obvious that the 40 triples of pairwise disjoint grids are intimately connected to the
40 different ways we can obtain a qutrit description of I3. Note that there are 10 grids which are geometric hyperplanes of a
particular copy of the doily of GQ(2, 4). This is related to the fact that the quaternionic magic case with 15 charges can be
truncated to the 9 charge complex case.
The second type of hyperplanes we should consider are perp-sets. Perp-sets are obtained by selecting an arbitrary point and
considering all the points collinear with it. Since we have five lines through a point, any perp set has 1 + 10 = 11 points. A
decomposition which corresponds to perp-sets is thus of the form [59]
E6(6) ⊃ SO(5, 5) × SO(1, 1) (4.14)
under which
27 → 161 ⊕ 10−2 ⊕ 14. (4.15)
This is the usual decomposition of the U-duality group into the T duality and S duality. It is interesting to see that the last term
(i. e. the one corresponding to the fixed/central point in a perp-set) describes the NS five-brane charge. Notice that we have five
17
lines going through this fixed point of a perp-set. These correspond to the T
5 used to compactify type II string theory to five
dimensions. The two remaining points on each of these 5 lines correspond to 2 × 5 = 10 charges. They correspond to the 5
directions of KK momentum and the 5 directions of fundamental string winding. In this picture the 16 charges not belonging to
the perp-set correspond to the 16 D-brane charges. Notice that we can get 27 similar truncations based on the 27 possible central
points of the perp-set.
4.5. Three-qubit operators and the cubic invariant
In the previous subsections we managed to understand the structure of the cubic invariant giving rise to the black hole entropy
of five dimensional black holes and black strings in terms of qutrits. Now we show that interestingly there is a dual way of
understanding I3 using the real three-qubit Pauli group [19]. This way of looking at I3 provides a geometric framework for
understanding the connection between the d = 4 and d = 5 duality groups i.e. E7(7)(Z) and E6(6)(Z).
Let us define the real three qubit Pauli operators by introducing the notation [18] X ≡ σ1, Y = iσ2 ,and Z ≡ σ3; here,
σj , j = 1, 2, 3 are the usual 2×2 Pauli matrices. Then we can define the real operators of the three-qubit Pauli group [4, 54, 58] by
forming the tensor products of the form ABC ≡ A⊗B⊗C that are 8×8 matrices. All possible combinations of these operators
of the form ±ABC make up the real Pauli group, a set of 128 matrices endowed with the usual matrix multiplication. Notice
that operators containing an even number of Y s are symmetric and those containing an odd number of Y s are antisymmetric.
From the 64 possible combinations of the form ABC we have 36 symmetric matrices and 28 antisymmetric.
From the set of antisymmetric matrices let us chose the seven element subset
(g1, g2, g3, g4, g5, g6, g7) = (IIY, ZY X, Y IX, Y ZZ, XY X, IY Z, Y XZ) (4.16)
satisfying the relation {ga, gb} = −2δab, a, b = 1, 2, . . . 7. These operators form the generators of a seven-dimensional
Clifford algebra. The remaining 21 antisymmetric operators are of the form 1
2
[ga, gb]. They generate an so(7) algebra. We relate
these matrices to the generators of SO(8) using
− Γ
0a = g0a ≡ ga, −Γ
ab = gab ≡
1
2
[ga, gb]. (4.17)
We can make use of these three-qubit operators for expanding the N = 8 central charge ZAB as in (3.5).
Note that the decomposition
E7(7) ⊃ E6(6) × SO(1, 1) (4.18)
under which
56 → 1 ⊕ 27 ⊕ 270 ⊕ 1
0
(4.19)
describes the relation between the D = 4 and D = 5 duality groups [77, 87, 95–98]. In order to connect the qutrit and three-qubit
operator pictures we assign to one of the three-qubit operators a special status
Ω = IIY = g1. (4.20)
Now we use the N = 8 central charge parametrized as in (3.5) and look at the structure of the cubic invariant. It can be also be
written in the alternative form [78]
I3 = −
1
48
Tr(ΩZΩZΩZ). (4.21)
In order to get the correct number of components, we impose the constraints [85]
Tr(ΩZ) = 0, Z = ΩZΩ
T
. (4.22)
The first of these restricts the number of antisymmetric matrices to be considered in the expansion of Z from 28 to 27. The
second constraint is the usual reality condition which restricts the 27 complex expansion coefficients to 27 real ones. The group
theoretical meaning of these constraints is the expansion of the N = 8 central charge in an USp(8) basis, which is appropriate
since USp(8) is the automorphism group of the N = 8, D = 5 supersymmetry algebra.
It is easy to see that the reality constraint yields for ΩZ the form
ΩZ = S + iA ≡ x
jkg1jk + i(y0jg1j − y1jgj ). (4.23)
18
Performing standard manipulations, we get
I3 = −
1
48
(Tr(SSS) − 3Tr(SAA)). (4.24)
Hence, with the notation
A
jk ≡ x
j+1k+1, uj ≡ y1j+1, vj ≡ y0j+1, j, k = 1, 2, . . . , 6, (4.25)
the terms of (4.24) give rise to the form of (4.13). Notice also that the parametrization
u
T =

−c21, −a
2
1, −b
01
, −a
0
1, c01, b21
, vT =

b
10
, −c10, a1
2, c12, b12, a1
0

(4.26)
A =


0 c02 b
22 −c00 a
1
1 b
02
c02 0 a
0
0 b
11 c22 −a
0
2
−b
22 −a
0
0 0 a
2
0 b
20 c11
c00 −b
11 −a
2
0 0 c20 a
2
2
−a
1
1 −c22 −b
20 −c20 0 −b
00
−b
02 a
0
2 −c11 −a
2
2 b
00 0


(4.27)
yields for I3 its qutrit version of (4.9).
4.6. Mermin squares
At this point it is instructive to have a look again at the finite geometric structure of I3. The careful reader might have noticed
that there is one important issue we have not clarified yet. We have established a connection between the qutrit interpretation and
the structure of the generalized quadrangle GQ(2, 4). However, our labelling of the points of GQ(2, 4) by the real 3×3 matrices
a, b and c serving as qutrit amplitudes did not manage to take care of the signs of the 45 terms showing up in I3. It is easy to
see that no distribution of charges for these amplitudes is available matching the structure of I3 and the incidence structure of
GQ(2, 4) at the same time.
The reason for this is very simple. According to Figure 5 the points of GQ(2, 4) can be split into three grids. Moreover,
according to (4.9) the relevant part of I3 answering a particular grid is just the 3 × 3 determinant of the corresponding two-qutrit
state. The structure of this determinant is encapsulated in the structure of the corresponding grid. We can try to arrange the
9 amplitudes in a way that the 3 plus signs for the determinant should occur along the rows and the 3 minus signs along the
columns. But this is impossible since multiplying all of the nine signs “row-wise” yields a plus sign, but “column-wise” yields
a minus sign.
Readers familiar with Bell-Kochen-Specker type theorems ruling out noncontextual hidden variable theories may immediately
suggest that if we have failed to associate signs with the points of the grid, what about trying to use noncommutative objects
instead? More precisely, we can try to associate objects that are generally noncommuting but that are pairwise commuting along
the lines of the grid. This is exactly what is achieved by using Mermin squares [56, 99, 100]. Mermin squares are obtained by
assigning pairwise commuting two-qubit Pauli matrices to the lines of the grid in such a way that the naive sign assignment does
not work, but we get the identity operators with the correct signs by multiplying the operators row- and column-wise.
However, we have merely 16 real two-qubit Pauli operators up to sign, which is simply not enough to label the 27 points of
our GQ(2, 4). Hence we are forced to try the next item in the line: namely some subset of the real three-qubit Pauli group. Let
us recall the duad labelling of GQ(2, 4) as discussed in Figure 4. According to this a natural noncommutative labelling for the
27 points of GQ(2, 4) is the following. Let us remove the special operator Ω from the 28 antisymmetric ones. Then set up the
correspondence between the points of Figure 4 and the remaining operators as
{1
0
, 2
0
, 3
0
, 4
0
, 5
0
, 6
0
} ↔ {g2, g3, g4, g5, g6, g7}, {1, 2, 3, 4, 5, 6} ↔ {g12, g13, g14, g15, g16, g17} (4.28)
{12, 13, 14, 15, 16, 23, 24, 25, 26} ↔ {g23, g24, g25, g26, g27, g34, g35, g36, g37} (4.29)
{34, 35, 36, 45, 46, 56} ↔ {g45, g46, g47, g56, g57, g67} (4.30)
i. e., by shifting all the indices of gIJ not containing 0 or 1 by −1 we get the duad labels.
However, in order for this noncommutative labelling of GQ(2, 4) to represent a generalization of a Mermin square: (i) the
operators on each line should be pairwise commuting and (ii) at the same time their products (not depending on the order) should
19
YYI
ZYZ
XII
XYX
IYY
YIX
XYY
IYX YIY
IYZ
YXY
XXI
ZYY
ZYX
XZI
YZX
ZZI -YXX YZY
YIZ
ZXI
YZZ
ZII
YXZ
IXI
XYZ
IZI
+ +
+ + +
+
+
+
+
+
+
+
+ +
+
-
-
-
-
-
-
-
-
-
-
-
FIG. 6: An illustration of the non-commutative labelling of the points of GQ(2, 4). For better readability of the figure, the sign
of an operator is placed above the latter.
produce the identity operator up to sign. It is easy to check that the noncommutative labelling above fails to satisfy these criteria
[19].
Luckily this is easily remedied. Notice that our special operator Ω of (4.20) commutes with all of the operators in (4.29)-
(4.30). Hence we can multiply the operators of (4.29)-(4.30) by Ω from either side. One can then check that the resulting
labelling, with 12 antisymmetric and 15 symmetric operators, now satisfies the criteria required by a genuine generalization of a
Mermin square. In summary for a Mermin-like noncommutative labelling for GQ(2, 4): use (4.28), and for the remaining points
the new labels
{12, 13, 14, 15, 16, 23, 24, 25, 26} = {g123, g124, g125, g126, g127, g134, g135, g136, g137}, (4.31)
{34, 35, 36, 45, 46, 56} = {g145, g146, g147, g156, g157, g167}. (4.32)
Using the explicit form of the 8 × 8 matrices ga of (4.16), we get three-qubit operators with a natural choice of signs as
non-commutative labels for the points of GQ(2, 4). This is displayed in Figure 6.
Let us now recall (4.21), (4.23) and (4.4). These formulae relate our considerations based on Mermin squares to the structure
of the black hole entropy. The expression in (4.23) clearly shows that the charges are expansion coefficients of ΩZ with
respect to basis vectors that are precisely our noncommutative labels for GQ(2, 4). Hence employing the simple criteria (i)
and (ii) for constructing Mermin square-like configurations for the generalized quadrangle GQ(2, 4) lead us naturally to a finite
geometric understanding of the structure of the black hole entropy formula. Recall that for GQ(2, 1) (the grid) we have an
ordinary Mermin square with entropy formula related to the determinant as and entanglement measure for a two qutrit system,
for GQ(2, 4) (the doily) we have a Mermin square-like configuration with entropy related to the Pfaffian (see (4.13)). These
observations put our considerations on the structure of the D = 5 semiclassical black hole entropy into a nice unified picture
based on “Mermin-squares” associated to generalized quadrangles of type GQ(2, t). We note in closing that there are other
interesting subconfigurations of finite geometries called ovoids that can be associated to Mermin pentagrams [99, 101]. Their
possible interpretation within the framework of the BHQC is unclear.
20
5. ST U BLACK HOLES AND ATTRACTORS.
5.1. The ST U model
In the previous section we saw how the structure of the macroscopic Bekenstein-Hawking entropy is encoded into entanglement measures of several qubits and qutrits. Apart from the BHQC contributing to our understanding of structural issues
concerning black-hole entropy in quantum information theoretic terms, the desire for an entanglement based understanding for
issues of dynamics also arose. In this section we would like to discuss results connected to the dynamics of the well-known
attractor mechanism [24–26] in the special case of the ST U model [27, 28].
Theories such as the ST U model arise in string theory, whose low energy limit is described by two derivative supergravity
theories involving massless fields of spins ≤ 2. We consider the effective action for these fields to leading order in the string
coupling constant and the inverse tension. Since these string theories (and M-theory) live in ten (eleven) spacetime dimensions
we have to deduce the four dimensional massless spectrum by compactification of the extra dimensions. This process is effected
by decomposing the 10-dimensional fields according to harmonic forms determined by the cohomology of the extra dimensions.
Thus, the geometric data of these spaces gives rise to extra fields in the low energy effective four dimensional theory. Among
these fields especially important are the so-called moduli, massless scalar fields describing the fluctuation of the shape and size
of the extra dimensions. The space of deformation parameters of “size and shape” is called the moduli space. The scalar fields
in the four-dimensional spacetime manifold take values in this space.
The massless spectrum of string theories also contains Maxwell-like fields described by differential forms. Like the familiar
Maxwell field, which is a one-form coupled to the world-line of point-like objects, these (p+ 1)-form fields couple to the worldvolumes of extended objects called p-branes. In the low energy effective four-dimensional picture such objects also give rise to
Maxwell fields (U(1) gauge fields) with their couplings depending on the scalar (moduli) fields.
As we have already mentioned the low energy four-dimensional actions are supergravity theories implying that accompanying
the bosonic fields, namely the metric, the scalar fields and the Maxwell fields, are their fermionic counterparts. Supersymmetry
transformations mix the fermionic and bosonic fields. Since our main concern here is finding the classical black hole solutions
we can restrict our attention merely to the bosonic part of the Lagrangian by setting the fermionic fields to zero. Nevertheless
we shall be primarily concerned with solutions that preserve some fraction of the supersymmetry. In other words they admit covariantly constant (Killing) spinors. These solutions will be called supersymmetric or BPS (Bogolmolny, Prasad, Summerfield).
The ST U model is a rigid N = 2 supergravity model in D = 4, coupled to three vector multiplets. The D = 4, N = 2
supergravity multiplet contains the metric (graviton), two spin-3/2 fermions (gravitini) and one spin-1 gauge potential Aµ, the
so-called “graviphoton”. The vector multiplets each consist of one gauge potential, two spin-1/2 fermions (gaugini) and a single
complex scalar field. In summary, the bosonic sector is precisely of the form we discussed above. Namely it contains the fourdimensional spacetime metric gµν, three complex scalar fields z
j
, j = 1, 2, 3, and 4 U(1) vector fields AI
µ with field strengths
F
I
µν where I = 0, 1, 2, 3. Sometimes the three complex scalars are denoted by the letters S, T and U, hence the name of the
model.
There are a number of different ways of obtaining the ST U model from string or M-theory compactifications [27]. For
example, when type IIA string theory is compactified on a six torus T
6
(or equivalently when M-theory is compactified on a T
7
)
one recovers N = 8 supergravity in D = 4 with 28 vectors and 70 scalars. The moduli space is the coset space E7(7)/ SU(8).
This theory with an on shell U-duality symmetry E7(7) is already familiar from our considerations of the tripartite entanglement
of seven qubits. There we saw that the ST U model is a consistent N = 2 truncation of this N = 8 model. We have seven
equivalent ST U truncations corresponding to the seven points of the dual Fano plane. One may also obtain the ST U model
directly by orbifold compactification [68]. This version comes with an additional four hypermultiplets and is the one obtained
by truncating the Fano plane from 7 lines to one. These hypermultiplets will not play a role in the present paper, however.
It is therefore not surprising that the study of ST U black hole solutions is very important. For example, the single-center
1/2-BPS solutions of the ST U model with non-zero Bekenstein-Hawking entropy may be embedded in the 1/8-BPS solutions
with non-zero Bekenstein-Hawking entropy of the N = 8 model. This implies that in order to generate the most general solution
one has to act with and SU(8) transformation rotating the 4+4 charges of the STU model associated with the 4 U(1) gauge fields
to the 28 + 28 charges of the N = 8 theory. In the language of group theory this process is encapsulated in (3.27). The charges
of the ST U model correspond to a singlet of SO(4, 4) and transform as a three-qubit state, i.e. a (2, 2, 2) under [SL(2, Z)]⊗3
.
Although in the ST U model we have just 6 real (3 complex) scalars one can generate generic values of the scalars via applying
an E7(7) transformation. Thus in many ways, the ST U model serves as a basic building block.
21
5.2. ST U black holes as four-qubit systems
5.2.1. Timelike dimensional reduction of the ST U Lagrangian
The bosonic part of the action of the ST U model is
S =
1
16π
Z
d
4x
p
|g|{−R
2
+ Gij
∂µz
i
∂νz
j
g
µν
+ (ImNIJF
I
· FJ + ReNIJF
I
· ?F
J
)} (5.1)
Here ?F refers to the Hodge-dual of the two-form F and F · F = FµνF
µν. The manifold of the scalar fields for the ST U
model is [SL(2, R)/ U(1)]⊗3
. In the following we will denote the three complex scalar fields as
z
j ≡ x
j − iyj
, j = 1, 2, 3, yj > 0. (5.2)
With these definitions the metric on the scalar manifold (moduli space) is
Gij =
δij
(2y
i)
2
. (5.3)
The metric above can be derived from the Kahler potential ¨
K = − log(8y1y2y3) (5.4)
as Gij = ∂i∂jK. For the ST U model the scalar dependent vector couplings ReNIJ and ImNIJ take the following form
νIJ ≡ ReNIJ =


2x1x2x3 −x2x3 −x1x3 −x1x2
−x2x3 0 x3 x2
−x1x3 x3 0 x1
−x1x2 x2 x1 0

 (5.5)
µIJ ≡ ImNIJ = −y1y2y3


1 + 
x1
y1
2
+

x2
y2
2
+

x3
y3
2
−
x1
y
2
1
−
x2
y
2
2
−
x3
y
2
3
−
x1
y
2
1
1
y
2
1
0 0
−
x2
y
2
2
0
1
y
2
2
0
−
x3
y
2
3
0 0 1
y
2
3


(5.6)
Our aim is to describe stationary solutions of the Euler-Lagrange equations arising from the ST U action (5.1) in an entanglement
based language.
It is well-known that the most general ansatz for stationary solutions in four dimensions is [102]
ds2 = −e
2U
(dt + ω)
2 + e
−2U habdxa
dxb
(5.7)
F
I = dA
I = d(ξ
I
(dt + ω) + A
I
) (5.8)
where a, b = 1, 2, 3 correspond to the spacial directions. The quantities U, ξ
I
, AI
a
, ωa and hab are regarded as 3D fields, i.e. the
ansatz above corresponds to dimensional reduction to D = 3 along the timelike direction. In achieving this we have chosen the
gauge such that the Lie-derivative of AI with respect to the timelike Killing vector vanishes, and have chosen coordinates such
that the isometry corresponding to this Killing vector is just a (time) translation. In this case the quantities in (5.7-5.8) depend
only on x
a
, a = 1, 2, 3.
After performing the dimensional reduction to D = 3 our starting Lagrangian of (5.1) takes the following form [102, 103]
L = L1 + L2 + L3 (5.9)
where
L1 = −
1
2
√
hR[h] + dU ∧ ?dU +
1
4
e
−4U
(dσ + ˜ξIdξI − ξ
I
d
˜ξI ) ∧ ?(dσ + ˜ξJ dξJ − ξ
J
d
˜ξJ ) (5.10)
22
L2 = Gij
dzi ∧ ?dz
j
(5.11)
L3 =
1
2
e
−2U µIJ dξI ∧ ?dξJ +
1
2
e
−2U µ
IJ (d
˜ξI − νIKdξK) ∧ ?(d
˜ξJ − νJLdξL
). (5.12)
Here the new (axionic) scalars σ and ˜ξI come from dualizing ω and AI by [102]
d
˜ξI ≡ νIJ dξJ − e
2U µIJ ? (dAJ + ξ
J
dω) (5.13)
dσ ≡ e
4U
? dω + ξ
I
d
˜ξI − ˜ξIdξI
. (5.14)
Note also that here the exterior derivative is understood on the spatial slice with local coordinates x
a
, a = 1, 2, 3.
The dimensionally reduced Lagrangian L can be written in the nice form of 3-dimensional gravity coupled to a nonlinear
sigma model defined on the spatial slice with target manifold [104] M3 = SO(4, 4)/[SL(2, R)]⊗4 with the Lagrangian
L = −
1
2
√
hR[h] + gmn∂aΦ
m∂
aΦ
n
(5.15)
where Φ
m, m = 1, 2, . . . 16 refers to the scalar fields: U, σ, ξI
,
˜ξI , zj
, z
j with I = 0, 1, 2, 3 and j = 1, 2, 3. Here the line element
on M3 defines gmn as ds2
M3 = gmndΦ
mdΦ
n with the explicit form
1
4
ds2
M3 = Gij
(z, z)dzi
dz
j + dU2 +
1
4
e
−4U
(dσ + ˜ξIdξI − ξ
I
d
˜ξI )
2
+
1
2
e
−2U
h
µIJ dξI
dξJ + µ
IJ (d
˜ξI − νIKdξK)(d
˜ξJ − νJLdξL
)
i
. (5.16)
5.2.2. The line element as a four-qubit measure
We have seen that in the 3D picture the moduli space is the coset M3 = SO(4, 4)/ SL(2, R)
⊗4
. Due to the presence of
SL(2, R)
⊗4 which is a subgroup of the real SLOCC group GL(2, R)
⊗4 one should be tempted to try a four-qubit reformulation
incorporating all the quantities of the ST U model.
In order to do this note that our coset can be locally parametrized by 16 independent quantities. These are the 6 quantities
(xj , yj ), j = 1, 2, 3 coming from the scalar fields of (5.2), the 8 potentials ξ
I
,
˜ξI , the NUT potential [105] σ defined by (5.14)
and the warp factor U showing up in the metric ansatz of (5.7). We introduce new quantities
ζ
I ≡
√
2ξ
I
,
˜ζI =
√
2
˜ξI , x0 ≡ σ, y0 ≡ e
φ = e
2U
. (5.17)
Then in the Iwasawa parametrization [32] we can describe our coset by the matrix V
V =

M3 ⊗ M2 0
0 M1 ⊗ M0
  1 −ζg
ζ
T
g 1 +
1
2∆

. (5.18)
Here
Mα ≡
1
√yα

1 −xα
0 yα

α = 0, 1, 2, 3 (5.19)
∆ = 
ζ
(0)
· ζ
(0) ζ
(0)
· ζ
(1)
ζ
(0)
· ζ
(1) ζ
(1)
· ζ
(1)
ε ⊗

0 1
0 0
. (5.20)
Here the SL(2) × SL(2) invariant · product of two four component vectors is defined with respect to the 4 × 4 matrix g = ε ⊗ ε,
with ε defined as in (3.8). The 4-component vectors ζ
(0) and ζ
(1) are just the first and third columns of the matrix ζ defined as
ζ ≡


ζ0000 ζ0001 ζ0010 ζ0011
ζ0100 ζ0101 ζ0110 ζ0111
ζ1000 ζ1001 ζ1010 ζ1011
ζ1100 ζ1101 ζ1110 ζ1111

 =


−˜ζ0 0
˜ζ1 0
˜ζ2 0 ζ
3 0
˜ζ3 0 ζ
2 0
ζ
1 0 ζ
0 0


(5.21)
23
and 1 is the 4 × 4 identity matrix.
Using the coset representative V the line element on M3 is given by the formula [32, 104]
ds2 = Tr(P)
2
(5.22)
where
P ≡
1
2
(dVV−1 + η(dVV−1
)
T
η) (5.23)
and the involution compatible with our conventions is
η =

I ⊗ I 0
0 −I ⊗ I

. (5.24)
Let us introduce a four-qubit state which is a differential form on the symplectic torus determined by the Wilson lines
|Ψi = (M3 ⊗ M2 ⊗ M1 ⊗ M0)|dζi. (5.25)
Using this we obtain for the line element on M3 the following form
ds2
M3 =
X
3
j=1
dx2
j + dy2
j
y
2
j
+
(dx0 − w)
2 + dy2
0
y
2
0
− ||Ψ||2
(5.26)
where ||Ψ||2 ≡ hΨ|Ψi, and
w =
1
2
(ζ
I
d
˜ζI − ˜ζIdζI
). (5.27)
Looking at the expression at (5.25) we see that |Ψi is on the real SLOCC orbit of |dζi which determines the orbit type. It is
useful to embed this real state in a complex state, using the Hadamard gate appearing in (3.15) and the phase gate
P =

i 0
0 1
, (5.28)
by defining
|Ψˆ i = (H ⊗ H ⊗ H ⊗ H)(P ⊗ P ⊗ P ⊗ P)(M3 ⊗ M2 ⊗ M1 ⊗ M0)|dζi. (5.29)
Note, this new 4-qubit state is now on the SLOCC, i.e. [GL(2, C)]⊗4
, orbit. It can be shown [32] that the amplitudes of this state
depend only on the following four quantities and their conjugates
E0 =
√
2e
K
2 −UXI
(NIJ dζJ − d
˜ζI ), Ej = 2i
√
2yj e
−U
f
I
j
(N IJ dζJ − d
˜ζI ) (5.30)
well known from special Kahler geometry [24, 25, 106]. Here ¨
f
I
1 = e
K
2 D1XI = e
K
2 (∂1 + (∂1K))XI = e
K
2
1
z1 − z1


1
z1
z2
z3

 , (5.31)
where XI = (1, z1, z2, z3)
T
, K = − log(y1y2y3) and NIJ is defined by (5.5-5.6). The line element is then given by,
ds2
M3 =
X
3
α=0
(eαeα − EαEα) = X
3
α=0
dzαzα
y
2
α
− ||Ψˆ ||2
. (5.32)
Here eα =
−i
yα
dzα are the right invariant one forms with dz0 = (dx0 − w) − idy0 and dzj = dxj − idyj .
Notice that according to (5.21) the four-qubit state |dζi which determines the orbit type of |Ψˆ i is very special. In particular,
though written in a four-qubit form, it contains merely 8 nonzero amplitudes reminiscent of a three-qubit state. This special
structure is due to the special status of the fourth SL(2, R), the so called Ehlers group [107], associated with the fourth qubit.
Moreover, the only quantities which play any role in |Ψˆ i are given by (5.30). In order to incorporate the information contained
24
in the right-invariant forms eα we introduce yet another four-qubit state which already contains all 16 real quantities associated
to our coset. Neglecting the details [32] this state is given by
|Λi =
X
a3,a2,a1,a0=0,1
Λa3a2a1a0
|a3a2a1a0i (5.33)
with amplitudes
Λ =


Λ0000 Λ0001 Λ0010 Λ0011
Λ0100 Λ0101 Λ0110 Λ0111
Λ1000 Λ1001 Λ1010 Λ1011
Λ1100 Λ1101 Λ1110 Λ1111

 ≡


−E0 −e0 −e1 −E1
e2 E2 E3 e3
e3 E3 E2 e2
−E1 −e1 −e0 −E0

 . (5.34)
This state is of central importance for the considerations of the following sections. It is a complex four-qubit state satisfying the
reality condition
|Λi = (σ1 ⊗ σ1 ⊗ σ1 ⊗ σ1)|Λi, σ1 =

0 1
1 0
(5.35)
where σ1 is the bit flip gate of quantum information theory. It is straightforward to check that the subgroup of [SL(2, C)]⊗4
preserving the reality condition is [SU(1, 1)]⊗4
. Hence the admissible transformations are of the form
|Λi 7→ (S ⊗ S2 ⊗ S1 ⊗ S0)|Λi, S3, S2, S1, S0 ∈ SU(1, 1). (5.36)
The number of algebraically independent [SL(2, C)]⊗4
invariants is four [45]. We have a quadratic, two quartic, and one sextic
invariant. The structure and geometry of these invariants have been investigated in [46]. Now we observe that the quadratic fourqubit invariant [45] for our state |Λi is precisely the line element ds2
M3
ds2
M3 = −
1
2
ε
a3a
0
3 ε
a2a
0
2 ε
a1a
0
1 ε
a0a
0
0Λa3a2a1a0Λa
0
3
a
0
2
a
0
1
a
0
0
=
X
3
α=0
(eαeα − EαEα). (5.37)
This quadratic invariant is also a permutation invariant. However, the special role we have attached to the first qubit (associated
with the Ehlers group) obviously breaks this permutation invariance.
5.2.3. Conserved quantities. A three qubit reformulation.
Looking at the Lagrangian (5.15) we see that the second term describes geodesic motion on the target space M3 =
SO(4, 4)/[SL(2, R)]⊗4 with line element given by the quadratic four-qubit invariant (5.33). For pseudo-Riemann symmetric
target spaces, such as M3 = SO(4, 4)/[SL(2, R)]⊗4
, stationary spherically symmetric black hole solutions can be obtained as
geodesic curves on this target space. See, for example [108] and the references therein. Such geodesic curves are classified
in terms of the Noether charges of the solutions. Combining these results we can relate different black hole solutions to the
different SLOCC entanglement classes of four-qubits [22, 23, 32]. In order to set the stage for reviewing these results lets look
at the conserved quantities related to the Noether charge Q.
The 3-dimensiional U-duality group SO(4, 4) of the ST U model acts isometrically on our coset M3 by right multiplication
and yields a conserved Noether charge [104, 108, 109]
Q = V
−1PV (5.38)
where P and V are defined by (5.18) and (5.23). An analysis [32, 104] of the relevant parts of Q shows that we have the following
conseved quantities.
First of all we have the NUT charge
k = pσ =
dx0 − w
2y
2
0
. (5.39)
Here the notation pσ refers to the fact that when using the relevant part of the Lagrangian this quantity is canonically conjugated
to x0 ≡ σ. We also have 8 conserved quantities arranged within a conserved four-qubit state |Γi defined as
|Γi =
1
2
e
−2U
(N ⊗ I)|dζi − pσ( ⊗ I)|ζi (5.40)
25
with
N ≡ N3 ⊗ N2 ⊗ N1,  ≡ ε ⊗ ε ⊗ ε, Nα = MT
α Mα. (5.41)
Here we also displayed the special role of the qubit corresponding to the Ehlers group, facilitating an effective three-qubit picture.
The 8 conserved components as amplitudes of a four-qubit state are arranged as
Γ = 1
√
2


p
0 0 −p
1 0
−p
2 0 q3 0
−p
3 0 q2 0
q1 0 q0 0

 (5.42)
and are related to the usual charges of the ST U model. Comparing with (5.21) we see that only the Γlkj0 amplitudes are nonzero.
The momenta canonically conjugate to ζ
I
and ˜ζI [104] suggest that it is rewarding to introduce the new conserved quantity
|Γˆi ≡ |Γi + pσ( ⊗ I)|ζi (5.43)
One can then show that the Hamiltonian governing the dynamics of our 16 fields depending on the conserved charges is
H =
X
3
α=0
y
2
α(p
2
xα + p
2
yα
) − e
2U
hΓˆ|N −1 ⊗ I|Γˆi (5.44)
where N = N1 ⊗ N2 ⊗ N3.
For vanishing NUT charge k = pσ = 0 the second term is
e
2U VBH = e
2U
hΓ|N −1 ⊗ I|Γi = e
2U 1
2

p
I
qI


(µ + νµ−1ν)IJ −(νµ−1
)
J
I
−(µ
−1ν)
I
J
(µ
−1
)
IJ  p
J
qJ

(5.45)
which gives the usual expression for the Black Hole Potential VBH.
Now using (5.40) and (5.43) one can express |dζi hence an explicit formula for |Ψˆ i the discrete Fourier transformed state
(5.29) can be derived. Using HPMT −1 = V Sσ3 where
V ≡
1
√
2

i −1
i 1

, Sj ≡
1
√yj

yj 0
−xj 1

, j = 1, 2, 3 (5.46)
the 3-qubit part of |Ψˆ i can be written as |Ψˆ i3 ≡ i
√
2|χˆi where
|χˆi = e
U
(V ⊗ V ⊗ V )(S3 ⊗ S2 ⊗ S1)|γˆi. (5.47)
Here by virtue of (5.43)
|γˆi = (σ3 ⊗ σ3 ⊗ σ3)|Γi + pσ(σ1 ⊗ σ1 ⊗ σ1)|ζi. (5.48)
Equations (5.46)-(5.48) constitute the final result of our investigations. These expressions show that after performing the
timelike dimensional reduction of our starting Lagrangian, stationary black hole solutions can be characterized by a complex
three-qubit state |χˆi depending on the charges (electric, magnetic and NUT), the warp factor, the moduli and the potentials ζ
I
and ˜ζI . For nonvanishing NUT charge the SLOCC class of this state depends on the class of |γˆi of (5.48). If we assume also
spherical symmetry this class is a function of the radial coordinate. However, for vanishing NUT charge the SLOCC class is
entirely determined by the constant electric and magnetic charges. Moreover, in this special case a calculation shows that
||χˆ||2 = e
2U VBH (5.49)
i.e. for vanishing NUT charge the Black Hole Potential is given by the norm of the corresponding three-qubit state |ψi obtained
from |χi after removing the warp factor and putting pσ = 0 in (5.48). Notice that though our state |χˆi is complex it satisfies the
reality condition
χˆ111 = −χˆ
000, χˆ001 = −χˆ
110, χˆ010 = −χˆ
101, χˆ100 = −χˆ
011. (5.50)
26
5.3. Static spherically symmetric extremal solutions
In the next sections we would like to present an entanglement based understanding of weakly extremal solutions of the ST U
model. These are black hole solutions for which the spacial slices provided by the metric hab of (5.7) are flat [103, 104]. Single
centered black holes with spherical symmetry are of this type. In this case the dynamics of the moduli are decoupled from the
3D gravity and the metric ansatz can be chosen to be of the form
ds2 = −e
2U
(dt + ω) + e
−2U
(dr2 + r
2
(dθ2 + sin2
θdϕ) (5.51)
with the warp factor depending merely on r. It can be shown that now the equations of motion are equivalent to light-like
geodesic motion on M3 with the affine parameter τ =
1
r
. We have seen that due to the fact that M3 is a symmetric space there
is a number of conserved Noether charges associated with this geodesic motion. The most important ones are the electric and
magnetic charges p
I
and qI and the NUT charge k [104, 108, 109]. Static solutions are characterized by the vanishing of the
NUT charge i.e. k = 0. In this case the dynamics is described by the Lagrangian (or equivalently by the Hamiltonian of (5.44))
of a fiducial particle in the black-hole potential VBH of (5.45)
L(U(τ ), za
(τ ), z
a
(τ )) = 
dU
dτ 2
+ Gaa
dza
dτ
dz
a
dτ + e
2U VBH(z, z, p, q) (5.52)
with the constraint

dU
dτ 2
+ Gaa
dza
dτ
dz
a
dτ − e
2U VBH(z, z, p, q) = 0. (5.53)
Notice that the latter is just about the vanishing of the Hamiltonian of (5.44). Equivalently, the line element (5.32) is vanishing.
This is just another way of saying that our black hole solutions give rise to a light-like geodesic motion on M3. According to
(5.37) our constraint is also equivalent to the vanishing of an entanglement measure for the four-qubit state of (5.33).
Later we will need an alternative expression for VBH that can be given in terms of the central charge of N = 2 supergravity
[110–112]
VBH = ZZ + G
ij
(DiZ)(DjZ) (5.54)
where for the ST U model [70]
Z = e
K/2W = e
K/2
(q0 + z1q1 + z2q2 + z3q3 + z1z2z3p
0 − z2z3p
1 − z1z3p
2 − z1z2p
3
), (5.55)
Da is the Kahler covariant derivative ¨
DiZ = (∂i +
1
2
∂iK)Z (5.56)
and W is referred to as the superpotential.
Extremization of the effective Lagrangian (5.52) with respect to the warp factor and the scalar fields yields the Euler-Lagrange
equations
U¨ = e
2U VBH, z¨
i + Γi
jkz˙
j
z˙
k = e
2U
∂
iVBH. (5.57)
In these equations the dots denote derivatives with respect to τ =
1
r
. These radial evolution equations taken together with the
constraint (5.53) determine the structure of static, spherically symmetric, extremal black hole solutions in the ST U model. For
the more general stationary case with nonvanishing NUT charge (k 6= 0) the motion along ζ
I
,
˜ζI and σ does not decouple from
U and z
j
. In this case we obtain a generalization of (5.57). We will not consider solutions of such kind hence we will not give
the corresponding equations here.
We conclude that the radial evolution associated to stationary spherical symmetric black hole solutions of the D = 4 ST U
model can be described as geodesic motion in the moduli space M3 of the time-like reduced D = 3 theory. The four-qubit picture hinges on the enlargement of the D = 4 symmetry [SL(2, R)]⊗3
to the D = 3 symmetry SO(4, 4) containing [SL(2, R)]⊗4
as a subgroup. We are now in a position to see how the entanglement encoded in our state |Λi of (5.33) helps to classify static
spherically symmetric extremal single-centre black hole solutions in the ST U model.
27
5.4. Black hole solutions as entangled systems.
5.4.1. BPS solutions
Let us consider the four-qubit state |Λi of (5.33). In this subsection we will be interested in the sufficient and necessary
condition for the separability of its first qubit, labelled by a0 in (5.33). From our previous considerations it is clear that this
qubit has a special status. In quantum information theoretic terms separability of this qubit is equivalent to the condition that the
(unnormalized) 2 × 2 reduced density matrix %1 ≡ Tr1|ΛihΛ| represents a pure state. This density matrix is of the form
%1 =

hΛ0|Λ0i hΛ0|Λ1i
hΛ1|Λ0i hΛ1|Λ1i

, hΛa0
|Λa
0
0
i ≡ X
a3,a2,a1=0,1
Λa3a2a1a0Λa3a2a1a
0
0
. (5.58)
This is a pure state if and only if Det%1 = 0. Equivalently this condition is satisfied iff Λa3a2a10 = λΛa3a2a11. By virtue of the
reality condition of (5.35) we also have the constraint |λ| = 1. Using the definitions in (5.34) this means that
E0 = λe0, Ej = λej , |λ| = 1. (5.59)
Clearly now the constraint of (5.53) is satisfied, equivalently the quadratic four-qubit invariant is vanishing. A calculation also
shows that actually all of the four-qubit invariants are vanishing [32]. Such states are called nilpotent. It can be shown that such
states gives rise to a Noether charge Q of (5.38) which is a nilpotent matrix.
In order to link these considerations to the usual BPS black hole solutions we choose λ as
λ = −i
r
Z
Z
. (5.60)
In the language of supergravity the above condition on separability correspondes to the existence of Killing spinors characterizing
supersymmetric solutions [104]. These considerations give rise to the well-known attractor flow equations [24–26, 104]
U˙ = −e
U
|Z|, z˙
j = −2e
UG
jk
∂k
|Z|. (5.61)
These first order equations imply that the corresponding second order equations of (5.57) also hold.
Note, for weakly extremal solutions to be also extremal we also have to ensure that the solutions are smooth. To ensure this
one must fine tune the boundary conditions at spatial infinity so that the fiducial particle reaches the top of the potential hill
defined by VBH in infinite proper time and with zero velocity. In our case an analysis of the first order equations (5.61) shows
that this indeed can be achieved [113].
From this analysis we have learnt that the condition of separability for the first qubit for the four-qubit state |Λi taken together
with the special choice of (5.60) yields the first order attractor flow equations. Moreover, in this case |Λi is a nilpotent state.
This property of |Λi is related to the well-known nilpotency of the Noether charge Q [104, 108, 109]. An analysis of the explicit
form of these solutions will be given in Section 5.6.2.
5.4.2. Non-BPS solutions
As our first example of non-supersymmetric solutions let us discuss the separability properties of |Λi associated with the
remaining three qubits not playing a distinguished role. Here we chose to consider separability of the fourth qubit. An argument
similar to the one as given in the previous subsection shows that the sufficient and necessary condition of separability for this
qubit is that the first row of (5.34) is proportional to the third and the second is proportional to the fourth. Due to the reality
condition we again have |λ| = 1 and we get
E0 = −λe3, E1 = −λe2, E2 = −λe2, E3 = −λe0. (5.62)
Using the definitions of (5.30) these conditions take the explicit form
z˙0
y0
= λeU Z3,
z˙1
y1
= λeU Z2,
z˙2
y2
= λeU Z1,
z˙3
y3
= −λeU Z, (5.63)
where Zj ≡ DjZ as given by (5.56). Now for static solutions we again have no twist potential, x0 = 0, hence by choosing
λ = −i
s
Z3
Z3
(5.64)
28
we get
U˙ = −e
U
|Z3|, z˙
j = −2e
UG
jk
∂k
|Z3|. (5.65)
These expressions show that demanding separability for the fourth qubit taken together with the choice of (5.64) yields the first
order equations characterizing attractors with vanishing central charge [114].
Clearly similar considerations apply for issues of separability for the second and third qubits. The result will be similar sets
of equations with |Z3| replaced by |Z1| and |Z2|. This amounts to taking different forms for the so-called fake superpotential
[104]. Calculations again show that the four algebraically independent four-qubit invariants are zero, hence our considerations
on the nilpotency of |Λi familiar from the previous subsection still apply.
Let us now discuss a non-BPS solution with non-vanishing central charge. Obviously the vanishing of the quadratic four-qubit
invariant i.e. the (5.53) constraint can be satisfied in a number of different ways. Explicitly,
X
3
α=0
EαEα =
X
3
α=0
eαeα. (5.66)
For static solutions we have already remarked that e0 = e0, hence for BPS solutions (5.59)-(5.60) can be written in the form
Eα = λeα, i.e. Eα is related to eα via a special element of U(4) containing only phase factors λ in its diagonal. In the case of
non-BPS solutions with vanishing central charge these elements of U(4) are just permutation matrices combined with similar
phase factors and their conjugates. This structure is related to the separability of one of the qubits in the state |Λi.
In order to obtain states |Λi which are entangled and at the same time give rise to static spherically symmetric non-BPS black
hole solutions with non-vanishing central charge let us consider the following choice


E0
E1
E2
E3

 =
1
2i


1 1 1 1
1 1 −1 −1
1 −1 1 −1
1 −1 −1 1




e0
e1
e2
e3

 . (5.67)
Due to the unitarity of the relevant matrix (5.66) is satisfied moreover, one can show that none of the qubits can be separated
from the rest. However, we still have to satisfy the equations of motion (5.57). Let us illustrate that the choice of (5.67) indeed
gives rise to a solution of the latter equations. This solution is the non-BPS seed solution [115]. First recall the definition of the
three-qubit state |χˆi of (5.47) and denote the state with k = pσ = 0 by |χi. Then employ a discrete Fourier transformation,
|χ˜(τ )i = (H ⊗ H ⊗ H)|χ(τ )i. (5.68)
Now one can check that the amplitudes of χ˜ can be related to the derivatives of the moduli as [32]
χ˜000 =
i
2
x˙0
y0
, χ˜110 =
i
2
x˙1
y1
, χ˜101 =
i
2
x˙2
y2
, χ˜011 =
i
2
x˙3
y3
, (5.69)
χ˜111 =
1
4

y˙0
y0
−
y˙1
y1
−
y˙2
y2
−
y˙3
y3

, χ˜001 =
1
4

−
y˙0
y0
+
y˙1
y1
−
y˙2
y2
−
y˙3
y3

(5.70)
where the remaining amplitudes are given by a cyclic shift of the + sign. For static solutions we have vanishing NUT charge
and x0 = 0 hence the first of these equations reads χ˜000 = 0. Writing out explicitly the amplitudes χ˜jkl in terms of the moduli,
warp factor and the charges this constraint implies p
0 = 0. Hence our candidate for a non-BPS solution should have only seven
nonvanishing Fourier amplitudes and vanishing p
0
charge.
Let us now introduce the notation
y0 = e
φ0
, yj = e
φj
, β ≡ U −
1
2
(φ1 + φ2 + φ3), αj ≡ U +
1
2
φj (5.71)
with and j = 1, 2, 3. Now our equations take the form
χ˜111 =
1
2
β,˙ χ˜110 =
i
2
e
−φ1 x˙ 1, χ˜101 =
i
2
e
−φ2 x˙ 2, χ˜011 =
i
2
e
−φ3 x˙ 3 (5.72)
χ˜001 =
1
2
( ˙α1 − α˙ 2 − α˙ 3), χ˜010 =
1
2
( ˙α2 − α˙ 3 − α˙ 1), χ˜100 =
1
2
( ˙α3 − α˙ 1 − α˙ 2). (5.73)
29
With the further charge constraints qj = 0, q0 < 0, and p
1
, p2
, p3 > 0 one can see that the equations above are precisely the
ones found in the paper of Gimon et.al. [115] characterizing the seed solutions for the so-called D0 − D4 system. We remark in
closing that one can also verify by an explicit calculation that all of the four algebraically independent four-qubit invariants are
again vanishing. This means that the corresponding matrix Q of conserved charges is again nilpotent.
Let us give a brief summary of our results. The central object of our considerations was the complex 4-qubit state |Λi,
satisfying a reality condition. The amplitudes of this state of odd parity contain the right invariant one-forms eα, α = 0, 1, 2, 3.
On the other hand the 8 amplitudes of even parity are related to the 8 amplitudes of a 3-qubit state |χˆi. We have shown that the
state |Λi is connected to the line element on M3. We also realized that this expression for the line element is just the quadratic
4-qubit SL(2, C) invariant. After expressing the 8 amplitudes of the embedded 3-qubit state in terms of the conserved electric,
magnetic and NUT charges this invariant also has the physical interpretation as the extremality parameter.
Note that one of the qubits of the state |Λi was special. The separability properties of this special qubit are related to the
solution being BPS or non-BPS. We demonstrated within our formalism that static, extremal BPS and non-BPS-solutions with
vanishing central charge correspond to states for which one of the qubits is separable from the rest. On the other hand using
the non-BPS seed solution for nonvanishing central charge we have shown that |Λi in this case is entangled. We revealed
a connection between the classification of nilpotent states within the realm of quantum information theory and the similar
classification of nilpotent orbits. The details of this connection will be explored further in the next section.
5.5. Four-qubit entanglement from string theory
In the proceeding section it was shown how the time-like reduced ST U model may be naturally related to a four-qubit system,
rephrasing various important features of the black hole solutions in quantum information theoretic terms. In particular, certain
BPS and non-BPS spherically symmetric black hole solutions were related to (partially and totally) entangled four-qubit states.
Here, developing this correspondence, we will describe how the classification of all extremal, both single-centre and multi-centre,
black hole solutions provides a complete characterisation of the four-qubit entanglement classes.
The extremal black hole solutions are determined by the nilpotent orbits of the 3-dimensional U-duality group [104, 108,
109, 116, 117]. The nilpotent orbits are then related to the four-qubit entanglement classes through the Kostant-Sekiguchi
correspondence [22, 23, 32, 118, 119]. Using these tools we find that there are 31 four-qubit entanglement families, which
reduce to 9 under permutations of Alice, Bob, Charlie and Dave in agreement with the quantum information and mathematical
literature [120, 121].
An interesting new feature, first treated in [122, 123], of the four-qubit correspondence, which goes beyond the three-qubit
case, is the appearance of interacting multi-centre black hole solutions as will be described below.
Although two and three qubit entanglement is well-understood (see e.g. [14]), the literature on four qubits can be confusing
and seemingly contradictory, as illustrated in Table I. This is due in part to genuine calculational disagreements, and in part to
the use of distinct (but in principle consistent and complementary) perspectives on the criteria for classification.
TABLE I: Various results on four-qubit entanglement.
Paradigm Author Year Ref result mod perms result incl. perms
classes
Wallach 2004 [124] ? 90
Lamata et al 2006 [125] 8 genuine, 5 degenerate 16 genuine, 18 degenerate
Cao et al 2007 [126] 8 genuine, 4 degenerate 8 genuine, 15 degenerate
Li et al 2007 [127] ? ≥ 31 genuine, 18 degenerate
Akhtarshenas et al 2010 [128] ? 11 genuine, 6 degenerate
Buniy et al 2010 [129] 21 genuine, 5 degenerate 64 genuine, 18 degenerate
families
Verstraete et al 2002 [120] 9 ?
Chterental et al 2007 [121] 9 ?
String theory 2010 [22] 9 31
On the one hand, there is the “covariant” approach which distinguishes the SLOCC orbits by the vanishing or not of
[SL(2, C)]⊗n covariants/invariants. This philosophy is adopted for the 3-qubit case in [14, 33]. The analogous 4-qubit case
was treated, with partial results, in [130].
On the other hand, there is the “normal form” approach which considers “families” of orbits. An arbitrary state may be
transformed into one of a finite number of normal forms. If the normal form depends on some of the algebraically independent
SLOCC invariants it constitutes a family of orbits parametrised by these invariants. On the other hand, a parameter-independent
family contains a single orbit. This philosophy is adopted for the 4-qubit case in [120, 121]. There are four algebraically
independent SLOCC invariants [130]. Up to permutation of the four qubits, these authors found 6 parameter-dependent families
called Gabcd, Labc2
, La2b2
, La203⊕¯1
, Lab3
, La4
and 3 parameter-independent families called L03⊕¯103⊕¯1
, L05⊕¯3
, L07⊕¯1
, see
Table II.
30
TABLE II: The 9 ways of entangling four qubits
Verstraete/Chterental
Family Representative state
Gabcd
a+d
2
(|0000i + |1111i) + a−d
2
(|0011i + |0011i) + b+c
2
(|0101i + |1010i) + b−c
2
(|0110i + |1001i)
Labc2
a+b
2
(|0000i + |1111i) + a−b
2
(|0011i + |0011i) + c (|0101i + |1010i) + |0110i
La2b2 a (|0000i + |1111i) + b (|0101i + |1010i) + |0110i + |0011i
Lab3
a (|0000i + |1111i) + a+b
2
(|0101i + |1010i) + a−b
2
(|0110i + |1001i) +
√i
2
(|0001i + |0010i + |0111i + |1011i)
La4 a (|0000i + |0101i + |1010i + |1111i) + i|0001i + |0110i − i|1011i
La203⊕¯1
a (|0000i + |1111i) + |0011i + |0101i + |0110i
L05⊕¯3
|0000i + |0101i + |1000i + |1110i
L07⊕¯1
|0000i + |1011i + |1101i + |1110i
L03⊕¯1
03⊕¯1
|0000i + |0111i
To illustrate the difference between these two approaches, consider the separable EPR-EPR state (|00i+|11i)⊗(|00i+|11i).
Since this is obtained by setting b = c = d = 0 in Table II, it belongs to the Gabcd family, whereas in the covariant approach
it forms its own class. Similarly, a totally separable A-B-C-D state, such as |0000i, for which all covariants/invariants vanish,
belongs to the family Labc2
, which however also contains genuine four-way entangled states. These interpretational differences
were also noted in [125]. As we shall see, our black hole perspective lends itself naturally to the “normal form” framework.
In order to relate the extremal BH solutions to the entanglement classes of four qubits, we invoke the aforementioned KostantSekiguchi theorem [118, 119]. By applying the Kostant-Sekiguchi correspondence to the Cartan decomposition,
so(4, 4) = 4sl(2) ⊕ (2, 2, 2, 2) (5.74)
one can state that the nilpotent orbits of SO0(4, 4) acting on its adjoint representation, which classify the extremal black hole
solutions, are in one-to-one correspondence with the nilpotent orbits of [SL(2, C)]4
acting on its fundamental (2, 2, 2, 2) representation and, hence, with the classification of 4-qubit entanglement. Note furthermore that it is the complex qubits that appear
automatically, thereby relaxing the restriction to real qubits (sometimes called rebits) that featured in earlier versions of the
BH/qubit correspondence.
It follows that there are 31 nilpotent orbits for four qubits under SLOCC [22]. For each nilpotent orbit there is precisely one
family of SLOCC orbits since each family contains one nilpotent orbit on setting all invariants to zero. The nilpotent orbits
and their associated families are summarized in Table VIII [22], which is split into upper and lower sections according as the
nilpotent orbits belong to parameter-dependent or parameter-independent families.
5.5.1. Extremal black hole solutions and nilpotent orbits
In section 5 5.3 we saw how one can study the stationary black hole solutions of the ST U model by performing a time-like
dimensional reduction. The intuition is that since a strictly stationary spacetime by definition admits an everywhere time-like
Killing vector it can be dimensionally reduced to a 3-dimensional field theory. Solutions of the 3-dimensional theory then up-lift
to stationary solutions of its 4-dimensional parent theory, providing the ideal framework for the study of stationary 4-dimensional
black holes, as first demonstrated to great effect in [102].
For 4-dimensional supergravity theories with scalars φ living in a symmetric space M4 = G4/H4, where G4 is the U-duality
group and H4 its maximal compact subgroup we can exploit these group-theoretic structures to systematically characterise the
various classes of stationary black holes. Note, this includes all supergravity theories with N > 2 and a large class of N = 2
theories, including the Einstein-Maxwell theories such as the ST U model.
31
Performing a time-like reduction of such models leads to a theory of 3-dimensional gravity coupled to the 3-dimensional
scalars Φ through a nonlinear sigma model described by the Lagrangian,
L = −
1
2
√
hR[h] + gmn∂
aΦ
m∂
bΦ
nhab. (5.75)
The scalars Φ come not only directly from the 4-dimensional scalars, but also the metric and the 3-dimensional gauge fields
after dualization, which in turn originate from both the metric and the 4-dimensional gauge fields. This procedure is described in
detail for the ST U model in section 5 5.3. Einstein’s equations and equations of motion for the scalar fields derived from (5.75)
are given respectively by,
Rab −
1
2
habR = gmn∂aΦ
m∂bΦ
n −
1
2
habgmn∂cΦ
m∂
cΦ
n
(5.76)
and
∇a∇aΦ
m + Γm
np∂aΦ
n
∂
aΦ
p = 0. (5.77)
The 3-dimensional scalars Φ parametrize a pseudo-Riemannian symmetric space M3 = G3/H∗
3
, with line element given by the
scalar manifold metric gmn. Here, G3 is the 3-dimensional U-duality group and H∗
3
is the maximally non-compact real form
of H3(C), the complexification of the maximal compact subgroup H3 ⊂ G3. If we had perform instead a space-like reduction
we would have obtained the Riemannian symmetric space M3 = G3/H3. Such a model may be described in terms of a coset
representative V ∈ G3/H∗
3
,
V 7→ gV, g ∈ G3, V 7→ Vh(Φ), h ∈ H∗
3
, (5.78)
containing all the scalar degrees of freedom, as well as the three-dimensional metric hab, which carries no physical degrees of
freedom in three dimensions.
The Maurer-Cartan form V
−1dV decomposes as,
V
−1
dV = P + B, P = Padxa ∈ p, B = Badxa ∈ h
∗
3
, (5.79)
where
g3 = h
∗
3 ⊕ p, (5.80)
and g3, h
∗
3 denote the Lie algebras of G3, H∗
3
, respectively.
In this language the Einstein equation and the scalar equations of motion are respectively given by,
Rab −
1
2
habR = Tr PaPb, d ? P + [B, ?P] = 0 (5.81)
and the Bianchi identity gives
dB + B
2 = −P
2
, dP + [B, P] = 0. (5.82)
A few lines using the above shows
d ? VPV
−1 = 0, (5.83)
so we have a g3 valued Noether current ?VPV
−1
, which for a 2-cycle Σ defines a g3 valued Noether charge matrix,
Q =
1
4π
Z
Σ
?VPV
−1
. (5.84)
Restricting our attention to weakly extremal solutions, i.e. assuming the 3-dimensional spatial slice to be flat, from (5.76) we
have,
gmn∂aΦ
m∂bΦ
n = 0, (5.85)
or equivalently,
Tr PaPb = 0, (5.86)
32
so the moduli decouple from gravity. With these restrictions the solutions correspond to harmonics maps from R3/{xA} to M3,
where the xA, A = 1, . . . , k correspond to a finite set of removed points.
Further imposing spherical symmetry, focusing on single-centre solutions, the scalars will depend only on the radial coordinate
and solutions to (5.85) are given by null geodesics in M3 [102]. In this case the Noether charge Q ∈ g3 given in (5.84) will be
nilpotent. In general, an element X ∈ End(V ), where V is a finite dimensional complex vector space, is said to be semisimple if
its eigenvectors form a basis for V , in which case it is diagonalizable. An element X is said to be nilpotent if Xn = 0 for some
finite n. This definition naturally applies to the adjoint representation of Lie algebras,
ad : g 7→ End(g); X 7→ adX where adXY := [X, Y ]. (5.87)
An element X ∈ g is semisimple (resp. nilpotent) if adX is a semisimple (resp. nilpotent) endomorphism. Then the Jordan
Decomposition theorem says for any X ∈ End(V ) there exits a unique commuting pair Xs, Xn ∈ End(V ) such that X =
Xs + Xn, where Xs is semisimple and Xn is nilpotent.
A solution corresponding to a given null geodesic is precisely determined by the nilpotent conserved charge Q [108, 109, 116].
Since V 7→ gVh and P 7→ h
−1P h under U-duality, the Noether charge transforms according as Q 7→ gQg−1
. Consequently,
the physically distinct weakly extremal black hole solutions are classified in terms of the adjoint orbits,
OQ = G3 · Q := 
gQg−1

 g ∈ G3
	
, (5.88)
for Q nilpotent [109, 116]. We will refer to these simply as the nilpotent orbits of G3. Moreover the scalar momentum P will
lie in the intersection of OQ with the Lie algebra component p.
To summarise, the single-centre extremal black hole solutions are in one-to-one correspondence with the nilpotent orbits
of G3. Well not quite, one must still pay due diligence to the regularity of the solutions. A weakly extremal solution is not
necessarily a smooth extremal solution. In particular, it was recognised in [131] that regularity places a constraint on the degree
n of nilpotency of Q, i.e. the smallest n such that [adQ]
n = 0. This is a subtle matter in general, but for our case of interest, the
ST U model, it turns out we require Q3 = 0 [109], where Q lies strictly in p, which is the case for asymptotically flat solutions
since V goes to identity in the asymptotic limit.
Dropping the assumption of spherical symmetry we return to the case in which the stationary solutions correspond to harmonics maps from R3/{xA} to M3 and the scalars depend on generically on R3
. In order to study the extremal multi-centre
solutions it was assumed in [117] that the cycles Σ defining the Noether charges are characterised by the black hole centres xA
they enclose. In particular, the Noether charge QA associated to a cycle enclosing a single centre at xA is characterised by the
pole of ?VPV
−1
at x = xA. Since the presence of other centres modifies the horizon geometry of a given centre by subleading
corrections, regularity requires the associated Noether charge to satisfy the single-centre constraint [117], that is Q3
A = 0 for all
A.
However, the crucial observation made in [117] is that, while the individual centres must satisfy Q3
A = 0, the Noether charge
Q of a cycle ΣI enclosing a set of centres xA, A ∈ I, which is given by,
Q =
X
A
QA, (5.89)
need not be of nilpotency degree 3. It is then reasonable to anticipate that the nilpotent orbits which have nilpotency degree too
high to accommodation regular single-centre black holes do support regular multi-centre solutions, where each centre individually falls into one of the well-defined single-centre orbits. For the ST U model this is explicitly shown to be the case in [117]
and has recently been extended to N = 8 supergravity in [132]. We will briefly describe some the features of the ST U solutions
in the following sections.
5.5.2. Nilpotent orbits of SO(4, 4)
As described in section 5 5.3 the ST U model has M3 = SO(4, 4)/ SL(2, R)
⊗4
. Here we summarise the structure of the
nilpotent orbits of the identity component SO0(4, 4).
The classification of nilpotent orbits is a rather elegant and well developed subject. We will not describe here the general
theory of the orbit classification, but interested reader can refer to [119, 133]. We will merely present the results and their
labelling for the relevant case of O(p, q), where p + q = n.
The nilpotent orbits of O(p, q) may be labelled by “signed Young tableaux” (sometimes referred to as ab-diagrams in the
mathematical literature). A signed Young tableau for O(p, q) is an n box Young tableau whose boxes filled with signs +/− such
that:
1. The signs alternate along the rows.
33
2. The total number of +’s must be p.
3. Rows of even length must come in pairs such that if one row starts with “+” the other row starts with “−”.
Two such diagrams are equivalent if they may be related by row permutation. There is precisely one nilpotent orbit of O(p, q)
on so(p, q) for each equivalence class of signed Young tableaux.
Since the identity component SO0(p, q) has index 4 in O(p, q), for each nilpotent O(p, q) orbit there may be either 1, 2 or 4
nilpotent SO0(p, q) orbits. This number is also determined by the corresponding signed Young tableau. If the middle sign of
every odd length row is “−” (“+”) there are 2 orbits and we label the diagram to its left (right) with a I or a II. If it only has
even length rows there are 4 orbits and we label the diagram to both its left and right with a I or a II. If it is none of these it is
said to be stable and there is only one orbit.
Following these rules for our case of SO0(4, 4) we find 31 labelled signed Young tableaux as given in Table VIII. The
corresponding to the 31 nilpotent orbits are presented in the same table. The closure ordering of the orbits is given in Figure 8.
The Kostant-Sekiguchi correspondence [118, 119] then implies that the nilpotent orbits of SO0(4, 4) acting on the adjoint representation 28 are in one-to-one correspondence with the nilpotent orbits of [SL(2, C)]4
acting on the fundamental representation
(2, 2, 2, 2) and hence with the classification of four-qubit entanglement [192].
5.5.3. Extremal black holes and entanglement classes.
We are now in a position to summarise the single-centre/multi-centre black hole solutions of the ST U model and their
corresponding four-qubit entanglement classes. The details of the orbit classification and the black hole solutions may be found
in the original references [70, 104, 108, 109, 116, 117, 119, 134–139]. The explicit mappings to the four-qubit entanglement
classes via the Kostant-Sekiguchi correspondence may be found in [122]. The 31 classes reduce to 9 under the permutation of
the qubits, as described in [23]. These 9 classes of orbits split into two: those for which the orbits have dimension less than
20, which admit regular single-centre solutions, and those for which the orbits have dimension 20 or greater, which only admit
regular multi-centre solutions. The basic structure of the orbit classification is presented in Figure 7.
The trivial nilpotent orbit corresponds to the family of purely semi-simple states Gabcd, which are identically zero for all the
four-qubit invariants set to zero. Equally, the non-trivial black hole solutions in this orbit are by definition non-extremal and are
not treated here.
The supergravity interpretation of the SO0 (4, 4)-nilpotent orbits of dimR 6 18 (corresponding to single-centre solutions)
considered below is based on the embedding of the ST U model in N = 8, D = 4 supergravity discussed e.g. in [79]. This
amounts to identifying the N = 2 central charge, introduced in (5.55), and the three associated “matter” charges with the four
skew-eigenvalues Zi (i = 1, ..., 4 throughout) of the N = 8 central charge matrix as follows [79, 140]
Z ≡ Z1;
p
g
ssDsZ ≡ iZ2;
q
g
ttDtZ ≡ iZ3;
p
g
uuDuZ ≡ iZ4. (5.90)
Thus, the effective BH potential VBH, its criticality conditions or, equivalently, the attractor equations, and the quartic invariant
I4 = −D(ψ) of N = 2, D = 4 ST U model can be traded for the ones pertaining to maximal supergravity, respectively reading
[77, 79, 141]:
VBH =
X
i
|Zi
|
4
; (5.91)
∂φVBH = 0 ⇔ ZiZj + ZkZl = 0, ∀i 6= j 6= k 6= l; (5.92)
I4 =
X
i
|Zi
|
4 − 2
X
i<j
|Zi
|
2
|Zj |
2 + 4 Y
i
Zi +
Y
i
Zi
!
. (5.93)
Note, the central charge Z1 = Z is on a different footing to the matter charges Z2, Z3, Z4 for the ST U model, while they are all
equivalent from the N = 8 perspective.
Here we summarise the black hole solutions and their associated entanglement classes. They are grouped into the three broad
classes of small, large and multi-centre. Each orbit is labelled OdimR
, where dimR is the real dimension of the orbit.
Small black holes and totally/partially separable four-qubit states.
34
Almost-­‐BPS	  
Four-­‐way	  entangled	  (pure	  nilpotent	  family)	  
Dimension	  24	  (principal	  nilpotent	  orbit)	  
Composite	  non-­‐BPS	  
Four-­‐way	  entangled	  (pure	  nilpotent	  family)	  
Dimension	  22	  (subregular	  nilpotent	  orbit)	  
Large	  non-­‐BPS	  space-­‐like	  
Four-­‐way	  entangled	  
Dimension	  18	  
Small	  ½(non)-­‐BPS	  criFcal	  
A-­‐B-­‐EPR	  triseparable
Dimension	  12	  
Non-­‐extremal
semi-­‐simple	  
Dimension	  0	  (trivial	  nilpotent	  orbit)	  
Small	  ½(non)-­‐BPS	  light-­‐like	  
A-­‐W	  biseparable
Dimension	  16	  
Small	  ½-­‐BPS	  doubly	  criFcal	  
A-­‐B-­‐C-­‐D	  separable	  
Dimension	  10	  (minimal	  nilpotent	  orbit)	  
Large	  ½(non)-­‐BPS	  Fme-­‐like	  (single/mulF-­‐centre)	  
A-­‐GHZ	  biseparable	  (pure	  nilpotent	  family)	  
Dimension	  18	  	  
Composite	  mulF-­‐centre
Four-­‐way	  entangled	  
Dimension	  20	  
FIG. 7: Basic structure of the orbit classification with orbit dimension, black hole class and entanglement properties. Above
the horizontal line the orbits only admit regular multi-centre solutions [117].
35
a. O10: A-B-C-D and doubly-critical 1
2
-BPS black holes. There is a unique orbit in this class, given by the unique
unlabelled signed Young tableaux
+ −
− +
+
−
+
−
(5.94)
The doubly-critical 1
2
-BPS orbit comprises of small single-centre single-charge black holes with vanishing classical entropy
[89]. The scalar fields take constant values along the attractor flow. The uniqueness of the doubly-critical 1
2
-BPS orbit was
explained in [138]. The permutation invariance and uniqueness may be understood in terms of the conditions on dressed charges
defining the solution [23],



|Z1|
2 = |Z2|
2 = |Z3|
2 = |Z4|
2
;
ZiZj − ZkZl = 0, ∀i 6= j 6= k 6= l,
(5.95)
which are themselves permutation invariant.
The corresponding four-qubit entanglement class given by Kostant-Sekiguchi is the totally separable A-B-C-D states with
permutation invariant representative state,
|0000i. (5.96)
This class belongs to the entanglement family Labc2
. The uniqueness of the Young tableau is reflected in the invariance of the
A-B-C-D class under the four-qubit permutation group.
b. O12: A-B-EPR and critical 1
2
-BPS/non-BPS black holes. This class has six distinct SO0(4, 4)-orbits, given by the six
(labelled) signed Young tableaux,
− + −
+
−
+
−
+
,
+ − +
−
+
−
+
−
,

I, II
+ −
− +
+ −
− +
I, II

 . (5.97)
This class gives the critical 1
2
-BPS/non-BPS orbits which comprises of small single-centre two-charge black holes with vanishing classical entropy. This set of solutions may be defined in terms of an [SL (2, R)]3
-invariant set of constraints [23, 89, 142]:
2ZiZi
2
− 2Zi
X
j6=i
|Zj |
2 + 4Y
j6=i
Zj = 0, i = 1, 2, 3, 4. (5.98)
This set of contraints is manifestly invariant under cyclic permutations of the index j 6= i.
The four constraints (5.98) admit six representative solutions [23]:



I : Z1 = 0 = Z2, Z3 = Z4 6= 0;
II : Z1 = 0 = Z3, Z2 = Z4 6= 0;
III : Z1 = 0 = Z4, Z2 = Z3 6= 0;
IV : Z2 = 0 = Z3, Z1 = Z4 6= 0;
V : Z2 = 0 = Z4, Z1 = Z3 6= 0;
VI : Z3 = 0 = Z4, Z1 = Z2 6= 0,
(5.99)
These split into three non-BPS solutions {I, II, III} with Z1 = 0 and three 1/2-BPS solutions {IV, V, VI} with Z1 6= 0. Each
of the six representative solutions are related under the permutations. To understand the relationship with the signed tableaux in
(5.97) we can define the sets:
{Zi = Zi+1 = 0, Zi+2 = Zi+3 6= 0}; {Zi = Zi+2 = 0, Zi+1 = Zi+3 6= 0}, (5.100)
which correspond to {I, III, IV, VI} and {II, V} respectively. These two sets are given by the two distinct types of Young
tableaux. Embedding the ST U model in the N = 8 the four Zi are all put on the same footing and each orbit is identified,
yielding a single class of critical two-charge 1/4-BPS black holes.
36
The corresponding four-qubit entanglement classes given by Kostant-Sekiguchi are the six possible A-B-EPR type configurations, where one pair of qubits forms a Bell state while the remaining two are separable,
|00i ⊗ (|00i + |11i). (5.101)
There are six such classes corresponding to the six possible entangled pairs. These classes belong to the entanglement families
of type La2b2
. Clearly these six classes collapse into a single class under the four-qubit permutations.
c. O16: A-W and light-like 1
2
-BPS/non-BPS black holes. This class has four distinct SO0(4, 4)-orbits, given by the four
(labelled) signed Young tableaux,

I, II
+ − +
− +
+ −
−




− + −
+ −
− +
+
I, II

 . (5.102)
This class gives the light-like 1
2
-BPS/non-BPS orbits which comprises of small single-centre three-charge black holes with
vanishing classical entropy. This set of solutions may be defined in terms of an [SL (2, R)]3
-invariant set of constraints on the
central/matter charges [23, 89, 142]:
X
i
|Zi
|
4 − 2
X
i<j
|Zi
|
2
|Zj |
2 + 4 Y
i
Zi +
Y
i
Zi
!
= 0. (5.103)
This set of constraints is manifestly invariant under cyclic permutations of Z1, Z2, Z3, Z4.
The constraint (5.103) admits four representative solutions [23], each corresponding to one of the four labelled Young tableaux
in (5.102). These split into three non-BPS solutions and one 1/2-BPS solution, according as the particular properties of the
central/matter charges. See [23] for details. Each of the four representative solutions are related under the permutations. Again,
embedding the ST U model in the N = 8 theory the four Zi are all put on the same footing and each orbit is identified, yielding
a single class of light-like three-charge 1/8-BPS black holes.
The corresponding four-qubit entanglement classes given by Kostant-Sekiguchi are the four possible A-W type configurations,
where three of the qubits are in the totally entangled W state while the remaining one is separable,
|0i ⊗ (|001i + |010i + |100i). (5.104)
There are obviously four such classes corresponding to the four possible choices of separable quit. These classes belong to the
entanglement families of type La203⊕1
. These four classes collapse into a single class under the four-qubit permutations.
Large black holes and three-way/totally entangled four-qubit states.
d. O18a: A-GHZ and time-like 1
2
-BPS/non-BPS black holes. This class has four distinct SO0(4, 4)-orbits, given by the
four (labelled) signed Young tableaux,

I, II
+ − +
+ − +
−
−




− + −
− + −
+
+
I, II

 . (5.105)
This class gives the time-like 1
2
-BPS/non-BPS orbits which comprises of the large single-centre four-charge black holes with
non-zero classical entropy[23, 89, 134, 142],
S = π
p
−D(ψ), (5.106)
where ψ is the three-qubit state built out of the 4-dimensional electromagnetic charges as in (2.7). Here, Cayley’s hyperdeterminant is constrained to be negative D(ψ) < 0, or equivalently I4 > 0.
The four orbits correspond to the four classes of representative solution to the constraints ZiZj + ZkZl = 0, ∀i 6= j 6= k 6= l
and I4 > 0 given by [23, 89, 134, 142],
Zi 6= 0, Zj = Zk = Zl = 0, ∀i 6= j 6= k 6= l. (5.107)
As explained in [104, 134, 138] there just is one 1/2-BPS SO0(4, 4)-orbit given by the case Z1 6= 0, which is on a different
footing from the ST U perspective to the remaining three possibilities. These are indeed all non-BPS, but actually fall into two
separate classes as explained in [23, 134].
37
Embedding these solutions in the N = 8 theory they become equivalent and correspond to a single class of 1/8-BPS large
black holes.
This class also includes the interacting 1/2-BPS multi-centre solutions first discovered by Bates and Denef [117, 143, 144],
where every centre is individually 1/2-BPS. Accordingly, this orbit is referred to as the “Denef” system in [117].
The corresponding four-qubit entanglement classes given by Kostant-Sekiguchi are the four possible A-GHZ type configurations, where three of the qubits are in the totally entangled GHZ state, with non-zero three-tangle τABC 6= 0, while the remaining
one is separable,
|0i ⊗ (−|111i + |001i + |010i + |100i). (5.108)
There are obviously four such classes corresponding to the four possible choices of separable qubit. These classes belong to the
entanglement families of type L03⊕¯103⊕¯1
. This is a pure single nilpotent orbit in the sense that all four algebraically independent
SLOCC invariants are identically zero for the normal form. These four classes collapse into a single class under the four-qubit
permutations.
e. O18b: Genuine four-way entanglement and space-like non-BPS black holes. There is a unique orbit in this class, given
by the unique unlabelled signed Young tableaux
− + −
+ − +
−
+
(5.109)
This class gives the space-like non-BPS solution which comprises of the large single-centre four-charge black holes with
non-zero classical entropy [23, 89, 134, 142],
S = π
p
D(ψ), (5.110)
where Cayley’s hyperdeterminant is now constrained to be positive D(ψ) > 0, or equivalently I4 < 0.
This solution is determined by the representative solution to the constraints ZiZj + ZkZl = 0 and I4 < 0 given by [23, 89,
134, 142],
Zi = ρei
ϕ
4 , ρ ∈ R
+
0
, ∀i, ϕ = π + 2kπ, k ∈ Z, (5.111)
which is permutation invariant as required for consistency with our single Young tableau. Accordingly, when embedded in
the N = 8 theory this solution continues to be non-BPS. However, unlike the previous class it does not admit any interacting
multi-centre solutions [103].
Interestingly, the corresponding four-qubit entanglement class given by Kostant-Sekiguchi is the first instance of genuine
four-way entanglement for a nilpotent state. These states belongs to the class Lab3
. A representative state is given by,
√
i
2
(|0001i + |0010i − |0111i − |1011i). (5.112)
While the permutation invariance is not manifest in this case, all states obtained from (5.112) by swapping the qubits are related
by [SL(2, C)]4
.
Multi-centre black holes and four-way entangled four-qubit states. The three remaining classes of SO0(4, 4)-orbits do
not admit regular single centre solutions since they all have representative nilpotent elements of degree greater than three.
However, they do admit interacting multi-centre solutions for which, although the total charge has degree greater than three, the
individual centres have charges of nilpotency degree three and belong to the orbits described above [117]. Consequently, the
three associated nilpotent four-qubit entanglement classes can only be interpreted in terms of interacting multi-centre solutions.
What this means for the entanglement properties for these classes remains unclear.
f. O22: L05⊕¯3
and non-BPS composite black holes. This class has four distinct SO0(4, 4)-orbits, given by the four (labelled) signed Young tableaux,

I, II − + − + −
+ − +

,

+ − + − +
− + −
I, II
. (5.113)
In the mathematical literature it is referred to as the “subregular” orbit meaning it is has second highest dimension and nilpotency
degree.
The two-centre solutions deriving from this orbit were recently obtained in [117]. At the horizon of each centre the scalar
momentum P will lie in the single-centre orbit of space-like non-BPS black holes given by the Young tableaux in (5.109).
Hence, it can be understood as an interacting composite system where each centre is space-like non-BPS. Note, this does not
38
contradict the fact that there are no interacting multi-centre space-like non-BPS balck holes in the orbit defined by (5.109), since
away from the horizons P will lie strictly in the subregular nilpotent orbit considered here and given by (5.113).
This can be understood clearly in terms of a representative nilpotent charge Q ∈ p of the subregular orbit. Q satisfies Q5 = 0
but not Q4 = 0 and hence there are no regular single-centre solutions. However, it is simple to show [117] that there exists a
finite set of charges QA, satisfying Q3
A = 0 and, in particular, QA ∈ O18b, such that,
Q =
X
A
QA, (5.114)
for which one can construct an everywhere regular solution. Another interesting feature that we have yet to encounter is that
each black hole in the two-centre case can carry intrinsic angular momentum along the axis of interaction.
Turning our attention to the corresponding class of entangled states given by Kostant-Sekiguchi we obtain the first example
of a purely nilpotent family with genuine four-way entanglement:
|0000i + |0101i + |1000i + |1110i. (5.115)
g. O24: L07⊕¯1
and Almost-BPS composite black holes. This class has four distinct SO0(4, 4)-orbits, given by the four
(labelled) signed Young tableaux,

I, II + − + − + − +
−

,

− + − + − + −
+
I, II
. (5.116)
In the mathematical literature it is referred to as the “principle” orbit meaning it is has the highest dimension and nilpotency
degree.
The black hole solutions originating from this orbit form the “almost-BPS” class, originally obtained by different methods
in [135–137]. In [117] Bossard and Ruef showed that all previously known solutions in the almost-BPS class may be recover
from their nilpotent orbit analysis. As for the composite non-BPS black holes in O22, described above, there are no regular
single-centre solutions falling strictly in this orbit. The almost-BPS class does admit regular multi-centre solutions [136, 137],
but, unlike the composite non-BPS class, there can be no interactions between space-like non-BPS centres. For an interacting
two-centre solution the scalar momentum P at one of the two horizons will lie in the single-centre orbit O18a of time-like 1/2-
BPS black holes given by the Young tableaux in (5.105). Hence, it can be understood as an interacting composite system where
one centre is space-like non-BPS while the other is time-like 1/2-BPS.
Again, this can be understood in terms of a representative nilpotent charge Q ∈ p of the principle orbit. Q satisfies Q7 = 0 but
not Q6 = 0 and hence there are no regular single-centre solutions. But, as with the composite non-BPS class, it is not difficult
to show [117] that Q may be split Q = Q1 + Q2, where Q1 ∈ O18a and Q1 ∈ O18b.
The corresponding class of entangled states given by Kostant-Sekiguchi is, again in common with the subregular O22 orbit, a
purely nilpotent family with genuine four-way entanglement:
|0000i + |1011i + |1101i + |1110i. (5.117)
h. O20: La4
and composite black holes. This class has six distinct SO0(4, 4)-orbits, given by the six (labelled) signed
Young tableaux,
− + − + −
+
−
+
,
+ − + − +
−
+
−
,

I, II +−+−
−+−+ I, II
. (5.118)
The system of equations for this class of orbits may be obtained by a straight forward truncation of either the composite non-BPS
black holes or the almost-BPS system [117]. However, a complete treatment, clarifying this point, is given in [123]. In fact, this
observation is generically true: all systems of equations, and therefore their black hole solutions, can be obtained by suitable
truncations from just three of the nilpotent orbits, O18a, O22 and O24, corresponding to the time-like 1/2-BPS, composite nonBPS and almost-BPS classes respectively [117].
One of the four-qubit representatives is given by the four-way entangled state,
i|0001i + |0110i − i|1011i, (5.119)
however, unlike the previous two cases, the family containing this orbit has a semisimple component as can be seen from its
representative state,
a (|0000i + |1111i) + |0011i + |0101i + |0110i. (5.120)
39
@1
8
D0
@2
2
,1
4
D10
@3,1
5
D12
@3,1
5
D12
I,II@2
4
D12
I,II
I,II@3,2
2
,1D16
@3,2
2
,1D16
I,II
I,II@3
2
,1
2
D18
@3
2
,1
2
D18
@3
2
,1
2
D18
I,II
@5,1
3
D20
@5,1
3
D20
I,II@4
2
D20
I,II
I,II@5,3D22
@5,3D22
I,II
I,II@7,1D24
@7,1D24
I,II
FIG. 8: SO0(4, 4) Hasse diagram. The integers inside the bracket indicate the structure of the appropriate Young tableau. The
subscript indicates the real dimension of the orbit. The arrows indicate their closure ordering defining a partial order [133].
General comments. It is intriguing that the three governing nilpotent orbits are precisely those which constitute entanglement
families in their own right, i.e. their semisimple components are identically zero. These same orbits are also interesting from an
entanglement perspective. While all the SLOCC invariants are identically zero in these instances, two of the orbits have genuine
four-way entanglement. In this sense they are on the same footing as the three-qubit W state. Since the SLOCC invariants
(or n
th-roots thereof) provide good entanglement measures [62], it is natural to ask what are the physical properties of such
entangled states.
In the case of three qubits there is a very precise notion of the “degree” of non-locality (or contexuality) given by [145],
A-EPR < W < GHZ. (5.121)
While both being three-way entangled the GHZ state is strongly contextual while the W state is not [145]. This agrees precisely
with the entanglement classification obtained using the SLOCC paradigm. Can this hierarchy be generalised to the four-qubit
case (this, at first sight at least, seems difficult since the strong contextually condition satisfied by the three-qubit GHZ state
is, in a certain sense, maximal) and, if so, will it agree with the SLOCC entanglement classification. Of course, the SLOCC
entanglement classification is unambiguously “correct” in its own terms - two states may be probabilistically interrelated by
local operations and classical communication if and only if they are in the same SLOCC entanglement class. What we are
asking here rather is whether two distinct SLOCC classes of entanglement can always be distinguished by some physical and
observable measure of their (generalised) non-locality properties [193]. The simplicity of the two totally entangled orbits, O22
and O24, coupled with the fact that the strongly contextual GHZ state is in a different orbit altogether, makes them a natural
testing ground.
5.6. The attractor mechanism for ST U black holes
5.6.1. Attractors
We have seen that there are static spherically symmetric extremal black hole solutions in the ST U model of three basic types.
There are supersymmetric ( 1
2
BPS) black holes , and nonsupersymmetric (non-BPS) ones with either vanishing or nonvanishing
central charge. These can be characterized by either the entanglement properties of the four-qubit state |Λi or by the nilpotent
orbits of the associated Noether charge Q. As discussed in the previous subsection the latter procedure results in a finer classification of black holes that can be mapped in a one to one manner to a corresponding complex SLOCC classification of nilpotent
states of four-qubits.
We have also demonstrated how we can elegantly repackage the information on the charges the moduli, and the warp factor in
a complex three-qubit state satisfying special reality conditions. The moduli characterize the geometry of the extra dimensions,
on the other hand the warp factor characterizes the geometry of the spacetime manifold. From the spacetime perspective the
black hole solutions we are interested in are of Reissner-Nordstrom type, with asymptotically Minkowski behavior. As we have
noted elsewhere the moduli are really massless scalar fields without any potential. Their dynamics taken together with the warp
factor makes it possible to calculate the macroscopic black hole entropy via the Bekenstein-Hawking area law. However, fixing
the values of these moduli at the asymptotic region and then solving the dynamical equations governing their radial flow, gives
rise to their horizon values. These continuously adjustable asymptotic values would then feature in the macroscopic black hole
entropy. This is a dangerous possibility since the entropy should depend only on quantities that take discrete values, such as
electric and magnetic charges. This could be a problem for a microscopic reinterpretation of our macroscopic entropy since the
number of microstates is an integer that should not depend on continuous parameters.
Luckily the radial dependence of these moduli fields gives rise to attractors [24–26]. This means that regardless of their
asymptotic values, the moduli flow to particular horizon values that can be expressed in terms of the quantized charges. The
existence of such attractors, necessary for a microscopic reinterpretation of the black hole entropy, is the essence of the attractor
mechanism. In the following we would like to see how the attractor mechanism unfolds itself in terms of our three qubit state of
(5.47), as we start from the asymptotic region and approach the horizon.
40
TABLE III: Each black hole nilpotent SO0(4, 4) orbit corresponds to a 4-qubit nilpotent [SL(2, C)]4 orbit. zH is the horizon
value of the N = 2, D = 4 central charge.
ST U black holes dimR
Four qubits
description Young tableaux SO0(4, 4) coset [SL(2, C)]4
coset nilpotent rep family
trivial trivial SO0(4,4)
SO0(4,4) 1
[SL(2,C)]4
[SL(2,C)]4
0 ∈ Gabcd
doublycritical
1
2
BPS
+−
−+
+
−
+
−
SO0(4,4)
[SL(2,R)×SO(2,2,R)]n[(2,4)
(1)⊕1(2)]
10 [SL(2,C)]4
[SO(2,C)]3nC4
|0110i ∈ Labc2
−+−
+
−
+
−
+
SO0(4,4)
SO(3,2;R)n[(5⊕1)
(2)]
critical,
1
2
BPS and
non-BPS
+−+
−
+
−
+
−
SO0(4,4)
SO(2,3;R)n[(5⊕1)
(2)]
12 [SL(2,C)]4
[SO(3,C)×C]×[SO(2,C)nC]
|0110i + |0011i ∈ La2b2

I, II
+−
−+
+−
−+
I, II!
SO0(4,4)
Sp(4,R)n[(5⊕1)
(2)]
lightlike
1
2
BPS and
non-BPS

I, II
+−+
−+
+−
−
!
 −+−
+−
−+
+
I, II! SO0(4,4)
SL(2,R)n[(2×2)
(1)⊕(3×1)
(2)⊕2(3)]
16 [SL(2,C)]4
[SO(2,C)nC]×C2
|0110i + |0101i +
|0011i
∈ La203⊕¯1
large
non-BPS
zH 6= 0
−+−
+−+
−
+
SO0(4,4)
SO(1,1,R)×SO(1,1,R)n[((2,2)⊕(3,1))(2)⊕1(4)]
18 [SL(2,C)]4
C3
√i
2
(|0001i +
|0010i − |0111i −
|1011i)
∈ Lab3
−+−+−
+
−
+
SO0(4,4)
SO(2,1;R)n[1(2)⊕3(4)⊕1(6)]
composite
+−+−+
−
+
−
SO0(4,4)
SO(1,2;R)n[1(2)⊕3(4)⊕1(6)]
20 [SL(2,C)]4
SO(2,C)×C
i|0001i + |0110i −
i|1011i
∈ La4

I, II +−+−
−+−+
I, II
SO0(4,4)
Sp(2,R)n[1(2)⊕3(4)⊕1(6)]
large 1
2
BPS
and non-BPS
zH = 0

I, II
+−+
+−+
−
−
!
 −+−
−+−
+
+
I, II! SO0(4,4)
SO(2,R)×SO(2,R)n[((2,2)⊕(3,1))(2)⊕1(4)]
18 [SL(2,C)]4
[SO(2,C)]2×C
|0000i + |0111i ∈ L03⊕¯1
03⊕¯1
composite
non-BPS

I, II −+−+−
+−+


+−+−+
−+−
I, II SO0(4,4)
R3(2)⊕R1(4)⊕R2(6) 22 [SL(2,C)]4
C
|0000i + |0101i +
|1000i + |1110i
∈ L05⊕¯3
composite
Almost-BPS

I, II +−+−+−+
−


−+−+−+−
+
I, II SO0(4,4)
R(2)⊕R2(6)⊕R(10) 24 [SL(2,C)]4
id
|0000i + |1011i +
|1101i + |1110i
∈ L07⊕¯1
More precisely our basic concern will be a study of the radial behavior of the three-qubit state
|χ(τ )i = e
U(τ)
(V ⊗ V ⊗ V )(S3(τ ) ⊗ S2(τ ) ⊗ S1(τ ))|γi. (5.122)
where
|γi = (σ3 ⊗ σ3 ⊗ σ3)|Γi (5.123)
obtained from (5.47) after setting k = pσ = 0. Here for the definitions see (5.46) and for later use we also give the explicit form
of the amplitudes of |γi

γ000, γ001, γ010, γ100
γ111, γ110, γ101, γ011
≡
1
√
2

p
0
, p1
, p2
, p3
−q0, q1, q2, q3

. (5.124)
We will also use the state |ψ(τ )i defined as
|ψ(τ )i := e
−U(τ)
|χ(τ )i (5.125)
41
obtained after removing the dependence on the warp factor. For the amplitudes of the state |ψi at the horizon we use the
shorthand notation ψABC ≡ limτ→∞ ψABC (τ ) with A, B, C = 0, 1.
Recall, the effective Lagrangian of the ST U model describes the motion of a fiducial particle on R × M4 subject to the
potential −e
2U VBH. Here the four dimensional moduli space is M4 = [SL(2, R)/ SO(2)]⊗3
. The parameter τ = 1/r plays the
role of time. According to (5.53) energy is conserved. Close to local maxima of e
2U VBH we expect oscillatory motion, close
to minima of e
2U VBH we expect unstable solutions except when the initial conditions are fine tuned corresponding to extremal
black holes. In this case the particle climbes the hill with just enough energy to reach the top ending its motion there. Such
finite particle actions correspond to solitons which are finite energy solutions of the original field theory. Hence we can regard
our extremal black holes as solitons. In order to classify such solutions one has to find the critical points of VBH at the horizon.
Using the amplitudes of limτ→∞ |ψ(τ )i extremization of the black-hole potential (5.45) with respect to the moduli yields the
following classification of attractor equations [146]:
• BPS solutions
ψ1 = ψ2 = ψ4 = 0, (5.126)
• Non-BPS solutions with Z 6= 0
|ψ0|
2 = |ψ1|
2 = |ψ2|
2 = |ψ4|
2
, (5.127)
Notice that the amplitudes ψ0 = ψ000 and ψ7 = ψ111 play a special role as they are related to the central charge and its
complex conjugate,
Z = −ψ7, Z = ψ0. (5.128)
Since Z 6= 0 the corresponding amplitudes are non-zero.
• Non-BPS solutions with Z = 0.
ψ0 = ψ1 = ψ2 = 0 (5.129)
and two more cases with 12 replaced by 23 and 31 respectively in the last two amplitudes.
5.6.2. BPS attractors
Let us consider now the case of BPS attractors. In this case since DiZ = 2e
iα∂i
|Z| according to (5.54) critical points of |Z|
are also critical points of VBH. It turns out [24–26] that such critical points are also minima. Recall also from (5.61) that for
BPS solutions the second order equations of (5.57) can be replaced by first order ones. If we assume Zc 6= 0 then from the first
of (5.61) we get
limτ→∞
e
−U = |Zc|τ where Zc := limτ→∞
Z(τ ). (5.130)
Hence from (5.51) the near horizon geometry of the black hole is AdS2 × S
2
ds2 =

−
r
2
|Z|c
2
dt2 +
|Z|c
2
r
2
dr2
!
+ |Z|c
2

dθ2 + sin2
θdϕ2

(5.131)
Here as usual τ = 1/r where r is the radial distance from the horizon. The horizon area is
A = 4π|Zc|
2
(5.132)
hence the thermodynamic Bekenstein-Hawking entropy is
SBH =
A
4
= π|Zc|
2
. (5.133)
In order to calculate the value of Zc in terms of the charges let us have a look at the attractor equations (5.126). In the case of
the ST U model these equations determine the horizon values of the moduli in terms of the charges. These equations also have
a very interesting quantum information theoretic interpretation [3]. We see that though the amplitudes of the state |ψ(τ )i away
from the horizon are generally nonzero, at the horizon all of the amplitudes die out except for ψ000 and ψ111. According to (2.6)
42
these are the non-zero amplitudes of the GHZ states: the BPS attractor flow can be interpreted as a distillation procedure for a
GHZ state. Moreover, since at the critical point VBH = |Z|
2
is minimal, according to (5.49) and (5.125) it follows that at this
point the magnitudes of the GHZ amplitudes are minimized. (5.133) also shows that the black hole entropy is proportional to
the horizon value of the magnitudes of the GHZ amplitudes of our three-qubit state |ψ(τ )i.
Let us write the superpotential of (5.55) as
W(z3, z2, z1) = γCBAc
C b
Ba
A = γCBAε
AA0
ε
BB0
ε
CC0
cC0 bB0aA0 (5.134)
aA ↔

1
z1

, bB ↔

1
z2

cC ↔

1
z3

.
Then the (5.126) BPS attractor equations can be written as
W(z3, z2, z1) = 0, W(z3, z2, z1) = 0, W(z3z2, z1) = 0 (5.135)
and their complex conjugates. The amplitudes of |γi are given by (5.124).
Using the fact that γCBA is real these equations taken together with their complex conjugates are equivalent to the vanishing
of the 2 × 2 determinants [3, 70]
Det
γCBAc
C

= 0, Det
γCBAb
B

= 0, Det
γCBAa
A

= 0 (5.136)
provided the imaginary parts of the moduli are non vanishing. The result is three quadratic equations. Assuming y1, y2 and y3
positive, the stabilized values for the moduli are given by,
z
a
(∞; p, q) = (γ0 · γ1)
a + i
√
−D
(γ0 · γ0)
a
, a = 1, 2, 3.
(γ0 · γ1)
1 ≡ γCB0ε
CC0
ε
BB0
γC0B01, (γ0 · γ1)
2 ≡ γC0Aε
CC0
ε
AA0
γC01A0 (γ0 · γ1)
3 ≡ γ0BAε
BB0
ε
AA0
γ1B0A0 (5.137)
with D being Cayley’s hyperdeterminant. In order to have such solutions −D should be positive and (γ0 · γ0)
a
should be
negative. The latter means that the quantities p
ip
j − p
0
qk > 0 where i, j, k are distinct elements of the set {1, 2, 3}.
Using the stabilized values of the moduli one can calculate the GHZ amplitudes of |ψi. The final form of this three-qubit state
is [3]
limτ→∞
|ψ(τ )i = (−D)
1/4
1
√
2

e
−iα|000i − e
iα|111i

(5.138)
tan α =
√
−D
p
0
2p
1p
2p
3 − p
0(p
0q0 + p
1q1 + p
2q2 + p
3q3)
(5.139)
D = (p
0
q0 + p
1
q1 + p
2
q2 + p
3
q3)
2
− 4((p
1
q1)(p
2
q2) + (p
2
q2)(p
3
q3) + (p
3
q3)(p
1
q1)) (5.140)
+ 4p
0
q1q2q3 − 4q0p
1
p
2
p
3
This state is indeed of the unnormalized GHZ form. The norm of this state is proportional to the black hole entropy [1, 3, 70]
SBH = π
√
−D. (5.141)
Notice that apart from reproducing the result of (2.9) we also managed to understand the behavior of BPS attractors in terms of
a complex three-qubit state depending on the charges and the moduli. It is also interesting that the phase of the GHZ amplitudes,
i.e. the phase of the central charge at the horizon, can be expressed in terms of the Freudenthal dual [41] amplitude pˆ
0
as [3]
tan α =
p
0
pˆ
0
. (5.142)
We remark in closing that for non-BPS solutions with vanishing central charge the attractor states will be again of the (5.138)
form with the important difference that now the basis vectors of the states are changed [30] by flipping one of the bits via the use
of the bit flip operator σ1. In this case modifying (5.138) one can now obtains GHZ states by combining the basis vectors |100i
and |011i etc.
43
5.6.3. The distillation procedure for non-BPS attractors
In this section we would like to demonstrate how the radial flow for the moduli gives rise to the distillation of a special threequbit (attractor) state at the black hole horizon [30]. Here we demonstrate this process for the non-BPS seed solutions [115] of
the class of (5.127). In this case of the eight charges only the four q0 < 0 and p
i > 0, i = 1, 2, 3 are switched on. If we are
embedding the ST U model into type IIA string theory the interpretation of these charges is given in terms of wrapping numbers
of D0 and D4 branes on the 0 and 4 cycles of the six dimensional torus T
6
. In this case the basic U-duality invariant is again
related to Cayley’s hyperdeterminant calculated for the four charge version of the state of (5.124). Its value is D = 4q0p
1p
2p
3
.
Using definition (5.17) the equations to be solved are given by (5.71)-(5.73). The solution of these equations can be expressed
in terms of harmonic functions hˆ
I , I = 0, 1, 2, 3 as [115]
e
αi+αj−αk =
1
dk + D1/4τ
≡
1
hˆ
k
, i 6= j 6= k, i, j, k = 1, 2, 3 (5.143)
e
−β = −hˆ
0 −
B2
hˆ
1hˆ
2hˆ
3
, h0 ≡ −d0 − D1/4
τ (5.144)
where
di =
D1/4
√
2p
i
, d0 = −
D1/4
√
2q0
(1 + B
2
) (5.145)
For this 5 parameter solution we have
z
i = Ri
B − ie−2U
1
2
|ijk|hˆ
jhˆ
k
, e−4U = −hˆ
0hˆ
1hˆ
2hˆ
3 − B
2
, Ri =
s
−2q0p
i
|ijk|p
jp
k
. (5.146)
Notice that B ≡ x
1
(0) = x
2
(0) = x
3
(0) describes the real part for the asymptotic values of the moduli.
Given the radial dependence of the moduli and the warp factor one can calculate the Fourier amplitudes of the state |χ˜i =
(H ⊗H ⊗H)|χi. This state coming from (5.47) can now display how the attractor mechanism as a distillation procedure unfolds.
After removing the warp factor as in (5.125) one can examine the behavior of the three-qubit state |ψ˜(τ )i = (H ⊗H ⊗H)|ψ(τ )i
in the asymptotic region and on the horizon. In the asymptotic Minkowski region we get
limτ→0
|ψ˜(τ )i =
1
√
2
(p
1
|001i + p
2
|010i + p
3
|100i − iB(p
2 + p
3
)|110i
− iB(p
1 + p
3
)|101i − iB(p
1 + p
2
)|011i
+ [q0 − B
2
(p
1 + p
2 + p
3
)]|111i). (5.147)
On the other hand at the horizon one obtains
limτ→∞
|ψ˜(τ )i = (−4q0p
1
p
2
p
3
)
1/4
1
2
(|001i + |010i + |100i − |111i). (5.148)
This result shows that if we “start” asymptotically with the state of (5.147) with seven nonvanishing generically different amplitudes we end up with the state of (5.148) having merely four nonvanishing amplitudes that are the same up to a sign. Notice that
although the asymptotic state features B, the asymptotic value for the moduli, the horizon state is independent of this quantity.
Hence, in accordance with the attractor mechanism, different values for B defining different initial three-qubit states flow to the
same three-qubit attractor state determined only by the charges.
There is an important subtlety here. For BPS black holes no asymptotic values for the moduli can appear in their horizon
values. Indeed, according to (5.138)-(5.140) the states on the horizon can be expressed entirely in terms of the charges. Based
on our results as represented by (5.147)-(5.148) for the seed solution one would conclude that a similar result holds also for
non-BPS solutions. However, there are special directions given by particular asymptotic conditions which give rise to radial
flows resulting in special values of asymptotic moduli at the black hole event horizon. These directions are referred to as flat
[28, 115, 147, 148]. In other words, the attractor mechanism fixes all the moduli for a BPS charge vector, but may leave flat
directions for a non-BPS charge configuration.
An analysis [30] based on the most general non-BPS solution [28] with nonvanishing central charge, as obtained from the
seed solution, shows that, for the D0 − D4 configuration with the most general asymptotic conditions, the radial flow gives rise
44
to the following three-qubit state on the horizon,
limτ→∞
|ψ˜(τ )i =
1
2
(−4q0p
1p
2p
3
)
1
4
p
cosh(α3) cosh(α2) cosh(α1)
×
h
−|111i + cosh(α1)|001i + cosh(α2)|010i + cosh(α3)|100i
+ isinh(α1)|110i + isinh(α2)|101i + isinh(α3)|011i
i
.
(5.149)
Here the real constants αi
, i = 1, 2, 3 satisfy the constraint
α1 + α2 + α3 = 0 (5.150)
and, showing up in the asymptotic form of the moduli, account for the flat directions. In the type IIA picture the αi parameterize
deformations of the six torus that preserve its overall volume. We see that for αi = 0 we get back to the result of (5.148), but for
the most general case of the non-BPS attractor flow these asymptotic moduli make an appearance in the attractor state.
One can consider the dual case of the D2-D6 charge-configuration [28, 149, 150]. In this case p
0 > 0 and qa > 0. The
corresponding attractor state is [30]
limτ→∞
|ψ˜(τ )i =
1
2
(4p
0
q1q2q3)
1
4
p
cosh(α3) cosh(α2) cosh(α1)
×
h
sinh(α1)|001i + sinh(α2)|010i + sinh(α3)|100i
− i|000i + i cosh(α1)|110i + i cosh(α2)|101i + i cosh(α3)|011i
i
.
(5.151)
Notice that for vanishing flat directions the D0 − D4 and D2 − D6 cases are dual in the sense that their attractor states are
related by the bit flip operation σ1 ⊗ σ1 ⊗ σ1.
It is interesting to analyse the effect of the asymptotic data on the attractor states at the horizon. In the D2 − D6 case let us
change the signs of the charges q1, q2, q3 in such a way that the combination p
0
q1q2q3 showing up in the entropy formula is left
invariant. Then one can show [29] that the attractor state is
|ψ˜im1m2m3 = i(4p
0
q1q2q3)
1/4
1
2
[m1|110i + m2|101i + m3|011i − |000i] (5.152)
where
(m1, m2, m3) ∈ {(+, +, +),(+, −, −),(−, +, −),(−, −, +)}. (5.153)
Hence, although the changes in sign do not change the black hole entropy, they have an effect on the particular form of the
state. The possible sign changes can be implemented via the action of the phase flip error operators σ3 ⊗ σ3 ⊗ I plus cyclic
permutations. Notice that the Fourier transformed state |ψi features the bit flip operators σ1 in a similar combination.
Let us now fix the signs of the charges of the D2−D6 system, and vary the values for the asymptotic parameters αi responsible
for the flat directions. Let us also refer to the state of (5.151) as |ψ˜iα3α2α1
. One can then see that by virtue of (5.150)
|ψ˜iα3α2α1 = (E3 ⊗ E2 ⊗ E1)|ψ˜i+++ (5.154)
where
Ei =
1
√
cosh αi

1 0
isinh αi cosh αi

. (5.155)
Hence the changes on the state originating from the flat directions have the interpretation of errors of more general kind depending on continuously changing parameters. It is amusing to see that though the error operators Ei act locally, due to the constraint
of (5.150), they are not independent. In quantum information such constraints usually refer to an agreement between the parties
affected via the use of classical channels [4, 14].
These results clearly show the relevance of ideas known from the theory of quantum error correcting codes. Taken together
with our earlier observations that the structure of the continuous U-duality group E7(7) can be elegantly described via the use of
the Hamming code shows that these mathematical coincidences are worth exploring further. Indeed, the tripartite entanglement
of seven qubits interpretation shows that for the most general 56 charge black hole configurations there are U-duality transformations of two kind. Either they transform within any of the seven possible ST U sectors, or transform the sectors among
45
themselves. U-duality transformations of the latter form include elements belonging to the Weyl group W(E7). For example,
the order seven automorphism (3.14) that rotates the ST U sectors into each other. As we have seen such transformations can be
represented in the form featuring CNOT gates. On the other hand U-duality transformations of the former incorporate naturally
bit and phase flip error operations operating in the solution space of a fixed ST U truncation. These considerations might be
indications that the black hole entropy formulae in the semiclassical limit represent some sort of effective “area codes” protecting
the information encoded in wrapping configurations of branes from errors arising from fluctuations of the asymptotic data of
moduli. We explore this idea in some detail in the next section.
6. ENTANGLEMENT FROM EXTRA DIMENSIONS
In the previous sections we formally employed unnormalized qubits and qutrits to understand the structure of the semiclassical
Bekenstein-Hawking entropy and the phenomenon of moduli stabilization in entanglement terms. In all of our considerations we
have used an effective four or five dimensional picture given by the relevant classical supergravities. Hence, thus far we have not
really made use of the higher dimensional picture that string theory provides. Indeed superstring (M-theory) lives in ten (eleven)
spacetime dimensions so it would be desirable to embed our findings in an extra dimensional setting. Moreover, one might hope
that via this embedding many aspects of our considerations will be illuminated by the new perspective offered by inclusion of
the extra dimensions.
Apart from these interesting possibilities, there is a more down-to-earth reason to embark upon exploring these ideas. Namely,
looking at, for example, (5.148) it is not at all obvious what symbols like |001i actually mean in the string context. Of course
these symbols refer to the basis vectors of some sort of Hilbert space. But how this Hilbert space is defined? Is this Hilbert space
independent of the moduli, or should we rather consider a family of such spaces parametrized by them?
In this section we address these important issues. First in the next section we provide a physical basis for connecting the qubits
and qutrits to the structure of the extra dimensions. The main idea [50] is to relate them to wrapping configurations of membranes
around the extra dimensions. In later sections we give a precise meaning to such issues, by identifying the underlying Hilbert
space giving home to the qubits whithin the cohomology of the extra dimensions [51]. We will see that as an extra bonus these
considerations also give a rationale for our use of charge and moduli dependent three-qubit states in the previous sections. In the
following for simplicity we consider toroidal compactifications and use the type IIB duality frame, meaning that we formulate
our ideas within the framework of the corresponding string theory.
6.1. Wrapped branes as qubits
The microscopic string-theoretic interpretation of the charges is given by configurations of intersecting D3-branes, wrapping
around the six compact dimensions T
6
. The 3-qubit basis vectors |ABCi are associated with the corresponding eight wrapping
cycles. In particular, one can relate a well-known fact of quantum information theory, that the most general real three-qubit state
up to local unitaries can be parameterised by four real numbers and an angle, to a well-known fact of string theory, that the most
general ST U black hole can be described by four D3-branes intersecting at an angle.
The microscopic analysis is not unique since there are many ways of embedding the ST U model in string/M-theory, but a
useful example from our point of view is that of four D3-branes of Type IIB wrapping the (579), (568), (478), (469) cycles of
T
6 with wrapping numbers N0, N1, N2, N3 and intersecting over a string [151]. The wrapped circles are denoted by crosses
and the unwrapped circles by noughts as shown in Table IV. This picture is consistent with the interpretation of the 4-charge
black hole as bound state at threshold of four 1-charge black holes [27, 152, 153]. The fifth parameter θ is obtained [97, 154] by
allowing the N3 brane to intersect at an angle which induces additional effective charges on the (579),(569),(479) cycles.
To make the black hole/qubit correspondence we associate the three T
2 with the SL(2)A × SL(2)B × SL(2)C of the three
qubits Alice, Bob, and Charlie. The eight different cycles then yield eight different basis vectors |ABCi as in the last column
of Table IV, where |0i corresponds to xo and |1i to ox. To wrap or not to wrap; that is the qubit. We see immediately that we
reproduce the five parameter three-qubit state |Ψi of (7.9):
|Ψi = −N3 cos2
θ|001i − N2|010i + N3 sin θ cos θ|011i
− N1|100i − N3 sin θ cos θ|101i + (N0 + N3 sin2
θ)|111i.
(6.1)
Note the GHZ state describes four D3-branes intersecting over a string. By embedding this picture in N = 8 supergravity we find
an exact correspondence between the possible intersections preserving different degree of supersymmetry and the entanglement
classes of 3-qubits as illustrated in Figure 10.
46
4 5 6 7 8 9 macro charges micro charges |ABCi
x o x o x o p
0
0 |000i
o x o x x o q1 0 |110i
o x x o o x q2 −N3 sin θ cos θ |101i
x o o x o x q3 N3 sin θ cos θ |011i
o x o x o x q0 N0 + N3 sin2
θ |111i
x o x o o x −p
1 −N3 cos2
θ |001i
x o o x x o −p
2 −N2 |010i
o x x o x o −p
3 −N1 |100i
TABLE IV: Three qubit interpretation of the 8-charge D = 4 black hole from four D3-branes wrapping around the lower four
cycles of T
6 with wrapping numbers N0, N1, N2, N3 and then allowing N3 to intersect at an angle θ.
FIG. 9: Left: Classification of N = 8 black holes according to susy. N denotes the number of intersecting D-branes in the
microscopic picture. Right: The entanglement classification of 3-qubits. The arrows represent the removal of a D-brane or a
non-invertible SLOCC operation.
N = 3 N = 4
N = 2a N = 2b N = 2c
N = 1
N = 0 1 Susy
12 Susy
14 Susy
18 Susy W GHZ
A-BC B-CA C-AB
A-B-C
Null Null
Separable
Bipartite
Tripartite
Entangled
Unentangled
Genuine
Degenerate
6.2. Qubits from extra dimensions
In the previous section we have seen that wrapped branes can be used to realize qubits, the basic building blocks used in
quantum information. Based on these findings it is natural to expect that such brane configurations wrapped on different cycles
of the manifold of extra dimensions should be capable of accounting for many more of the surprising findings of the BHQC. The
aim of the present section is to show that by simply reinterpreting some of the well-known results of toroidal compactification
of type IIB string theory in a quantum information theoretic fashion this expectation can indeed be justified. In particular we
identify the Hilbert space giving home to the qubits inside the cohomology of the extra dimensions, establishing for the phrase
“to wrap or not to wrap, that is the qubit” a mathematical meaning. In order to do this let us recall some basic ideas of Calabi-Yau
compactifications of type II string theories [78].
Calabi-Yau compactifications play an important role in string theory. Calabi-Yau spaces are six dimensional complex Kahler ¨
manifolds that are Ricci flat. They are promising candidates for producing sensible four dimensional low energy phenomenology.
Moreover due to their special structure they are ideal playing grounds for obtaining results illustrating the interplay between the
geometry of extra dimensions and ordinary four-dimensional spacetime as tested by extended objects. As we have seen in
sections discussing the attractor mechanism there are scalar fields called moduli describing the fluctuations of such spaces. For
type II string theories such moduli can be separated into two characteristic types. Either they are associated with the deformations
of the complex structure or with the Kahler structure of the underlying Calabi-Yau. For type IIA supergravity the moduli are ¨
associated with the latter and for type IIB with the former. In the following we merely consider the special case of toroidal
compactifications, hence we assume that the geometry of the extra dimensions is that of a six-torus T
6
. In the type IIA picture
Kahler structure deformations correspond to deformations of the size, on the other hand in the type IIB picture complex structure ¨
deformations alter the shape. We adopt the type IIB picture, hence by moduli in the following we mean the complex structure.
Restricting further to the special case of regarding T
6
as T
2 × T
2 × T
2
as in the previous subsection, we can then associate
three-qubits with the three two dimensional tori.
47
The moduli are now z
j = x
j − iyj with y
j > 0 as in (5.2). They correspond to the deformation parameters for the tori
as labelled by j = 1, 2, 3. Let us denote the six real coordinates of T
6 by 0 ≤ u
j ≤ 1 and 0 ≤ v
j ≤ 1. We can imagine
these coordinates as the ones adapted to the deformed tori. This means that regarding T
6
as a complex manifold the complex
coordinates w
j of T
6
should depend on the moduli z
j
. Notice that T
6 = T
2 × T
2 × T
2
is a very special case since now the
number of complex moduli equals the number of complex dimensions of the manifold. For a general Calabi-Yau this need not
be the case, since the number of complex moduli [78] is then given by the Hodge number h
2,1
. Next we write
w
j = u
j + z
j
v
j
. (6.2)
Hence the real pairs (u
j
, vj
) and (x
j
, yj
) are coordinates for T
6
and its moduli space M = [SL(2, R)/ SO(2)]⊗3
respectively.
Alternatively w
j
and z
j
are the corresponding complex coordinates for these spaces.
For a Calabi-Yau space we have a nowhere vanishing holomorphic three-form. For our torus it is
Ω0 = dw1 ∧ dw2 ∧ dw3
. (6.3)
We have
Z
T 6
Ω0 ∧ Ω0 = i(8y
1
y
2
y
3
) = ie−K, (6.4)
where K is the Kahler potential of (5.4) giving rise to the metric ¨ Gij
of (5.3) on the special Kahler manifold ¨ M. Let us now
define the nonholomorphic three-form Ω as
Ω ≡ e
K/2Ω0. (6.5)
Define flat covariant derivatives Dˆi
acting on Ω as
DˆiΩ = (z
i − z
i
)DiΩ = (z
i − z
i
)

∂i +
1
2
∂iK

Ω, (6.6)
where ∂i = ∂/∂zi
. Now one has
Ω = e
K/2
dw1 ∧ dw2 ∧ dw3
, Ω = e
K/2
dw
1 ∧ dw
2 ∧ dw
3
(6.7)
Dˆ1Ω = e
K/2
dw
1 ∧ dw2 ∧ dw3
, Dˆ
1
Ω = e
K/2
dw1 ∧ dw
2 ∧ dw
3
(6.8)
with the remaining covariant derivatives obtained via cyclic permutation. Let us consider the action of the Hodge star on our
basis of three-forms as given by (6.7)-(6.8). For a form of (p, q) type the action of the Hodge star is defined as
(ϕ, ϕ)
ω
n
n!
= ϕ ∧ ?ϕ (6.9)
where for our T
6
in accord with our conventions
ω = i(dw
1 ∧ dw1 + dw
2 ∧ dw2 + dw
3 ∧ dw3
). (6.10)
Hence we get
? Ω = iΩ, ?Ω = −iΩ (6.11)
? DaˆΩ = −iDaˆΩ, ?DaˆΩ = iDaˆΩ (6.12)
Now we regard the 8 complex dimensional untwisted primitive part [155] of the 20 dimensional space H3
(T
6
, C) ≡ H3,0 ⊕
H2,1 ⊕ H1,2 ⊕ H0,3
equipped with the Hermitian inner product
hϕ|ηi ≡ Z
T 6
ϕ ∧ ?η (6.13)
as a Hilbert space isomorphic to H ≡ (C
2
)
⊗3 ' C
8 of three qubits. In order to set up the correspondence between the threeforms and the basis vectors of the three-qubit system we use the negative of the basis vectors Ω, Dˆ1Ω, . . . multiplied by the
imaginary unit i. Changing the order of the one-forms we have, for example, −iDˆ1Ω = ieK/2dz3 ∧ dz2 ∧ dz
1
. Hence, we can
48
take as its representative basis qubit state |001i, which corresponds to the usual binary labelling provided we label the qubits
from the right to the left.
Using these conventions the basis states of our computational base are given by,
− iΩ ↔ |000i, −iDˆ1Ω ↔ |001i, −iDˆ2Ω ↔ |010i, −iDˆ3Ω ↔ |100i (6.14)
− iΩ ↔ |111i, −iDˆ
1
Ω ↔ |110i, −iDˆ
2
Ω ↔ |101i, −iDˆ
3
Ω ↔ |011i. (6.15)
Now the locations of the “1”s correspond to the slots where complex conjugation is effected. One can check that the states above
form a basis with respect to the inner product of (6.13) with the usual set of properties in terms of the three-qubit intepretation.
A further check shows that the action of the flat covariant derivatives Daˆ, j = 1, 2, 3 corresponds to the action of the projective
bit flips of the form I ⊗ I ⊗ σ+, I ⊗ σ+ ⊗ I and σ+ ⊗ I ⊗ I, where I is the 2 × 2 identity matrix. For the conjugate flat
covariant derivatives σ+ has to be replaced by σ−. Moreover, the diagonal action of the Hodge star in the computational base is
represented by the corresponding action of the negative of the parity check operator iσ3 ⊗ σ3 ⊗ σ3.
Now for a three-form representing the cohomology class of a wrapped D3 brane configuration we take
ψ = p
IαI − qIβ
I ∈ H3
(T
6
, Z) (6.16)
and
α0 = du1 ∧ du2 ∧ du3
, β0 = −dv1 ∧ dv2 ∧ dv3 α1 = dv1 ∧ du2 ∧ du3
, β1 = du1 ∧ dv2 ∧ dv3
(6.17)
with the remaining four obtained via cyclic permutation. With the canonical choice of orientation we have R
T 6 αI ∧ β
J = δ
J
I
.
It is well-known [143] that in the Hodge diagonal basis we can express this as
ψ = iZ(ψ)Ω − igjkDjZ(ψ)DkΩ + c.c. = iZ(ψ)Ω − iδˆj
ˆ
kDˆjZ(ψ)Dˆ
k
Ω + c.c. (6.18)
Here Z(ψ) = R
T 6 ψ ∧ Ω is the central charge. For its explicit expression see (5.55).
Employing our basic correspondence between three-forms and three-qubit states of (6.14)-(6.15) we can write ψ ↔ |ψi where
|ψi = ψ000|000i + ψ001|001i + · · · + ψ110|110i + ψ111|111i (6.19)
ψ111 = −e
K/2W(z
3
, z2
, z1
) = −ψ000, ψ001 = −e
K/2W(z
3
, z
2
, z1
) = −ψ110 (6.20)
and the remaining amplitudes are given by cyclic permutation. Now one can check that, using the definitions in (5.122) and
(5.46), the state |ψi can be written in the form given by (5.125).
Hence our state |ψi seems to be exactly the same as the one that has already appeared in our previous considerations. It is
important to realize however, the basic difference in interpretation. Untill now the state |ψi was merely a charge and moduli
dependent state connected to the 4 dimensional setting of the ST U model. Moreover, in that setting the basis states |ABCi
with A, B, C = 0, 1 had no obvious physical meaning. They merely served as basis vectors providing a suitable frame for a
three-qubit reformulation.
Now |ψi depends on the charges, the moduli and the coordinates of the extra dimensions. Hence, this state is connected
to a 10-dimensional setting of the ST U model in the type IIB duality frame. Now the basis vectors |ABCi have an obvious
physical meaning: they are the Hodge diagonal complex basis vectors of the untwisted primitive part of the third cohomology
group of the extra dimensions, i.e. of H3
(T
6
, C). They are also basis vectors of a genuine Hilbert space equipped with a natural
Hermitian inner product (6.13), isomorphic to the usual space of three qubits. The basis vectors |ABCi not only depend on the
coordinates of the tori, but also on the moduli. Hence the notation should reflect that |ABCi refers to a parametrized family of
basis vectors. Since the notation |ABC; z
1
, z2
, z3
i is rather awkward we omit the z
i
and tacitly assume an implicit dependence
on them.
In the new formalism the state |ψi also has a nice physical meaning. It is the Poincare dual of the homology cycle representing ´
wrapped D3-brane configurations. Moreover |ψi can be represented in two different forms. Namely as in (6.19) which is an
expansion in a Hodge-diagonal moduli dependent complex base, or in an equivalent way based on the qubit version of (6.16)
which is a Hodge-non-diagonal but moduli independent real base.
These results also shed some light on the phenomenon that the fluctuations of the moduli are related to phase flip and bit
flip errors we encountered at the end of Section 5.6.3. Indeed, now we see that on the basis vectors |ABCi the flat covariant
derivatives with respect to the moduli act naturally as elementary error operations. As a byproduct of this the attractor equations
can be given an alternative explanation. For the attractor flow we have a three-qubit state with amplitudes associated with all
of the moduli dependent basis vectors |ABCi. We have seen that at the horizon only special combinations of the amplitudes
49
associated with special basis vectors survive. For example according to (5.138) for the BPS flow we have only amplitudes
multiplied by the basis states |000i and |111i. This means that at the horizon bit flip errors of the form σ1 ⊗ I ⊗ I and their
cyclic permutations acting on these basis vectors are suppressed [29]. These conditions can be expressed precisely in the form
of the BPS attractor equations i.e. (5.126) and their conjugates. This result is a quantum information theoretic reinterpretation
of the well-known property of supersymmetric attractors in the type IIB picture namely that in this case only the H3,0
and H0,3
parts of the cohomology survive [78].
6.3. Fermionic entanglement from extra dimensions
As a generalization of our considerations giving rise to qubits we consider the problem of obtaining entangled systems of
a more general kind from toroidal compactification [51]. The trick is to embed our simple systems featuring few qubits into
larger ones. Here we discuss the natural generalization of embedding qubits (based on entangled systems with distinguishable
constituents) into fermionic systems (based on entangled systems with indistinguishable ones [156, 157]). In the quantum
information theoretic context this possibility has already been elaborated [20], see section 7 7.5. Here we show that toroidal
compactifications also incorporate this idea quite naturally.
As in the special case of the ST U model we choose analytic coordinates for the complex torus such that the holomorphic
one-forms are defined as dwi = dui+z
ijdvj where now z
ij
, 1 ≤ i, j ≤ 3 is the period matrix of the torus with the convention
z
ij = x
ij − iyij
. (6.21)
For principally polarized Abelian varieties we have the additional constraints
z
ij = z
ji, yij > 0. (6.22)
We choose as usual Ω0 = dw1 ∧ dw2 ∧ dw3
, and the canonical orientation.
Now we exploit the full 20 dimensional space of H3
(T
6
, C). We expand ψ ∈ H3
(T
6
, C) in the basis
α0 = du1 ∧ du2 ∧ du3
, αij =
1
2
εii0j
0dui
0
∧ duj
0
∧ dvj
(6.23)
β
0 = −dv1 ∧ dv2 ∧ dv3
, βij =
1
2
εji0j
0dui ∧ dvi
0
∧ dvj
0
. (6.24)
One can then show that
Ω0 = α0 + z
ijαij + z
]
ijβ
ji − (Detz)β
0
(6.25)
where z
]
is the transposed cofactor matrix satisfying zz] = Det(z)1. One can check that the generalization of the identity of
(6.4) holds and e
−K = 8Dety.
An element ψ of H3
(T
6
, Z) can be expanded as
ψ = p
0α0 + P
ijαij − Qijβ
ij − q0β
0
. (6.26)
We can rewrite this as
ψ =
1
3!γABC f
A ∧ f
B ∧ f
C (6.27)
where
(f
1
, f 2
, f 3
, f 4
, f 5
, f 6
) ≡ (f
1
, f 2
, f 3
, f 1
, f 2
, f 3
) = (du1
, du2
, du3
, dv1
, dv2
, dv3
). (6.28)
Here ψABC has been generalized to a completely antisymmetric tensor of rank three with 20 independent components. Clearly
the independent components of γABC are identified with the 20 quantized charges (p
0
, Pij , Qij , q0) related to wrapping threebranes on the corresponding homology cycles. The explicit identification is given by
p
0 = γ123,


P
11 P
12 P
13
P
21 P
22 P
23
P
31 P
32 P
33

 =


γ231
γ232
γ233
γ311
γ312
γ313
γ121
γ122
γ123

 (6.29)
50
q
0 = γ123
,


Q11 Q12 Q13
Q21 Q22 Q23
Q31 Q32 Q33

 = −


γ123
γ131
γ112
γ223
γ231
γ212
γ323
γ331
γ312

 . (6.30)
Using the language of fermionic entanglement [156, 157] ψ can also be regarded as an unnormalized three fermion state with
six single particle states [20], as described in section 7 7.5.
Now we introduce the new moduli dependent basis vectors
e
A = f
A
0
SA0
A, SA0
A =

I I
z z

. (6.31)
One can then write
ψ =
1
3!ψA0B0C0

−ieK/2
e
A
0
∧ e
B0
∧ e
C
0

(6.32)
where
ψA0B0C0 = SA0
ASB0
BSC0
C
γABC (6.33)
and
S ≡ −ie−K/6S
−1 = −ie−K/6
(z − z)
−1

−z I
z −I

. (6.34)
In this new form the amplitudes ψABC depend on the charges and the moduli. Notice also that now we have the same matrix
S ∈ GL(6, C) acting on all indices of γABC . This reflects the fact known from the theory of quantum entanglement that the
SLOCC group [14, 156] for a quantum system consisting of indistinguishable subsystems (now with six single particle states
[20]) is represented by the same GL(6, C) matrices acting on each entry of a tensor representing the set of amplitudes (now of a
tripartite system). The basis states −ieK/2
e
A ∧ e
B ∧ e
C for 1 ≤ A < B < C ≤ 6 form an orthonormal basis with respect to the
inner product of (6.13).
It is instructive to see how one recovers the ST U case of the previous section. In particular one would like to see how the
indistinguishable character of the subsystems represented by ψ boils down to the distinguishable one of the corresponding threequbit system. In order to see this just notice that in the ST U case we merely have 8 nonzero amplitudes to be used in (6.33).
Namely we have γABC with labels 123, 123, . . . , 123, 123. Moreover, the 3 × 3 matrix z is now diagonal, hence the explicit
form of S is
S =
1
2
e
−K/6


−z
1
/y1 0 0 1/y1 0 0
0 −z
2
/y2 0 0 1/y2 0
0 0 −z
3
/y3 0 0 1/y3
z
1/y1 0 0 −1/y1 0 0
0 z
2/y2 0 0 −1/y2 0
0 0 z
3/y3 0 0 −1/y3


(6.35)
After switching to our usual ordering convention let us make the correspondence 321 ↔ 000, 321 ↔ 001 etc. meaning that the
labels 1 and 1, 2 and 2, 3 and 3 refer to the labels 0 and 1 of the first, second and third qubit. Looking at the structure of the
tensor product S ⊗ S ⊗ S and recalling that e
−K/2 =
p
8y
1y
2y
3 we quickly recover the structure of the three qubit state of
(6.19). (See also the definitions of (5.125) (5.122) and (5.46).)
Let us finally comment on the structure of BPS attractors [113] in our entanglement based approach. As in the ST U case the
attractor equations require that only the H3,0
and H0,3 parts of the cohomology classes are non-vanishing. This implies that for
our “state” of fermionic entanglement at the horizon we have
ψ = ψ321(−ieK/2
e
3 ∧ e
2 ∧ e
1
) − ψ321(−ieK/2
e
3 ∧ e
2 ∧ e
1
), (6.36)
where
ψ321 = −ψ321 = Z(zfix, p0
, q0, P, Q). (6.37)
According to the general theory [20] for classifying the SLOCC entanglement types [14] for tripartite fermionic systems with
six single particle states, such attractor states belong to the fermionic generalization of the usual GHZ state well-known for
51
three qubits. Hence our result on the reinterpretation of the attractor mechanism as a quantum information theoretic distillation
procedure in this fermionic context still holds.
In order to see this one has to solve the attractor equations [51, 113] with the result z = x − iy where
y =
1
2
√
D(p
0Q + P
]
)
−1
, x =
1
2
(2P Q − [p
0
q0 + Tr(P Q)]I)(p
0Q + P
]
)
−1
. (6.38)
The ST U case is recovered when using diagonal matrices for z = x − iy, P and Q. In these expressions the definition of D is
D = −(p
0
q0 + Tr(P Q))2 + 4Tr(P
]Q
]
) + 4p
0DetQ − 4q0DetP (6.39)
which is minus half of the usual quartic invariant of Freudenthal triple systems [36]. Here the Freudenthal system is the one
based on the cubic Jordan algebra of 3 × 3 matrices with complex entries (see also section 7 7.5).
One can then show that as the result of a distillation procedure the GHZ-like state at the horizon is of the form as given by
(5.138) with suitable replacements. First Cayley’s hyperdeterminant D has to be replaced by its generalization D as given by
(6.39). Moreover, the phase α of the central charge is determined by the equation
tan α =
p
0
pˆ
0
(6.40)
where pˆ
0
is the Freudenthal dual [41] of p
0
. Its explicit expression is
ˆp
0 =
2DetP + p
0Tr(P Q) + p
0
q0
√
−D
. (6.41)
The stabilized states |000i and |111i of (5.138) should be replaced by their “fermionic” counterparts (−ieK/2
e
3 ∧ e
2 ∧ e
1
) and
(−ieK/2
e
3 ∧ e
2 ∧ e
1
). These basis vectors should be evaluated at the stabilized values of the moduli as given by (6.38). Finally
the formula for the entropy as expected is
SBH = π
√
D. (6.42)
Based on our experience with the ST U case where according to (2.9) the entropy formula was given in terms of a genuine
tripartite measure, it is tempting to interpret T123 ≡ 4|D| as an entanglement measure for three fermions with six single particle
states as represented by the normalized state ψ ∈ ∧3V
∗ where V = C
6
. According to Ref. [20] within the realm of quantum
information the quantity T123 indeed works well as a basic quantity to characterize the entanglement types under the SLOCC
group GL(6, C). Within the context of black hole solutions the SLOCC group should be restricted to its real subgroup GL(6, R).
It is not difficult to see then that the different types of black holes correspond to the different entanglement types of fermionic
entanglement. This correspondence runs in parallel with the original observation of Kallosh and Linde [2] that the entanglement
types of three qubit states correspond to different types of ST U black holes.
6.4. Other entangled systems from extra dimensions
Finally let us comment on possible generalizations. One can show [51] that the idea of the attractor mechanism as a distillation procedure works nicely also for flux attractors [78, 158]. One can study this mechanism within the context of F-theory
compactifications on elliptically fibered Calabi-Yau four-folds [78]. Here the flux attractor equations are just a rephrasing of the
imaginary self duality condition [158] (ISD) ?6G = iG for the complex flux form defined as
G3 = F3 − τH3 (6.43)
where G is a combination of the type IIB NS and RR three-forms H3 and F3 into a new three-form G3 which has also a
dependence on a special type of new moduli
τ = a + ie−Φ (6.44)
the axion-dilaton field. The extra moduli can be incorporated into the formalism via an additional torus [51, 159, 160].
In the special case of choosing the Calabi-Yau space as the orbifold T
6/Z2 × Z2 one finds four-qubit systems [51]. Indeed, it
is convenient to incorporate the three-forms H and F into a complex four-form G. Then applying a correspondence similar to
(6.14)-(6.15) between the Hodge diagonal basis vectors for complex four-forms [160] and the four-qubit basis vectors one can
define a four-qubit state. This state depends on the quantized fluxes and the four moduli and it is of the usual form
|Gi = S4 ⊗ S3 ⊗ S2 ⊗ S1|gi. (6.45)
52
Here the extra S4 is featuring the axion-dilaton as z
4 ≡ τ and the explicit form of the 16 amplitudes of |gi is labelled as

g0000 g0001 g0010 g0100
g0111 g0110 g0101 g0011
=

−p
0 −p
1 −p
2 −p
3
−q0 q1 q2 q3

(6.46)

g1000 g1001 g1010 g1100
g1111 g1110 g1101 g1011
=

−P
0 −P
1 −P
2 −P
3
−Q0 Q1 Q2 Q3

. (6.47)
As an explicit example for this system one can revisit and reinterpret the solution found by Larsen and O’Connell [161] in
the language of four-qubit entangled systems. In this special case only 8 fluxes are switched on. They are (p
0
, q1, q2, q3) and
(Q0, P1
, P2
, P3
). Analysing the attractor equations, i.e. the ISD condition, one can show [161] that this configuration with 8
fluxes has a purely imaginary solution for the four moduli z
i
, i = 1, 2, 3, 4 of the form
z
1 = −i

−
Q0P
1
q2q3
P2P3p
0q1
1/4
, z2 = −i

−
Q0P
2
q1q3
P1P3p
0q2
1/4
(6.48)
z
3 = −i

−
Q0P
3
q1q2
P1P2p
0q3
1/4
, z4 = −i

−
p
0
q1q2q3
Q0P1P2P3
1/4
(6.49)
− sgn(Q0p
0
) = sgn(P
1
q1) = sgn(P
2
q2) = sgn(P
3
q3) = +1. (6.50)
Recall that z
4 = τ where τ = a + ie−φ
is the axion-dilaton. Now a = 0 hence −z
4 gives the stabilized value of the dilaton.
These results can be rephrased in the language of the state |Gi as the distillation of the attractor state
|Gif ix =
1
2
(a + d) (|0000i − |1111i) + 1
2
(a − d) (|0011i − |1100i) (6.51)
+
1
2
(b + c) (|0101i − |1010i) + 1
2
(b − c) (|0110i − |1001i).
Here
a = i(t + z), b = i(t − z), c = i(y − x), d = i(y + x) (6.52)
and
x = sgn(q1)
p
P1q1, y = sgn(q2)
p
P2q2, z = sgn(q3)
p
P3q3, t = −sgn(−Q0)
p
−Q0p
0. (6.53)
This state up to some phase conventions is of the same form as the normal form representative of the generic class of four-qubit
entangled states [120]. This is the only entanglement class with non-vanishing hyperdeterminant, which, in this case, is an order
24 polynomial built out of the four algebraically independent invariants [45, 64]. The state |Gi above is the result of a distillation
procedure similar in character to the one discussed in the black hole context.
Note that one half the norm squared of |Gi at the attractor point is analogous to the black hole potential in the three-qubit
case. Depending merely on the fluxes at the attractor point it should be an [SL(2)]⊗4
four-qubit invariant. For our example this
quantity is also related to the sum of the a gravitino and chiral fermion mass squares [159]. A quick calculation shows that
1
2
||G||2
f ix = 2I1 =
Z
F3 ∧ H3, (6.54)
where I1 is the quadratic four-qubit invariant [45].
Another interesting quantity to look at is the four-qubit generalization of Cayley’s hyperdeterminant. For the definition of this
[SL(2)]⊗4
and permutation invariant polynomial of order 24 we refer to the literature [45, 46]. Here we just give its explicit
form for our example
D4 = (−Q0P
1P
2P
3
)(p
0
q1q2q3)
Y
lkji∈(Z2)×4

(−1)l
t + (−1)k
z + (−1)j
y + (−1)ix

. (6.55)
It is easy to check that D4 > 0 due to our sign conventions of (6.50). A necessary condition for D4 6= 0 for this example of 8
nonvanishing fluxes is the nonvanishing of the 4 independent amplitudes of |Gif ix showing up in the 16 terms of the product.
53
The four-qubit hyperdeterminant D4 also plays an important role in the structure of two-center black hole solutions of the ST U
model [44].
Why only tori? Clearly one should be able to remove the rather disturbing restriction to toroidal compactifications by embarking on the rich field of Calabi-Yau compactifications. Notice in this respect that the decomposition of (6.11)-(6.12) in the Hodge
diagonal basis can then be used to reinterpret such formulae as qudits i.e. d-level systems with d = h
2,1 + 1. F-theoretical flux
compactifications for elliptically fibered Calabi-Yau fourfolds can then be associated with entangled systems comprising a qubit
(a T
2
accounting for the axion-dilaton) and a qudit coming from a Calabi-Yau three-fold (CY3). Alternatively, using instead of
CY3 the combination T
2 ×K3 we can have tripartite systems consisting of two qubits and a qudit. The idea that separable states
geometrically should correspond to product manifolds and entangled ones to fibered ones was already discussed in the literature,
for the simplest cases of two and three qubits. We also emphasize that though our main motivation was to account for the
occurrence of qubits in these exotic scenarios we have revealed that in the string theoretical context entangled systems of more
general kind than qubits should rather be considered. In particular for toroidal models we have seen that the natural arena where
these systems live is the realm of fermionic entanglement [156, 157] of subsystems with indistinguishable parts. Of course the
notion “fermionic” entanglement is simply associated with the structure of the cohomology of p-forms related to p-branes. It
would be interesting to explore further consequences of these ideas in connection with the black-hole/qubit correspondence.
7. THE FREUDENTHAL TRIPLE SYSTEM CLASSIFICATION OF ENTANGLEMENT CLASSES
There is a remarkable connection between 4-dimensional supergravity theories and what have come to be known as “groups
of type E7” [37, 38, 41, 42, 138, 139, 162–164]. These groups may be characterized by the FTS. In particular, the N = 8 theory
is related to the FTS defined over the Jordan algebra of 3 × 3 Hermitian matrices, which has an E7(7) automorphism symmetry.
Since the ST U model may be embedded in the N = 8 theory there should be a corresponding ST U Jordan algebra and FTS.
There is and, as we shall see, it is particularly simple.
Consequently, we would expect the elegant mathematics of Jordan algebras and Freudenthal triple systems to naturally capture
the entanglement classification of three qubits. Indeed, the FTS ranks, in a succinct algebraic manner, do indeed yield the correct
classification. The entanglement classes correspond to FTS ranks 0, 1, 2a, 2b, 2c, 3 and 4, or, for SLOCC* (SLOCC plus
permutations), simply 0, 1, 2, 3, 4. In fact, we would argue that this is perhaps the most natural classification scheme. This
is not only a matter of aesthetics. The classification of [14] based on the local entropies SA,B,C did not make the SL(2, C)
⊗3
symmetry manifest. While the hyperdeteminant is SLOCC-covariant, the local entropies are not; they are natural objects for a
classification based on local unitaries not SLOCC. This observation is important from the perspective of generalising to n qubits.
Three qubits is the only non-trivial data point we have for a full SLOCC classification. If we seek to generalise this result, we
should first formulate it in terms of the objects that will generalise, i.e. SLOCC-covariants. The FTS formulation is manifestly
SLOCC-covariant since the automorphism group coincides with the SLOCC-equivalence group.
More speculatively, by studying the FTS classification, one might hope to identify those algebraic features which would
usefully carry over to an n-qubit generalisation. There is in fact an n-qubit generalization of the FTS, but it is not yet clear how
it captures the entanglement classification [165].
7.1. Three qubit entanglement
The first SLOCC classification of three qubit entanglement was performed in [14] using a subset of the algebraically independent local unitary invariants and the 3-tangle.
The number of parameters needed to describe unnormalised LOCC (local unitary) inequivalent states is given by the dimension
of the space of orbits [166],
C
2 × C
2 × C
2
U(1) × SU(2) × SU(2) × SU(2), (7.1)
namely 16 − 10 = 6. This is also equivalent to the number of algebraically independent LU invariants [167],
1. The norm squared:
|Ψ|
2 = hΨ|ΨiΨ. (7.2)
2. The local entropies:
SA = 4 det ρA, SB = 4 det ρB, SC = 4 det ρC , (7.3)
54
TABLE V: The values of the local entropies SA, SB, and SC and the hyperdeterminant Det a are used to partition three-qubit
states into entanglement classes.
Class Representative Condition
Ψ SA SB SC Det a
Null 0 = 0 = 0 = 0 = 0 = 0
A-B-C |000i 6= 0 = 0 = 0 = 0 = 0
A-BC |010i + |001i 6= 0 = 0 6= 0 6= 0 = 0
B-CA |100i + |001i 6= 0 6= 0 = 0 6= 0 = 0
C-AB |010i + |100i 6= 0 6= 0 6= 0 = 0 = 0
W |100i + |010i + |001i 6= 0 6= 0 6= 0 6= 0 = 0
GHZ |000i + |111i 6= 0 6= 0 6= 0 6= 0 6= 0
where ρA, ρB, ρC are the doubly reduced density matrices:
ρA = TrBC |ΨihΨ|, ρB = TrCA |ΨihΨ|, ρC = TrAB |ΨihΨ|. (7.4)
3. The Kempe invariant [168]:
K = tr(ρA ⊗ ρBρAB) − tr(ρ
3
A) − tr(ρ
3
B)
= tr(ρB ⊗ ρC ρBC ) − tr(ρ
3
B) − tr(ρ
3
C )
= tr(ρC ⊗ ρAρCA) − tr(ρ
3
C ) − tr(ρ
3
A),
(7.5)
where ρAB, ρBC , ρCA are the singly reduced density matrices:
ρAB = TrC |ΨihΨ|, ρBC = TrA |ΨihΨ|, ρCA = TrB |ΨihΨ|. (7.6)
4. The 3-tangle [65]:
τABC = 4| Det aABC | (7.7)
where for the explicit expression[63, 169] see Eq.(2.3).
Hence, under local unitary operations the most general state may be written as a six real parameter generating solution [75].
For subsequent comparison with the ST U black hole we restrict our attention to states with real coefficients aABC . In this
case, one can show that there are five algebraically independent LU invariants [75]: Det a, SA, SB, SC and the norm hΨ|ΨiΨ,
corresponding to the dimension of
R2 × R2 × R2
SO(2) × SO(2) × SO(2), (7.8)
namely 8 − 3 = 5. Hence, the most general real three-qubit state can be described by just five parameters [75], conveniently
taken as four real numbers N0, N1, N2, N3 and an angle θ:
|Ψi = −N3 cos2
θ|001i − N2|010i + N3 sin θ cos θ|011i
− N1|100i − N3 sin θ cos θ|101i + (N0 + N3 sin2
θ)|111i.
(7.9)
7.1.1. Entanglement classification
Dur et al. [14] used simple arguments concerning the conservation of ranks of reduced density matrices to show that there ¨
are only six types of 3-qubit equivalence classes (or seven if we count the null state); only two of which show genuine tripartite
entanglement. They are as follows:
Null: The trivial zero entanglement orbit corresponding to vanishing states,
Null : 0. (7.10)
55
GHZ
W
Null
A-B-C
B-AC
C-AB
A-BC
(a) Onion structure
W GHZ
A-BC B-CA C-AB
A-B-C
Null Null
Separable
Bipartite
Tripartite
Entangled
Unentangled
(b) Hierarchy
FIG. 10: (a) Onion-like classification of SLOCC orbits. (b) Stratification. The arrows are non-invertible SLOCC
transformations between classes that generate the entanglement hierarchy. The partial order defined by the arrows is transitive,
so we may omit e.g. GHZ → A-B-C and A-BC → Null arrows for clarity.
Separable: Another zero entanglement orbit for completely factorisable product states,
A-B-C : |000i. (7.11)
Biseparable: Three classes of bipartite entanglement,
A-BC : |010i + |001i,
B-CA : |100i + |001i,
C-AB : |010i + |100i.
(7.12)
Note, these three classes are identified under SLOCC*.
W: Three-way entangled states that do not maximally violate Bell-type inequalities in the same way as the GHZ class. However,
they are robust in the sense that tracing out a subsystem generically results in a bipartite mixed state that is maximally
entangled under a number of criteria [14],
W : |100i + |010i + |001i. (7.13)
GHZ: Genuinely tripartite entangled Greenberger-Horne-Zeilinger [170] states. These maximally violate Bell-type inequalities but, in contrast to class W, are fragile under the tracing out of a subsystem since the resultant state is completely
unentangled,
GHZ : |000i + |111i. (7.14)
These classes and their representative states are summarised in Table V. They are characterised [14] by the vanishing or not of
the invariants listed in the table. Note that the Kempe invariant is redundant in this SLOCC classification. A visual representation
of these SLOCC orbits is provided by the onion-like classification [169] of Figure 1a.
These SLOCC equivalence classes are then stratified by non-invertible SLOCC operations into an entanglement hierarchy
[14] as depicted in Figure 1b. Note that no SLOCC operations (invertible or not) relate the GHZ and W classes; they are
genuinely distinct classes of tripartite entanglement. However, from either the GHZ class or W class one may use non-invertible
SLOCC transformations to descend to one of the biseparable or separable classes and hence we have a hierarchical entanglement
structure. For more on three qubit entanglement see [64, 67, 171–174].
56
7.2. Cubic Jordan algebras
A Jordan algebra J is vector space defined over a ground field F equipped with a bilinear product satisfying
X ◦ Y = Y ◦ X, X2
◦ (X ◦ Y ) = X ◦ (X2
◦ Y ), ∀ X, Y ∈ J. (7.15)
The class of cubic Jordan algebras are constructed as follows [35]. Let V be a vector space equipped with a cubic norm, i.e. a
homogeneous map of degree three, N : V → F s.t. N(λX) = λ
3N(X), ∀λ ∈ F, X ∈ V , with trilinear linearisation
N(X, Y, Z) :=1
6
[N(X + Y + Z) − N(X + Y ) − N(X + Z) − N(Y + Z)
+ N(X) + N(Y ) + N(Z)].
(7.16)
If V further contains a base point N(c) = 1, c ∈ V one may define the following three maps,
Tr : V → F; X 7→ 3N(c, c, X),
S : V × V → F; (X, Y ) 7→ 6N(X, Y, c),
Tr : V × V → F; (X, Y ) 7→ Tr(X) Tr(Y ) − S(X, Y ).
(7.17)
A cubic Jordan algebra J, with multiplicative identity 1 = c, may be derived from any such vector space if N is Jordan
cubic. That is: (i) the trace bilinear form (7.17) is non-degenerate (ii) the quadratic adjoint map, ]: J → J, uniquely defined by
Tr(X]
, Y ) = 3N(X, X, Y ), satisfies (X]
)
] = N(X)X, ∀X ∈ J. The Jordan product is then given by
X ◦ Y =
1
2

X × Y + Tr(X)Y + Tr(Y )X − S(X, Y )1

, (7.18)
where, X × Y is the linearisation of the quadratic adjoint, X × Y = (X + Y )
] − X] − Y
]
.
7.3. The Freudenthal triple system
Given a cubic Jordan algebra J defined over a field F, one is able to construct an FTS by defining the vector space F(J),
F(J) = F ⊕ F ⊕ J ⊕ J. (7.19)
An arbitrary element x ∈ F(J) may be written as a “2 × 2 matrix”,
x =

α A
B β
where α, β ∈ F and A, B ∈ J. (7.20)
The FTS comes equipped with a non-degenerate bilinear antisymmetric quadratic form, a quartic form and a trilinear triple
product [34, 36, 162, 175, 176]:
1. Quadratic form {x, y}: F × F → F
{x, y} = αδ − βγ + Tr(A, D) − Tr(B, C), (7.21a)
where
x =

α A
B β
, y =

γ C
D δ 
. (7.21b)
2. Quartic form q : F → F
q(x) = −2[αβ − Tr(A, B)]2 − 8[αN(A) + βN(B) − Tr(A
]
, B]
)]. (7.21c)
3. Triple product T : F × F × F → F which is uniquely defined by
{T(x, y, w), z} = q(x, y, w, z) (7.21d)
where q(x, y, w, z) is the full linearisation of q(x) such that q(x, x, x, x) = q(x).
57
The automorphism group is given by the set of invertible F-linear transformations preserving the quadratic and quartic forms
[34, 162],
Aut(F) = {σ ∈ IsoF(F)|q(σx) = q(x), {σx, σy} = {x, y}, ∀x, y ∈ F}. (7.22)
The automorphism group corresponds to the U-duality group of a variety 4-dimensional supergravities (see for example [134,
177] and the references therein). The conventional concept of matrix rank may be generalised to Freudenthal triple systems in a
natural and Aut(F) invariant manner. The rank of an arbitrary element x ∈ F is uniquely defined by [36, 176]:
Rankx = 1 ⇔ 3T(x, x, y) + x{x, y}x = 0 ∀y;
Rankx = 2 ⇔ ∃y s.t. 3T(x, x, y) + x{x, y}x 6= 0, T(x, x, x) = 0;
Rankx = 3 ⇔ T(x, x, x) 6= 0, q(x) = 0;
Rankx = 4 ⇔ q(x) 6= 0.
(7.23)
7.4. The 3-qubit Freudenthal triple system
Definition 1 (ST U cubic Jordan algebra) We define the ST U cubic Jordan algebra, denoted JST U , as the real vector space
R ⊕ R ⊕ R with elements,
A = (A1, A2, A3), (7.24)
and cubic norm,
N3(A) = A1A2A3. (7.25)
Using the cubic Jordan algebra construction (7.17), one finds
Tr(A, B) = A1B1 + A2B2 + A3B3, (7.26)
Then, using Tr(A]
, B) = 3N(A, A, B), the quadratic adjoint is given by
A
] = (A2A3, A1A3, A1A2), (7.27)
and therefore
(A
]
)
] = (A1A2A3A1, A1A2A3A2, A1A2A3A3)
= N(A)A.
(7.28)
It is not hard to check Tr(A, B) is non-degenerate and so N3 is Jordan cubic. Hence, we have a bona fide cubic Jordan algebra
JST U = R ⊕ R ⊕ R with product given by
A ◦ B = (A1B1, A2B2, A3B3). (7.29)
The structure and reduced structure groups are given by [SO(2, R)]3
and [SO(2, R)]2
respectively.
The 3-qubit cubic Jordan algebra is defined by simply promoting R to C,
Definition 2 (3-qubit cubic Jordan algebra) We define the 3-qubit cubic Jordan algebra, denoted as JABC (or more generally
as J3C), as the complex vector space C ⊕ C ⊕ C with elements:
A = (A1, A2, A3), (7.30)
and cubic norm,
N3(A) = A1A2A3. (7.31)
Definition 3 (3-qubit Freudenthal triple system) We define the 3-qubit Freudenthal triple system, denoted FABC , as the complex vector space,
FABC := C ⊕ C ⊕ JABC ⊕ JABC , (7.32)
with elements

α A = (A1, A2, A3)
B = (B1, B2, B3) β

. (7.33)
58
We identify the eight complex components of FABC with the three qubit wavefunction |ψi = aABC |ABCi,

α (A1, A2, A3)
(B1, B2, B3) β

↔

a111 (a001, a010, a100)
(a110, a101, a011) a000 
(7.34)
so that
|Ψi = aABC |ABCi ↔ Ψ := 
a111 (a001, a010, a100)
(a110, a101, a011) a000 
. (7.35)
Using (7.21c) one finds that the quartic norm ∆(Ψ) is related to Cayley’s hyperdeterminant by
∆(Ψ) = {T(Ψ, Ψ, Ψ), Ψ}
= 2 det γ
A = 2 det γ
B = 2 det γ
C
= −2 Det aABC ,
(7.36)
The triple product maps a state Ψ, which transforms as a (2, 2, 2) of [SL(2, C)]3
, to another state T(Ψ, Ψ, Ψ), cubic in the state
vector coefficients, also transforming as a (2, 2, 2). Explicitly, T(Ψ, Ψ, Ψ) may be written as
T(Ψ, Ψ, Ψ) = TABC |ABCi (7.37)
where TABC takes one of three equivalent forms
TA3B1C1 = 
A1A2 aA1B1C1
(γ
A)A2A3
TA1B3C1 = 
B1B2 aA1B1C1
(γ
B)B2B3
TA1B1C3 = 
C1C2 aA1B1C1
(γ
C )C2C3
.
(7.38)
The γ’s are related to the local entropies of section 7 7.1 by
SA = 4h
tr γ
B†
γ
B + tr γ
C†
γ
C
i
, tr γ
A†
γ
A =
1
8

SB + SC − SA

(7.39)
and their cyclic permutations. This permits us to link T to the norm, local entropies and the Kempe invariant of section 7 7.1:
hT|TiT =
2
3
(K − |ψ|
6
) + 1
16 |ψ|
2
(SA + SB + SC ). (7.40)
Having couched the 3-qubit system within the FTS framework we may assign an abstract FTS rank (7.23) to an arbitrary state
Ψ:
RankΨ = 1 ⇔ Υ(Ψ, Ψ, Φ) = 0, Ψ 6= 0;
RankΨ = 2 ⇔ T(Ψ) = 0, Υ(Ψ, Ψ, Φ) 6= 0;
RankΨ = 3 ⇔ ∆(Ψ) = 0, T(Ψ) 6= 0;
RankΨ = 4 ⇔ ∆(Ψ) 6= 0.
(7.41)
Strictly speaking, the automorphism group Aut(FABC ) is not simply SL(2, C) × SL(2, C) × SL(2, C) but includes a semidirect product with the interchange triality A ↔ B ↔ C. The rank conditions are invariant under this triality. Hence the ranks
naturally provide an SLOCC* classification. However, as we shall demonstrate, the set of rank 2 states may be subdivided into
three distinct classes which are inter-related by this triality. In the next section we show that these rank conditions give the
correct entanglement classification of three qubits as in Table VI.
7.4.1. The FTS rank entanglement classes
a. Rank 1 and the class of separable states A non-zero state Ψ is rank 1 if and only if
Υ(Ψ, Ψ, Φ) := 3T(Ψ, Ψ, Φ) + {Ψ, Φ}Ψ = 0, ∀ Φ. (7.42)
The weaker condition T(Ψ, Ψ, Ψ) = 0 implies that there is at most one non-vanishing γ since,
(γ
A)A1A2
(γ
C )C1C2 = 
B1B2

Z1Z2 aA1B1Z1 aA2B2Z2
(γ
C )C1C2
= 
B2B1 aA1B1C1 TA2B2C2 + 
B1B2 aA2B2C1 TA1B1C2
,
(7.43)
59
Class Rank FTS rank condition
vanishing non-vanishing
Null 0 Ψ −
A-B-C 1 3T(Ψ, Ψ, Φ) + {Ψ, Φ}Ψ Ψ
A-BC 2a T(Ψ, Ψ, Ψ) γ
A
B-CA 2b T(Ψ, Ψ, Ψ) γ
B
C-AB 2c T(Ψ, Ψ, Ψ) γ
C
W 3 ∆(Ψ) T(Ψ, Ψ, Ψ)
GHZ 4 − ∆(Ψ)
TABLE VI: The entanglement classification of three qubits as according to the FTS rank system.
and similarly for (γ
B)B1B2
(γ
A)A1A2
and (γ
C )C1C2
(γ
B)B1B2
. In component form Υ is given by,
−ΥA1B1C1 =
A2A3 bA3B1C1
(γ
A)A1A2
+ 
B2B3 bA1B3C1
(γ
B)B1B2
+ 
C2C3 bA1B1C3
(γ
C )C1C2
(7.44)
where
|φi = bABC |ABCi ↔ Φ = 
b111 (b001, b010, b100)
(b110, b101, b011) b000 
. (7.45)
Hence, (7.42) implies all three gammas must vanish. Using (7.39) it is then clear that all three local entropies vanish.
Conversely, SA = SB = SC = 0 implies that each of the three γ’s vanish and the rank 1 condition is satisfied. Hence FTS
rank 1 is equivalent to the class of separable states as in Table VI.
b. Rank 2 and the class of biseparable states A nonzero state Ψ is rank 2 or less if and only if T(Ψ, Ψ, Ψ) = 0, which
implies there is at most one non-vanishing γ. To be rank > 1 there must exist some Φ such that 3T(Ψ, Ψ, Φ) + {Ψ, Φ}Ψ 6= 0,
which implies there is at least one non-vanishing γ. Hence, rank 2 states have precisely one nonzero γ.
Using (7.39) it is clear that the choices γ
A 6= 0 or γ
B 6= 0 or γ
C 6= 0 give SA = 0, SB,C 6= 0 or SB = 0, SC,A 6= 0
or SC = 0, SA,B, 6= 0, respectively. These are precisely the conditions for the biseparable class A-BC or B-CA or C-AB
presented in Table V.
Conversely, using (7.39) and the fact that the local entropies and tr(γ
†γ) are positive semidefinite, we find that all states in
the biseparable class are rank 2, the particular subdivision being given by the corresponding non-zero γ. Hence FTS rank 2 is
equivalent to the class of biseparable states as in Table VI.
c. Rank 3 and the class of W-states A non-zero state Ψ is rank 3 if ∆(Ψ) = −2 Det a = 0 but T(Ψ, Ψ, Ψ) 6= 0. From
(7.38) all three γ’s are then non-zero but from (7.36) all have vanishing determinant. In this case (7.39) implies that all three
local entropies are non-zero but Det a = 0. So all rank 3 Ψ belong to the W-class.
Conversely, from (7.39) it is clear that no two γ’s may simultaneously vanish when all three S’s > 0. We saw in section 7 7.4 7.4.1 a that T(Ψ, Ψ, Ψ) = 0 implied at least two of the γ’s vanish. Consequently, for all W-states T(Ψ, Ψ, Ψ) 6= 0 and,
therefore, all W-states are rank 3. Hence FTS rank 3 is equivalent to the class of W-states as in Table VI.
d. Rank 4 and the class of GHZ-states The rank 4 condition is given by ∆(Ψ) 6= 0 and, since for the 3-qubit FTS ∆(Ψ) =
−2 Det a, we immediately see that the set of rank 4 states is equivalent to the GHZ class of genuine tripartite entanglement as in
Table VI.
Note, Aut(FABC ) acts transitively only on rank 4 states with the same value of ∆(Ψ) as in the standard treatment. The GHZ
class really corresponds to a 1-dimensional space of orbits parametrised by ∆.
In summary, we have demonstrated that each rank corresponds to one of the entanglement classes described in section 7 7.1.
7.4.2. SLOCC orbits
We now turn our attention to the coset parametrisation of the entanglement classes. The coset space of each orbit (i =
1, 2, 3, 4) is given by G/Hi where G = [SL(2, C)]3
is the SLOCC group and Hi ⊂ [SL(2, C)]3
is the stability subgroup
leaving the representative state of the ith orbit invariant. We proceed by considering the infinitesimal action of Aut(F) on the
representative states of each class. The subalgebra annihilating the representative state gives, upon exponentiation, the stability
group H. Note, der(JABC ) is empty due to the associativity of JABC . Consequently, Str(JABC ) = L1C ⊕ Str0(JABC )
has complex dimension 3, while Str0(JABC ) is now simply LJ0 and has complex dimension 2. Recall, Str(JABC ) and
Str0(JABC ) generate [SO(2, C)]3
and [SO(2, C)]2
, respectively the structure and reduced structure groups of JC.
60
Class Orbits dim Projective orbits dim
Separable [SL(2, C)]3
[SO(2, C)]2 n C3
4
[SL(2, C)]3
[SO(2, C) n C]
3
3
Biseparable [SL(2, C)]3
O(3, C) × C
5
[SL(2, C)]3
O(3, C) × (SO(2, C) n C)
4
W
[SL(2, C)]3
C2
7
[SL(2, C)]3
SO(2, C) n C2
6
GHZ [SL(2, C)]3
[SO(2, C)]2
7
[SL(2, C)]3
[SO(2, C)]2
7
TABLE VII: Coset spaces of the orbits of the 3-qubit state space C
2 ⊗ C
2 ⊗ C
2 under the action of the SLOCC group
[SL(2, C)]3
.
Class FTS Rank ∆(Ψ) Orbits dim
Separable 1 = 0 [SL(2, R)]3
[SO(1, 1)]2 n R3
4
Biseparable 2 = 0 [SL(2, R)]3
O(2, 1) × R
5
W 3 = 0 [SL(2, R)]3
R2
7
GHZ 4 < 0
[SL(2, R)]3
[SO(1, 1)]2
7
GHZ 4 > 0
[SL(2, R)]3
[U(1)]2
7
GHZ 4 > 0
[SL(2, R)]3
[U(1)]2
7
TABLE VIII: Coset spaces of the orbits of the real case J3R = R ⊕ R ⊕ R under [SL(2, R)]3
.
The results are summarised in Table VII. To be clear, in the preceding analysis we have regarded the three-qubit state as a
point in C
2 ⊗ C
2 ⊗ C
2
, the philosophy adopted in, for example, [166, 167, 178]. We could have equally well considered the
projective Hilbert space regarding states as rays in C
2 ⊗ C
2 ⊗ C
2
, that is, identifying states related by a global complex scalar
factor, as was done in [67, 169, 179]. The coset spaces obtained in this case are also presented in Table VII, the dimensions of
which agree with the results of [64, 169]. Note that the three-qubit separable projective coset is just a direct product of three
individual qubit cosets SL(2, C)/ SO(2, C) n C. Furthermore, the biseparable projective coset is just the direct product of the
two entangled qubits coset [SL(2, C)]2/ O(3, C) and an individual qubit coset.
As noted in [3, 180], the case of real qubits or “rebits” is qualitatively different from the complex case. An interesting observation is that on restricting to real states the GHZ class actually has two distinct orbits, characterised by the sign of ∆(Ψ).
This difference shows up in the cosets in the different possible real forms of [SO(2, C)]2
. For positive ∆(Ψ) there are two disconnected orbits, both with [SL(2, R)]3/[U(1)]2
cosets, while for negative ∆(Ψ) there is one orbit [SL(2, R)]3/[SO(1, 1, R)]2
.
In which of the two positive ∆(Ψ) orbits a given state lies is determined by the sign of the eigenvalues of the three γ’s, as
shown in Table VIII. This phenomenon also has its counterpart in the black-hole context [28, 59, 89, 134, 141, 181], where the
two disconnected ∆(Ψ) > 0 orbits are given by 1/2-BPS black holes and non-BPS black holes with vanishing central charge
respectively [134].
7.5. Fermionic entanglement classification from the Freudenthal triple system
The 3-qubit Freudenthal triple system can be generalised to classify the entanglement of several other multipartite systems
simply by considering different Jordan algebras. In particular, the FTS naturally captures the structure of entanglement for
various multipartite systems of both distinguishable and indistinguishable constituents [20, 182]. While there is a significant
body of literature on the entanglement classification of distinguishable multipartite systems, much less is known for indistinguishable constituents. For bipartite fermionic and bosonic systems a number of useful results exist [183–188]. For example, a
two-fermion systems with 2k single-particle states admits a Schmidt-like decomposition [187, 188].
To differentiate the various possible distinguishable and indistinguishable (bosonic/fermionic) systems we will denote the
basis vectors for a k-level distinguishable, indistinguishable-bosonic and indistinguishable-fermionic system by, ei
, bi and fi
,
61
Space F (H) Aut(F) Class Representatives
V3 C
6 SL(6, C)
GHZ √1
2
(f1 ∧ f2 ∧ f3 + f4 ∧ f5 ∧ f6)
W √1
3
(f4 ∧ f2 ∧ f3 + f1 ∧ f5 ∧ f3 + f1 ∧ f2 ∧ f6)
Biseparable √1
2
(f1 ∧ f2 ∧ f3 + f1 ∧ f5 ∧ f6)
Separable f1 ∧ f2 ∧ f3
C
2 ⊗
V2 C
4 SL(2, C) × SL(4, C)
GHZ √1
2
(e0 ⊗ (f0 ∧ f1) + e1 ⊗ (f2 ∧ f3))
W √1
3
(e0 ⊗ (f2 ∧ f3) + e1 ⊗ (f0 ∧ f3) + e1 ⊗ (f2 ∧ f1))
Biseparable (a) √1
2
e0 ⊗ (f0 ∧ f1 + f2 ∧ f3)
Biseparable (b) √1
2
(e0 ⊗ (f0 ∧ f1) + e1 ⊗ (f0 ∧ f3))
Separable e0 ⊗ (f0 ∧ f1)
C
2 ⊗ C
2 ⊗ C
2 SL(2, C) × SL(2, C) × SL(2, C)
GHZ √1
2
(e0 ⊗ e0 ⊗ e0 + e1 ⊗ e1 ⊗ e1)
W √1
3
(e1 ⊗ e0 ⊗ e0 + e0 ⊗ e1 ⊗ e0 + e0 ⊗ e0 ⊗ e1)
Biseparable (a) √1
2
(e0 ⊗ (e0 ⊗ e0 + e1 ⊗ e1))
Biseparable (b) √1
2
(e0 ⊗ e0 ⊗ e0 + e1 ⊗ e0 ⊗ e1)
Biseparable (c) √1
2
((e0 ⊗ e0 + e1 ⊗ e1) ⊗ e0)
Separable e0 ⊗ e0 ⊗ e0
C
2 ⊗ Sym2
(C
2
) SL(2, C) × SL(2, C)
GHZ √1
2
(e0 ⊗ (b0 ⊗ b0) + e1 ⊗ (b1 ⊗ b1))
W √1
3
(e1 ⊗ (b0 ⊗ b0) + e0 ⊗ (b1 ⊗ b0 + b0 ⊗ b1))
Biseparable (a) √1
2
(e0 ⊗ (b0 ⊗ b0 + b1 ⊗ b1))
Separable e0 ⊗ (b0 ⊗ b0)
Sym3
(C
2
) SL(2, C)
GHZ √1
2
(b0 ⊗ b0 ⊗ b0 + b1 ⊗ b1 ⊗ b1)
W √1
3
(b1 ⊗ b0 ⊗ b0 + b0 ⊗ b1 ⊗ b0 + b0 ⊗ b0 ⊗ b1)
Separable b0 ⊗ b0 ⊗ b0
TABLE IX: Representatives of SLOCC orbits of quantum mechanical systems classified via Freudenthal’s construction [182].
where i = 1, . . . , k, respectively. The n-partite basis vectors are then given by,
ei1 ⊗ ei2 ⊗ · · · ⊗ ein
, b(i1 ⊗ bi2 ⊗ · · · ⊗ bin)
, fi1 ∧ fi2 ∧ · · · ∧ fin
. (7.46)
The two simplest examples we consider are essentially degenerations of the 3-qubit system F(J3C), given by replacing J3C
with J2C = C⊕C and JC = C. The cubic norms of J2C and JC are given by setting A2 = A3 and A1 = A2 = A3, respectively,
NJ2C
(A) = A1A
2
2
, NJ3C
(A) = A
3
1
. (7.47)
Since JC ⊂ J2C ⊂ J3C, clearly F(JC) ⊂ F(J2C) ⊂ F(J3C). As vector spaces F(JC) and F(J2C) are given by Sym3
(C
2
) and
C
2 ⊗ Sym2
(C
2
), respectively. The former is the Hilbert space of three indistinguishable bosonic quibits, while the later corresponds to the Hilbert space of a single distinguishable qubit and two indistinguishable bosonic quibits. Using the identification
between Ψ ∈ F(J3C) and aABC |ABCi given in (7.35), elements in F(J2C) and F(JC) can be written in terms of the appropriate
symmetrizations, i.e. aA(BC) and a(ABC)
, respectively. The antisymmetric bilinear form, quartic norm and triple product are
then simply given by symmetrizing those of F(J3C). See [139, 182] for details.
The automorphism (SLOCC) groups are given by SL(2, C)A × SL(2, C)(BC) and SL(2, C)(ABC)
, under which aA(BC)
and a(ABC)
transform as a (2, 3) and a 4, respectively. Just as in the conventional 3-qubit case, the orbit (“entanglement”)
classification is given by the FTS ranks defined in (7.23). The classes/orbits and their representative states are given in Table IX
[182]. These essentially have the same structure as the 3-qubit case. One subtlety is that the biseparable class is absent for
F(JC). This is a consequence of NJ3C
(A) = 0 ⇒ A = 0. The corresponding orbit classification over the reals is given in
[139]. The real case underlies the structure of the ST2
and T
3 models of N = 2 supergravity coupled to two and one vector
multiplets respectively. The analysis of the single-centre extremal black hole solutions in these models, via the orbits, is given
in [28, 103, 114, 134, 138, 189].
These bosonic systems were embedded in the 3-qubit FTS. Going the other way, i.e. embedding the 3-qubit system in
larger FTSs, we can accommodate a 3-fermion system. As pointed out in [20] the first non-trivial 3-fermion system has 6-
level constituents, since the the 5-level and 4-level cases may be mapped to 2- and 1-fermion systems, respectively, using
V3 C
5 ∼=
V2 C
5
and V3 C
4 ∼=
V1 C
4
. The system of three 6-level fermions has Hilbert space V3 C
6
.
Let {f1, f2, f3, f¯1 ≡ f4, f¯2 ≡ f5, f¯3 ≡ f6} be an orthonormal basis of C
6
, and let x ∧ y ∧ z denote the normalized wedge
product of the vectors x, y, z ∈ C
6
:
x ∧ y ∧ z =
1
√
6
(x ⊗ y ⊗ z + y ⊗ z ⊗ x + z ⊗ x ⊗ y − x ⊗ z ⊗ y − z ⊗ y ⊗ x − y ⊗ x ⊗ z) (7.48)
62
Then a generic (unnormalised) 3-fermion state may be written as
|Pi =
X
1≤a<b<c≤¯3
Pabcfa ∧ fb ∧ fc. (7.49)
The state space coincides with the FTS defined over the Jordan algebra H3(C˜
C) of 3 × 3 Hermitian matrices over the complexified split-complexes [36, 190], or, more simply, the Jordan algebra M3(C) of 3 × 3 complex matrices [20],
F3-fermion = C ⊕ C ⊕ M3(C) ⊕ M3(C). (7.50)
The cubic norm on M3(C) is simply given by the determinant and the remaining Jordan/FTS structures then follow from the
definitions given in section 7 7.2 and section 7 7.3.
Explicitly, for x = (α, β, A, B) ∈ F3-fermion we have
α = P123 β = P¯1¯2¯3 A =


P1¯2¯3 P1¯3¯1 P1¯1¯2
P2¯2¯3 P2¯3¯1 P2¯1¯2
P3¯2¯3 P3¯3¯1 P3¯1¯2

 B =


P¯123 P¯131 P¯112
P¯223 P¯231 P¯212
P¯323 P¯331 P¯312

 . (7.51)
Note, the conventional 3-qubit system is given by the sub Jordan algebra of diagonal matrices in M3(C), in which case the
quartic norm reduces to Cayley’s hyperdeterminant [20].
The automorphism group is given by SL(6, C), which partitions the state space into four orbits given precisely by the ranks, as
in the 3-qubit case. Of course, the GHZ class is actually a 1-dimensional space of orbits parametrised by the quartic norm, which
collapses to a single orbit under GL(6, C). The representative states are given Table IX. Finally, there is an intermediate FTS
sitting between F3C and F3-fermion, given by the Jordan algebra C ⊕ M2(C), with cubic norm a det(A) for a ∈ C, A ∈ M2(C),
which describes a single distinguishable qubit with two 4-level fermions [182]. The entanglement classes are given in Table IX
and further details may be found in [182].
8. CONCLUSIONS
Our purpose in this review has been to highlight the numerous (and still growing) useful ways in which black holes in string
theory can inform qubit entanglement in QIT and vice-versa, whether or not there is physical connection between the two.
These include not only the originally discovered relations between the U-duality invariant entropies of the black holes and
the corresponding entanglement measures in QIT, and the more recent work on the attractor mechanism and concurrence and
classifying four qubit entanglement and Freudenthal triple systems, but also less familiar results on the relation to Hamming
codes, geometric hyperplanes and Mermin Squares. All this suggests that there is till much more to be uncovered.
Acknowledgement
We would like to thank Samson Abramsky, Anna Ceresole, Alessio Marrani, Philip Gibbs and William Rubens for helpful
contributions. The work of L. B. is supported by an Imperial College Junior Research Fellowship. The work of M. J. D. is
supported by the STFC under rolling grant ST/G000743/1. P. L. would like to acknowledge the support provided by the New
Hungary Development Plan (Project ID: TAMOP-4.2.1/B-09/1/KMR-2010-002). ´
[1] M. J. Duff, Phys. Rev. D76, 025017 (2007), hep-th/0601134.
[2] R. Kallosh and A. Linde, Phys. Rev. D73, 104033 (2006), hep-th/0602061.
[3] P. Levay, Phys. Rev. ´ D74, 024030 (2006), hep-th/0603136.
[4] M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information (Cambridge University Press, New York, NY, USA,
2000), ISBN 0-521-63503-9.
[5] J. D. Bekenstein, Phys. Rev. D7, 2333 (1973).
[6] S. W. Hawking, Commun. Math. Phys. 43, 199 (1975).
[7] M. B. Plenio and S. Virmani, Quant. Inf. Comp. 7, 1 (2007), quant-ph/0504163.
[8] E. Cremmer and B. Julia, Phys.Lett. B80, 48 (1978).
[9] E. Cremmer and B. Julia, Nucl. Phys. B159, 141 (1979).
[10] M. J. Duff and J. X. Lu, Nucl. Phys. B347, 394 (1990).
[11] C. M. Hull and P. K. Townsend, Nucl. Phys. B438, 109 (1995), hep-th/9410167.
63
[12] N. Obers and B. Pioline, Phys.Rept. 318, 113 (1999), hep-th/9809039.
[13] C. H. Bennett, S. Popescu, D. Rohrlich, J. A. Smolin, and A. V. Thapliyal, Phys. Rev. A63, 012307 (2000), quant-ph/9908073.
[14] W. Dur, G. Vidal, and J. I. Cirac, Phys. Rev. ¨ A62, 062314 (2000), quant-ph/0005115.
[15] M. J. Duff and S. Ferrara, Phys. Rev. D76, 025018 (2007), quant-ph/0609227.
[16] P. Levay, Phys. Rev. ´ D75, 024024 (2007), hep-th/0610314.
[17] M. J. Duff and S. Ferrara, Phys. Rev. D76, 124023 (2007), 0704.0507.
[18] P. Levay, M. Saniga, and P. Vrana, Phys. Rev. ´ D78, 124022 (2008), 0808.3849.
[19] P. Levay, M. Saniga, P. Vrana, and P. Pracna, Phys. Rev. D79, 084036 (2009), 0903.0541.
[20] P. Levay and P. Vrana, Phys. Rev. ´ A78, 022329 (2008), 0806.4076.
[21] P. Vrana and P. Levay, Journal of Physics A: Mathematical and Theoretical ´ 42, 285303 (2009), 0902.2269, URL http://stacks.
iop.org/1751-8121/42/i=28/a=285303.
[22] L. Borsten, D. Dahanayake, M. J. Duff, A. Marrani, and W. Rubens, Phys. Rev. Lett. 105, 100507 (2010), 1005.4915.
[23] L. Borsten, M. Duff, A. Marrani, and W. Rubens, Eur.Phys.J.Plus 126, 37 (2011), 1101.3559.
[24] S. Ferrara, R. Kallosh, and A. Strominger, Phys. Rev. D52, 5412 (1995), hep-th/9508072.
[25] A. Strominger, Phys. Lett. B383, 39 (1996), hep-th/9602111.
[26] S. Ferrara and R. Kallosh, Phys. Rev. D54, 1514 (1996), hep-th/9602136.
[27] M. J. Duff, J. T. Liu, and J. Rahmfeld, Nucl. Phys. B459, 125 (1996), hep-th/9508094.
[28] S. Bellucci, S. Ferrara, A. Marrani, and A. Yeranyan, Entropy 10, 507 (2008), 0807.3503.
[29] P. Levay, Phys. Rev. ´ D76, 106011 (2007), 0708.2799.
[30] P. Levay and S. Szalay, Phys.Rev. D82, 026002 (2010), 1004.2346.
[31] P. Levay and S. Szalay, Phys.Rev. D83, 045005 (2011), 1011.4180.
[32] P. Levay, Phys.Rev. D82, 026003 (2010), 1004.3639.
[33] L. Borsten, D. Dahanayake, M. J. Duff, W. Rubens, and H. Ebrahim, Phys. Rev. A80, 032326 (2009), 0812.3322.
[34] H. Freudenthal, Nederl. Akad. Wetensch. Proc. Ser. 57, 218 (1954).
[35] K. McCrimmon, A Taste of Jordan Algebras (Springer-Verlag New York Inc., New York, 2004), ISBN 0-387-95447-3.
[36] S. Krutelevich, J. Algebra 314, 924 (2007), math/0411104.
[37] M. Gunaydin, G. Sierra, and P. K. Townsend, Nucl. Phys. ¨ B242, 244 (1984).
[38] M. Gunaydin, G. Sierra, and P. K. Townsend, Phys. Lett. ¨ B133, 72 (1983).
[39] M. Gunaydin, G. Sierra, and P. K. Townsend, Nucl. Phys. ¨ B253, 573 (1985).
[40] L. Borsten, Fortschr. Phys. 56, 842 (2008).
[41] L. Borsten, D. Dahanayake, M. J. Duff, and W. Rubens, Phys. Rev. D80, 026003 (2009), 0903.5517.
[42] S. Ferrara, A. Marrani, and A. Yeranyan, Phys.Lett. B701, 640 (2011), 1102.4857.
[43] S. Ferrara, A. Marrani, E. Orazi, R. Stora, and A. Yeranyan, J.Math.Phys. 52, 062302 (2011), 1+31 pages/ v2: amendments in Sec. 9,
App. C added, other minor refinements, Refs. added/ v3: Ref. added, typos fixed. To appear on J.Math.Phys, 1011.5864.
[44] P. Levay, Phys.Rev. D84, 025023 (2011), 1104.0144.
[45] J.-G. Luque and J.-Y. Thibon, Phys. Rev. p. 042303 (2003), quant-ph/0212069.
[46] P. Levay, Journal of Physics A Mathematical General ´ 39, 9533 (2006), arXiv:quant-ph/0605151.
[47] P. Gibbs (2010), 1010.4219.
[48] S. Bellucci, A. Marrani, and R. Roychowdhury, J.Math.Phys. 52, 082302 (2011), 1+39 pages, 1011.0705.
[49] P. Ribeiro and R. Mosseri, Physical Review Letters 106, 180502 (2011), 1101.2828.
[50] L. Borsten, D. Dahanayake, M. J. Duff, W. Rubens, and H. Ebrahim, Phys. Rev. Lett. 100, 251602 (2008), 0802.0840.
[51] P. Levay (2011), 1109.0361.
[52] S. Gukov, C. Vafa, and E. Witten, Nucl.Phys. B584, 69 (2000), hep-th/9906070.
[53] M. A. Ronan, Eur. J. Comb. 8, 179 (1987), ISSN 0195-6698, URL http://dl.acm.org/citation.cfm?id=38247.38256.
[54] D. Gottesman, Phys. Rev. A 54, 1862 (1996), arXiv:quant-ph/9604038.
[55] P. Levay, in ´ Springer Proceedings in Physics, edited by S. Bellucci (2010), vol. 134 of Springer Proceedings in Physics, p. 85.
[56] N. D. Mermin, Physical Review Letters 65, 1838 (1990).
[57] P. Vrana and P. Levay (2009), 0906.3655.
[58] B. L. Cerchiai and B. van Geemen, Journal of Mathematical Physics 51, 122203 (2010), 1003.4255.
[59] L. Borsten, D. Dahanayake, M. J. Duff, H. Ebrahim, and W. Rubens, Phys. Rep. 471, 113 (2009), 0809.4685.
[60] L. Borsten, D. Dahanayake, M. J. Duff, and W. Rubens, Phys. Rev. D81, 105023 (2010), 0908.0706.
[61] M. Rios (2011), 1102.1193.
[62] F. Verstraete, J. Dehaene, and B. De Moor, Phys. Rev. A68, 012103 (2003), quant-ph/0105090.
[63] A. Cayley, Camb. Math. J. 4 (1845) 193–209.
[64] I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, Discriminants, Resultants and Multidimensional Determinants (Birkhauser, ¨
Boston, 1994), ISBN 0-8176-3660-9.
[65] V. Coffman, J. Kundu, and W. K. Wootters, Phys. Rev. A61, 052306 (2000), quant-ph/9907047.
[66] P. Levay, Phys. Rev. ´ A71, 012334 (2005), quant-ph/0403060.
[67] D. C. Brody, A. C. T. Gustavsson, and L. P. Hughston, J. Phys.: Conf. Ser. 67, 012044 (2007), quant-ph/0612117.
[68] A. Sen and C. Vafa, Nucl. Phys. B455, 165 (1995), hep-th/9508064.
[69] A. Gregori, C. Kounnas, and P. M. Petropoulos, Nucl. Phys. B553, 108 (1999), hep-th/9901117.
[70] K. Behrndt, R. Kallosh, J. Rahmfeld, M. Shmakova, and W. K. Wong, Phys. Rev. D54, 6293 (1996), hep-th/9608059.
[71] C. M. Caves, C. A. Fuchs, and C. A. Rungta, Found. Phys. Lett. 14, 199 (2001), quant-ph/0009063.
[72] P. K. Tripathy and S. P. Trivedi, JHEP 03, 022 (2006), hep-th/0511117.
64
[73] R. Kallosh, N. Sivanandam, and M. Soroush, JHEP 03, 060 (2006), hep-th/0602005.
[74] A. Sen, Mod. Phys. Lett. A10, 2081 (1995), hep-th/9504147.
[75] A. Acin, A. Andrianov, E. Jane, and R. Tarrach, J. Phys. A34, 6725 (2001), quant-ph/0009107.
[76] E. Cartan, Œeuvres completes ` , Editions du Centre National de la Recherche Scientifique (1984).
[77] R. Kallosh and B. Kol, Phys. Rev. D53, 5344 (1996), hep-th/9602014.
[78] K. Becker, M. Becker, and J. H. Schwarz, String Theory and M-Theory (2007).
[79] S. Ferrara and R. Kallosh, Phys. Rev. D73, 125005 (2006), hep-th/0603247.
[80] H. Lu, C. N. Pope, and K. S. Stelle, Nucl. Phys. B476, 89 (1996), hep-th/9602140.
[81] M. Planat and M. R. Kibler, ArXiv e-prints (2008), 0807.3650.
[82] L. Manivel, J. Algebra 304, 457 (2006), math/0507118.
[83] Alberto Elduque, Rev. Mat. Iberoamericana 23, 57 (2007), math/0507282.
[84] M. Cvetic and A. A. Tseytlin, Phys. Rev. D53, 5619 (1996), hep-th/9512031.
[85] S. Ferrara, E. G. Gimon, and R. Kallosh, Phys. Rev. D74, 125018 (2006), hep-th/0606211.
[86] J. M. Maldacena, G. W. Moore, and A. Strominger (1999), hep-th/9903163.
[87] S. Ferrara and R. Kallosh, Phys. Rev. D54, 1525 (1996), hep-th/9603090.
[88] L. Andrianopoli, R. D’Auria, and S. Ferrara, Phys. Lett. B411, 39 (1997), hep-th/9705024.
[89] S. Ferrara and M. Gunaydin, Int. J. Mod. Phys. ¨ A13, 2075 (1998), hep-th/9708025.
[90] S. E. Payne and J. Thas, Finite Generalized Quadrangles, EMS Series of Lectures in Mathematics (European Mathematical Society,
2009), ISBN 978-3-03719-066-1.
[91] B. Polster, A Geometrical Picture Book (Springer, New York, 1991).
[92] E. Cartan, Amer. J. Math. 18 (1986).
[93] M. Saniga, P. Levay, P. Pracna, and P. Vrana (2009), 0903.0715.
[94] J. C. Baez, Bull. Amer. Math. Soc. 39, 145 (2001), math/0105155.
[95] M. Cvetic and C. M. Hull, Nucl. Phys. B480, 296 (1996), hep-th/9606193.
[96] V. Balasubramanian, F. Larsen, and R. G. Leigh, Phys. Rev. D57, 3509 (1998), hep-th/9704143.
[97] M. Bertolini and M. Trigiante, Nucl. Phys. B582, 393 (2000), hep-th/0002191.
[98] L. Andrianopoli, R. D’Auria, S. Ferrara, P. Fre, and M. Trigiante, Nucl.Phys. B509, 463 (1998), 60 pages, 1 LaTeX file, 3 eps figures
included, hep-th/9707087.
[99] N. D. Mermin, Reviews of Modern Physics 65, 803 (1993).
[100] A. Peres, Journal of Physics A Mathematical General 24, L175 (1991).
[101] M. Saniga and P. Levay, EPL (Europhysics Letters) ´ 97, 50006 (2012), 1111.5923.
[102] P. Breitenlohner, D. Maison, and G. W. Gibbons, Commun. Math. Phys. 120, 295 (1988).
[103] D. Gaiotto, W. Li, and M. Padi, JHEP 0712, 093 (2007), 0710.1638.
[104] G. Bossard, Y. Michel, and B. Pioline, JHEP 01, 038 (2010), 0908.1742.
[105] E. Newman, L. Tamburino, and T. Unti, Journal of Mathematical Physics 4, 915 (1963).
[106] B. Craps, F. Roose, W. Troost, and A. V. Proeyen, Nuclear Physics B 503, 565 (1997), ISSN 0550-3213, URL http://www.
sciencedirect.com/science/article/pii/S0550321397004082.
[107] J. Ehlers, Zeitschrift fur Physik 143, 239 (1955).
[108] E. Bergshoeff, W. Chemissany, A. Ploegh, M. Trigiante, and T. Van Riet, Nucl. Phys. B812, 343 (2009), 0806.2310.
[109] G. Bossard, H. Nicolai, and K. Stelle, JHEP 0907, 003 (2009), 0902.4438.
[110] G. W. Gibbons, R. Kallosh, and B. Kol, Phys.Rev.Lett. 77, 4992 (1996), hep-th/9607108.
[111] L. Andrianopoli, R. D’Auria, and S. Ferrara, Int. J. Mod. Phys. A13, 431 (1998), hep-th/9612105.
[112] S. Ferrara, G. W. Gibbons, and R. Kallosh, Nucl. Phys. B500, 75 (1997), hep-th/9702103.
[113] G. W. Moore (1998), 107pp. harvmac b-mode, 4 figures: minor mistakes, typos corrected. references added:v3: typo fixed, reference
added Report-no: YCTP-P17-98, hep-th/9807087.
[114] S. Bellucci, A. Marrani, E. Orazi, and A. Shcherbakov, Phys. Lett. B655, 185 (2007), 0707.2730.
[115] E. G. Gimon, F. Larsen, and J. Simon, JHEP 01, 040 (2008), 0710.4967.
[116] G. Bossard and H. Nicolai, Gen. Rel. Grav. 42, 509 (2010), 0906.1987.
[117] G. Bossard and C. Ruef, Gen.Rel.Grav. 44, 21 (2012), 1106.5806.
[118] J. Sekiguchi, J. Math. Soc. Japan 39, 127 (1987), ISSN 0025-5645, URL http://dx.doi.org/10.2969/jmsj/03910127.
[119] D. H. Collingwood and W. M. McGovern, Nilpotent orbits in semisimple Lie algebras, Van Nostrand Reinhold mathematics series (CRC
Press, 1993), ISBN 0-5341-8834-6.
[120] F. Verstraete, J. Dehaene, B. De Moor, and H. Verschelde, Phys. Rev. A65, 052112 (2002), quant-ph/0109033.
[121] O. Chterental and D. Z. Djokovi ˇ c, in ´ Linear Algebra Research Advances, edited by G. D. Ling (Nova Science Publishers Inc, 2007),
chap. 4, pp. 133–167, quant-ph/0612184.
[122] W. Rubens, Ph.D. thesis, Imperial College, London (2011).
[123] L. Borsten and W. Rubens (2012), to appear.
[124] N. Wallach, in Representation Theory and Complex Analysis (Springer Berlin / Heidelberg, 2008), vol. 1931 of Lecture Notes in
Mathematics, pp. 345–376, URL http://dx.doi.org/10.1007/978-3-540-76892-0_6.
[125] L. Lamata, J. Leon, D. Salgado, and E. Solano, Phys. Rev. ´ A75, 022318 (2007), quant-ph/0610233.
[126] Y. Cao and A. M. Wang, Eur. Phys. J. D44, 159 (2007).
[127] D. Li, X. Li, H. Huang, and X. Li, Quant. Info. Comp. 9, 10, 0778 (2007), 0712.1876.
[128] S. J. Akhtarshenas and M. G. Ghahi (2010), 1003.2762.
[129] R. V. Buniy and T. W. Kephart (2010), 1012.2630.
65
[130] E. Briand, J.-G. Luque, and J.-Y. Thibon, J. Phys. A36, 9915 (2003), quant-ph/0304026.
[131] M. Gunaydin, A. Neitzke, B. Pioline, and A. Waldron, Phys. Rev. D73, 084019 (2006), hep-th/0512296.
[132] G. Bossard (2012), 89 pages, 1203.0530.
[133] Z. D. Djokovic, N. Lemire, and J. Sekiguchi, Tohoku. Math J. 53, 395 (2000).
[134] S. Bellucci, S. Ferrara, M. Gunaydin, and A. Marrani, Int. J. Mod. Phys. ¨ A21, 5043 (2006), hep-th/0606209.
[135] K. Goldstein and S. Katmadas, JHEP 0905, 058 (2009), 0812.4183.
[136] I. Bena, S. Giusto, C. Ruef, and N. P. Warner, JHEP 0911, 032 (2009), 0908.2121.
[137] I. Bena, G. Dall’Agata, S. Giusto, C. Ruef, and N. P. Warner, JHEP 0906, 015 (2009), 0902.4526.
[138] L. Borsten, M. Duff, S. Ferrara, A. Marrani, and W. Rubens, Phys.Rev. D (to appear) (2011), 1108.0424.
[139] L. Borsten, M. Duff, S. Ferrara, A. Marrani, and W. Rubens (2011), 1108.0908.
[140] A. Ceresole, G. Dall’Agata, S. Ferrara, and A. Yeranyan, Nucl. Phys. B832, 358 (2010), 0910.2697.
[141] S. Ferrara and J. M. Maldacena, Class. Quant. Grav. 15, 749 (1998), hep-th/9706097.
[142] B. L. Cerchiai, S. Ferrara, A. Marrani, and B. Zumino, Phys. Rev. D79, 125010 (2009), 0902.3973.
[143] F. Denef, JHEP 0008, 050 (2000), 40 pages, 13 figures, reference added, hep-th/0005049.
[144] B. Bates and F. Denef, JHEP 1111, 127 (2011), 13 pages, 1 figure Report-no: RUNHETC-2003-10, hep-th/0304094.
[145] S. Abramsky and L. Hardy, ArXiv e-prints (2012), 1203.1352.
[146] K. Saraikin and C. Vafa, Class.Quant.Grav. 25, 095007 (2008), hep-th/0703214.
[147] S. Nampuri, P. K. Tripathy, and S. P. Trivedi, JHEP 0708, 054 (2007), 0705.4554.
[148] S. Ferrara and A. Marrani, Phys. Lett. B652, 111 (2007), 0706.1667.
[149] R. Kallosh, N. Sivanandam, and M. Soroush, Phys.Rev. D74, 065008 (2006), hep-th/0606263.
[150] R.-G. Cai and D.-W. Pang, JHEP 0801, 046 (2008), 0712.0217.
[151] I. R. Klebanov and A. A. Tseytlin, Nucl. Phys. B475, 179 (1996), hep-th/9604166.
[152] M. J. Duff and J. Rahmfeld, Phys. Lett. B345, 441 (1995), hep-th/9406105.
[153] M. J. Duff and J. Rahmfeld, Nucl. Phys. B481, 332 (1996), hep-th/9605085.
[154] V. Balasubramanian, in Cargese 1997, Strings, branes and dualities (1997), pp. 399–410, published in the proceedings of NATO
Advanced Study Institute on Strings, Branes and Dualities, Cargese, France, 26 May - 14 Jun 1997, hep-th/9712215.
[155] R. Blumenhagen, B. Kors, D. Lust, and S. Stieberger, Phys.Rept. 445, 1 (2007), hep-th/0610327.
[156] K. Eckert, J. Schliemann, D. Bruß, and M. Lewenstein, Annals of Physics 299, 88 (2002), arXiv:quant-ph/0203060.
[157] G. Ghirardi and L. Marinatto, Phys. Rev. A 70, 012109 (2004), arXiv:quant-ph/0401065.
[158] K. Dasgupta, G. Rajesh, and S. Sethi, JHEP 9908, 023 (1999), hep-th/9908088.
[159] R. Kallosh, JHEP 0512, 022 (2005), hep-th/0510024.
[160] F. Denef and M. R. Douglas, JHEP 0503, 061 (2005), 28 pages, JHEP Latex format. v2: a correction further favoring high scale, v3:
minor clarifications, hep-th/0411183.
[161] F. Larsen and R. O’Connell, JHEP 0907, 049 (2009), 0905.2130.
[162] R. B. Brown, J. Reine Angew. Math. 236, 79 (1969).
[163] S. Ferrara and R. Kallosh (2011), 1110.4048.
[164] S. Ferrara and A. Marrani (2011), 1112.2664.
[165] L. Borsten (2010), ph.D. thesis, Imperial College.
[166] N. Linden and S. Popescu, Fortschr. Phys. 46, 567 (1998), quant-ph/9711016.
[167] A. Sudbery, J. Phys. A34, 643 (2001), quant-ph/0001116.
[168] J. Kempe, Phys. Rev. A60, 910 (1999), quant-ph/9902036.
[169] A. Miyake and M. Wadati, Quant. Info. Comp. 2 (Special), 540 (2002), quant-ph/0212146.
[170] D. M. Greenberger, M. Horne, and A. Zeilinger, Bell’s Theorem, Quantum Theory and Conceptions of the Universe (Kluwer Academic,
Dordrecht, 1989), ISBN 0-7923-0496-9.
[171] P. Gibbs (2001), math/0107203.
[172] K. V. Fernando (2006), oxford preprint.
[173] S. Lee, J. Joo, and J. Kim, Phys. Rev. A72, 024302 (2005), quant-ph/0502157.
[174] S. Lee, J. Joo, and J. Kim, Phys. Rev. A76, 012311 (2007), quant-ph/0702247.
[175] J. R. Faulkner, Trans. Amer. Math. Soc. 155 (1971) no. 2, 397–408.
[176] C. J. Ferrar, Trans. Amer. Math. Soc. 174 (1972) 313–331.
[177] L. Borsten, D. Dahanayake, M. Duff, S. Ferrara, A. Marrani, et al., Class.Quant.Grav. 27, 185003 (2010), 1002.4223.
[178] H. Carteret and A. Sudbery, J. Phys. A33, 4981 (2000), quant-ph/0001091.
[179] A. Miyake, Phys. Rev. A67, 012108 (2003), quant-ph/0206111.
[180] A. Acin, A. Andrianov, L. Costa, E. Jane, J. I. Latorre, and R. Tarrach, Phys. Rev. Lett. ´ 85, 1560 (2000), quant-ph/0003050.
[181] S. Bellucci, S. Ferrara, and A. Marrani (2007), contribution to the Proceedings of the XVII SIGRAV Conference, Turin, Italy, 4–7 Sep
2006, hep-th/0702019.
[182] P. Vrana and P. Levay, Journal of Physics A Mathematical General ´ 42, B5303 (2009), 0902.2269.
[183] Annals of Physics 299, 88 (2002), ISSN 0003-4916, URL http://www.sciencedirect.com/science/article/pii/
S0003491602962688.
[184] Y. S. Li, B. Zeng, X. S. Liu, and G. L. Long, Phys. Rev. A 64, 054302 (2001), URL http://link.aps.org/doi/10.1103/
PhysRevA.64.054302.
[185] R. Paskauskas and L. You, Phys. Rev. A ˇ 64, 042310 (2001), URL http://link.aps.org/doi/10.1103/PhysRevA.64.
042310.
[186] G. Ghirardi and L. Marinatto, Phys. Rev. A 70, 012109 (2004), URL http://link.aps.org/doi/10.1103/PhysRevA.70.
66
012109.
[187] J. Schliemann, J. I. Cirac, M. Kus, M. Lewenstein, and D. Loss, Phys. Rev. A ´ 64, 022303 (2001), URL http://link.aps.org/
doi/10.1103/PhysRevA.64.022303.
[188] J. Schliemann, D. Loss, and A. H. MacDonald, Phys. Rev. B 63, 085311 (2001), URL http://link.aps.org/doi/10.1103/
PhysRevB.63.085311.
[189] S.-S. Kim, J. L. Hornlund, J. Palmkvist, and A. Virmani, JHEP 08, 072 (2010), 1004.5242.
[190] M. Rios (2010), 1005.3514.
[191] The condition that a measure be monotonically decreasing on average under LOCC is actually a stronger condition.
[192] Conventionally, the Kostant-Sekiguchi theorem is formulated in terms of the maximal compact subgroup of G, SO(4) × SO(4) here,
but it also applies to the maximally split case H∗
R. The details are in the first appendix of [104]
[193] Indeed, failure would call into question the usefulness of the SLOCC entanglement classification.