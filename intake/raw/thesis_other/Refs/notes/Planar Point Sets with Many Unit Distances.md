Planar Point Sets with Many Unit Distances
OpenAI
Abstract
For a finite planar set P, let ν(P) be the number of unordered unit-distance pairs in P,
and let ν(n) be the maximum of ν(P) over all n-point planar sets. We prove that, for some
fixed δ > 0, one has ν(n) ≥ n
1+δ
for infinitely many n. This disproves the well-known unit
distance conjecture from [Erd46].
The construction passes through an infinite unramified tower of totally real number fields
with 3-power Galois groups of growing degree, in which a fixed set of rational primes splits completely. After adjoining i, these fields produce high-dimensional lattices with many elements
whose images under every complex embedding have absolute value 1. Golod–Shafarevich
theory ensures existence of an infinite such tower, even after a quotient step making the prescribed Frobenius classes trivial. A crucial property of the construction is that all resulting
discriminants and class numbers are at most exponential in the extension degree.
1 Main Result
For a finite set P ⊂ R
2
, let ν(P) = #{{x, y} ⊂ P : |x − y| = 1} and ν(n) = max|P|=n ν(P). The
planar unit-distance problem goes back to Erdős [Erd46], who conjectured that there should be
an absolute constant C such that, for all sufficiently large n,
ν(n) ≤ n
1+C/ log log n
. (1)
The same 1946 paper also introduced the distinct-distances problem, later resolved up to logarithmic factors by Guth–Katz [GK15]. An elementary upper bound is ν(n) = O(n
3/2
): the
Euclidean unit-distance graph is K2,3-free, since two unit circles meet in at most two points, and
the Kővári–Sós–Turán theorem applies [KST54]. The best known upper bound ν(n) = O(n
4/3
)
is due to Spencer–Szemerédi–Trotter [SST84]; Székely later gave a short crossing-number proof
of this incidence bound [Sze97].
It is useful to compare this with the same question for other norms on R
2
, a direction studied systematically by Brass [Bra96]. If the unit ball has a flat segment, one can arrange
quadratically many unit distances, so the interesting normed-plane analogues usually impose
strict convexity or genericity. Székely’s crossing-number argument extends to strictly convex
norms, again giving O(n
4/3
), and Valtr constructed a strictly convex norm for which this exponent is attained [Sze97, Val05]. Related work of Eisenbrand–Pach–Rothvoß–Sopher on convexly
independent subsets of Minkowski sums gave the corresponding O(m2/3n
2/3 + m + n) upper
bound, with later matching lower bounds by Bílka–Buchin–Fulek–Kiyomi–Okamoto–Tanigawa–
Tóth [EPRS08, BBF+10]; Brass–Moser–Pach give a broader survey [BMP05]. For Baire-generic
norms the behavior is now known much more sharply. Matoušek proved O(n log n log log n) for
1
most planar norms [Mat11]. For each fixed d ≥ 2, Alon–Bucić–Sauermann proved that a comeagre set of norms on R
d has at most d
2
n log2 n unit distances on every n-point set [ABS25]. A
matching lower bound (
d
2 − o(1))n log2 n was then shown by Greilhuber–Schildkraut–Tidor to
hold for all norms on R
d
[GST25]. These results provided evidence in favor of Erdős’s conjecture,
which was widely believed to be true prior to our work. However we disprove the unit distance
conjecture; our main theorem is as follows.
Theorem 1.1. There exists an absolute constant δ > 0 and infinitely many positive integers n
for which ν(n) ≥ n
1+δ
.
We note that a similar, stronger conjecture posed in [EF97] concerns point sets P ⊂ R
2
such that
every point x ∈ P has at least k equidistant neighbors in P, at a distance dx that may depend on
x. Theorem 1.1 also refutes the predicted bound k ≤ n
o(1): along our sequence the unit-distance
graph has average degree n
Ω(1), and a graph of average degree at least 2k contains a subgraph
of minimum degree at least k.
The construction can be viewed as a high-dimensional analogue of the arithmetic behind Erdős’s
classical square-grid lower bound. In the Gaussian integers Z[i], a product of many rational
primes q ≡ 1 (mod 4) has many representations of the form zz¯. Geometrically, these representations give many lattice vectors of the same length. Our construction replaces Q(i) by K = L(i),
where L is a totally real field whose degree tends to infinity. The nontrivial automorphism c of
K/L plays the role of complex conjugation: under every complex embedding of K, c becomes
ordinary complex conjugation.
The proof separates into an arithmetic part and a geometric part. The arithmetic part builds
fields L in which a fixed set of rational primes splits completely. These split primes give many
ideal factorizations in K = L(i); after a class-group pigeonhole, they produce many elements
u ∈ K× with u c(u) = 1. Under every complex embedding these elements have absolute value
1, so they become candidate unit translations. The class-group loss is harmless because the
fields have bounded root discriminant rd(F) = |DF |
1/[F:Q]
. Minkowski’s theorem then gives class
numbers at most exponential in the field degree.
The bounded root discriminants are obtained at the same time as the prescribed splitting. We
use an unramified pro-3 tower over a cyclic cubic field. Chebotarev supplies rational primes
whose Frobenius classes can be made trivial in every later layer. Shafarevich’s relation-rank
estimate and Golod–Shafarevich theory keep the resulting quotient tower infinite. This is the
Hajir–Maire class-field-tower method, in an unramified pro-3 setting; see Remark 3.1.
Section 2 proves the geometric criterion: given suitable number fields and split primes, it constructs the planar point sets by embedding norm-one elements into a high-dimensional Minkowski
lattice, cutting by a product of discs, and projecting to one complex coordinate. Section 3 then
constructs the required fields using the unramified pro-3 tower. Appendix A collects the numberfield conventions and citations used below.
Statement on AI Use
This problem was solved in a completely automated fashion. Our internal model was given an
AI-written statement of the problem, and its output was sent to an AI grading pipeline, which
indicated high confidence that the solution was correct. It was only after this point that in2
ternal human researchers and mathematicians began to examine the solution carefully. After
preliminary AI-assisted verification and rewriting, a draft was sent to external mathematicians,
including several number theory experts, who confirmed the proof’s correctness (and have already
simplified and strengthened the argument). The present manuscript is a human-edited exposition of the autonomously produced solution, with references, reorganized proofs, and additional
explanatory material added afterward.
The original AI-written prompt given to the internal model was:
Prompt.
Let P ⊂ R
2 be a finite set of distinct points. Define
ν(P) =





{p, q} ∈ 
P
2

: kp − qk2 = 1



and, for each integer n ≥ 1, ν(n) = maxP ⊂R
2
|P |=n
ν(P).
Resolve Erdős’s planar unit-distance problem completely: ν(n) ≤ n
1+O(1/ log log n) as n → ∞?
Equivalently, determine whether there exist absolute constants C > 0 and N ∈ N such that
ν(n) ≤ n
1+C/ log log n for every integer n ≥ N. Here log denotes the natural logarithm, and
N may be taken large enough that log log n > 0. The hidden constant in O(1/ log log n) is
absolute and independent of P and n.
A complete solution must prove exactly one of the following.
Affirmative resolution. Prove that there exist absolute constants C > 0 and N ∈ N such that
every set P ⊂ R
2 of n ≥ N distinct points satisfies ν(P) ≤ n
1+C/ log log n.
Negative resolution. Prove that no such constants exist. Equivalently, prove that for every
C > 0 and every N ∈ N, there are an integer n ≥ N and a set P ⊂ R
2 of n distinct points
such that ν(P) > n1+C/ log log n.
Pairs are unordered, the distance is the usual Euclidean distance in R
2
, and the asymptotic
assertion is for all sufficiently large integers n, not merely infinitely many n.
Partial progress does not count unless it implies one of the two resolutions above. In particular,
improved bounds such as O(n
4/3−ε
), better constants in the n
4/3 bound, finite verification,
special cases, structural reductions, or heuristic evidence are insufficient unless they prove
the full Erdős bound or disprove it.
We emphasize that the final paragraph of the prompt does not reflect the mathematical value
of partial progress. Certainly any bound O(n
4/3−ε
) would be a major advance over the estimate
from Spencer–Szemerédi–Trotter [SST84], which has stood since 1984 with only constant-factor
improvements [ÁP22].
Below we also reproduce verbatim the original solution output by the internal model, before any
automated grading or rewriting was performed.
Final Response from Internal Model.
I will use a standard form of the Golod-Shafarevich argument with prescribed splitting. I
write rd(L) = |DL|
1/[L:Q]
. For a finitely generated pro-p group G, let d(G) and r(G) denote
the minimal numbers of generators and relations and let Φ(G) be its Frattini subgroup. I
shall use the following two standard facts. First, if (g1, . . . , gk ∈ Φ(G)), then the quotient
of G by the closed normal subgroup generated by the gi has the same generator rank and
3
relation rank at most r(G) + k. Second, a finite pro-p group with d generators and r relations
satisfies r > d2/4. I use p = 3 in the tower construction (this avoids all dyadic infinite-prime
issues). Let ` be large. Choose distinct primes r1, . . . , r` ≡ 1 (mod 3) among the first such
primes, and let Li be the cyclic cubic subfield of Q(ζri
). Put D =
Q
i
ri and M = L1 · · ·L`.
Thus Gal(M/Q) ' (Z/3Z)
`
. If χi is a cubic character of conductor ri, let F be the cyclic
cubic subfield corresponding to the character χ1 · · · χ`. By the conductor-discriminant formula,
|DF | = D2
. Indeed the two non-trivial characters of F both have conductor D. Similarly,
every character of M is of the form Q
i χ
ai
i
, ai ∈ 0, 1, 2, and its conductor is the product of
those ri with ai 6= 0. Hence each ri occurs in 2 · 3
`−1 of the non-trivial characters, so
|DM| = D2·3
`−1
= |DF |
[M:F ]
.
Thus M/F is everywhere unramified. All these fields are totally real. Consequently, if G is
the Galois group of the maximal unramified pro-3 extension of F, then
d(G) ≥ ` − 1. (1)
(We have the elementary abelian unramified extension M/F.) Since F is a totally real cubic
field and does not contain ζ3, Shafarevich’s relation-rank estimate for the unramified pro-3
group gives
r(G) ≤ d(G) + C0 (2)
with an absolute constant C0 (any linear bound with an absolute constant would suffice here).
Also
log rd(F) = 2
3
log D = O(` log `). (3)
Let E/F be the finite elementary abelian extension corresponding to G/Φ(G). Put d = d(G)
and
t =

d
2
100
.
By Chebotarev, choose distinct rational primes q1, . . . , qt, avoiding 3D, which split completely
in the normal closure over Q of E(i). Then each qb ≡ 1 (mod 4), each qb splits completely in
F, and for every prime v of F above qb the Frobenius element in G lies in Φ(G). There are
3t such primes v. Quotient G by the closed normal subgroups generated by these Frobenius
elements. By the group-theoretic observation above, the quotient has generator rank d and
at most r(G) + 3t relations; for ` large, (2) gives r(G) + 3t < d2/4. Hence this quotient is
infinite. In it the decomposition groups at all primes above the qb’s are trivial (the extensions
are unramified), so the qb’s split completely. Taking a descending chain of open normal
subgroups gives an infinite tower
F = F0 ⊂ F1 ⊂ F2 ⊂ · · ·
of finite unramified extensions in which every qb splits completely. Since the extensions have
3-power Galois groups, all fields in the tower are totally real. Write fj = [Fj : Q]; then
fj → ∞ and rd(Fj ) = rd(F). Now set Kj = Fj (i), with complex conjugation c. The relative
discriminant of adjoining i divides (4), so
rd(Kj ) ≤ 2, rd(F) =: A`. (4)
We shall use the elementary bound: if [L : Q] = n and rd(L) ≤ A, then
h(L) ≤ C(A)
n
, log C(A) = O(log A + log log(3A)). (5)
Indeed, Minkowski gives an integral ideal of norm X ≤ (C
√
A)
n in every ideal class. The
number of ideals of norm m is at most the n-fold divisor function dn(m), and
X
m≤X
dn(m) ≤ C
nX(1 + log X)
n−1
/(n − 1)!,
4
which is exponential in n when log X = OA(n). From (4),(5) we get
h(Kj ) ≤ H
fj
`
, log H` = O(` log `). (6)
Let Q =
Qt
b=1 qb. For fixed j, each qb has fj degree-one primes in Fj , and each of these splits
in Kj into a conjugate pair Ps, cPs. Thus there are m = tfj such pairs. For  = (s) ∈ 0, 1
m
put
A =
Y
s=1
Ps
Y
s=0
cPs.
At least 2
m/h(Kj ) of these ideals lie in the same ideal class. Fix one element η in such a
fibre. For every  in the fibre choose α ∈ K∗
j with
(α) = AA
−1
η
,
and define
u = α/c(α).
For every complex embedding σ of Kj , σ(cα) = σ(α), hence |σ(u)| = 1. The finite valuations
of u are supported above Q and are in −2, 0, 2, so Q2u ∈ OKj . At the prime Ps the
valuation is 2(s − ηs), so the u’s are distinct. By (6), for ` large,
|Uj | ≥ 2
tfj
h(Kj )
≥ exp(γfj ), γ := tlog 2 − log H` > 0, (7)
where Uj denotes this set of elements. Embed Kj in Vj = C
fj by choosing one embedding
from each conjugate pair, and let Λj = Q−2OKj
in this Minkowski embedding. Then Uj ⊂ Λj ,
and every coordinate of every u ∈ Uj has modulus 1. Fix R > 1/2. Let W ⊂ Vj be the product
of the discs |z| ≤ R. Write b = πR2
, and let a = a(R) be the area of overlap of two radius-R
discs whose centres are distance 1; put ρR = a/b, so ρR → 1 as R → ∞. For a coset y + Λj ,
set Xy = (y+Λj )∩W, and let Dy be the number of directed pairs (x, x+u) with x, x+u ∈ Xy
and u ∈ Uj . Averaging over the torus Vj/Λj gives
E|Xy| =
b
fj
covol(Λj )
, EDy =
|Uj |a
fj
covol(Λj )
.
Hence some coset satisfies Dy ≥ |Uj |ρ
fj
R |Xy|. Choose R so large that log ρR > −γ/2. For this
coset, writing X = Xy, (7) yields
Dy ≥ e
γfj /2
|X|. (8)
Project X to the first complex coordinate. This projection is injective on a coset of Λj : if two
points have the same first coordinate, their difference is an element of Kj with one conjugate
equal to zero, hence is zero. Let Pj ⊂ C ' R
2
be the projected set and nj = |Pj | = |X|. Each
directed pair counted in (8) projects to a unit segment, since the first coordinate of u has
modulus 1. For fixed ordered endpoints the difference (hence u) is unique, so an unordered
segment is counted at most twice. Therefore
ν(Pj ) ≥
1
2
e
γfj /2
, nj . (9)
Finally, if 0 6= λ ∈ Λj , then β = Q2λ is a nonzero algebraic integer, and for the chosen
embeddings
Y
fj
r=1
|σr(λ)| = |NKj /Q(β)|
1/2Q
−2fj ≥ Q
−2fj
.
5
Thus some coordinate of λ has modulus at least Q−2
. A packing argument in the polydisc W
gives
nj ≤ (CRQ2
)
2fj = e
Bfj
(10)
with B independent of j. Also (8) and Dy ≤ n
2
j
imply nj ≥ e
γfj /2
, so nj → ∞. Combining
(9) and (10), and absorbing the factor 1/2 for large j, we obtain
ν(Pj ) ≥ n
1+δ
j
, δ =
γ
4B
> 0. (11)
Given arbitrary C0 > 0 and N, choose j so large that nj ≥ N and C0/ log log nj < δ. Then
ν(nj ) ≥ ν(Pj ) > n
1+C0/ log log nj
j
.
Thus no universal constants C, N can satisfy the proposed upper bound.
The remainder of the paper explains the above proof in more detail.
2 Planar Point Sets from Number Fields
Assuming the existence of the admissible fields defined below, we construct planar point sets
with many unit distances. Section 3 supplies the fields.
Definition 2.1. An admissible datum consists of:
• a totally real number field L of degree f = [L : Q];
• the CM field K = L(i), with nontrivial automorphism c over L (see Definition A.4);
• a positive integer t, the number of selected rational primes;
• distinct rational primes q1, . . . , qt
, each congruent to 1 (mod 4) and splitting completely in L
(see Definition A.2 for the definition of splitting).
Put Q =
Qt
b=1 qb. In the geometric part we also write D = Q2
for the corresponding fixed
denominator.
Each qb gives many conjugate prime-ideal pairs in K = L(i). Since qb splits completely in L,
it gives f prime ideals q of L, each with residue field OL/q =∼ Fqb
. Since qb ≡ 1 (mod 4), the
polynomial x
2 + 1 splits over this residue field, so each q splits in K. Hence the fixed rational
primes give m = tf conjugate pairs of prime ideals of K:
{Ps, cPs}, s = 1, . . . , m. (2)
Proposition 2.2. Let L, K, t, q1, . . . , qt
, Q be an admissible datum in the sense of Definition 2.1.
Suppose h(K) ≤ Hf
for some real H > 0. Then there is a set U ⊂ Q−2OK such that every
u ∈ U satisfies NK/L(u) = 1, where, for K = L(i), the relative norm is NK/L(u) = u c(u).
Every u ∈ U also satisfies |σ(u)| = 1 for every complex embedding σ : K ,→ C. Moreover,
|U| ≥ exp{(tlog 2 − log H)f}.
6
Proof. For each binary vector ε = (εs) ∈ {0, 1}
m, choose one prime from each conjugate pair in
(2) and set
Aε =
Y
εs=1
Ps
Y
εs=0
cPs.
These 2
m ideals need not be principal, but they occupy only h(K) ideal classes. Thus some
fiber of ε 7→ [Aε] ∈ Cl(K) has size at least 2
m/h(K). Fix one vector η in such a fiber; for
every ε in the same fiber, AεA
−1
η
is principal, so choose αε ∈ K× with (αε) = AεA
−1
η
, and set
uε = αε/c(αε). Then uεc(uε) = 1, so NK/L(uε) = 1. Since L is totally real, c becomes ordinary
complex conjugation under every complex embedding of K. Therefore
|σ(uε)| =





σ(αε)
σ(αε)





= 1. (3)
Let U be the set of all uε’s obtained from this fiber. The principal ideal of uε is
(uε) =
AεA
−1
η
c(AεA
−1
η )
.
Therefore, at the chosen primes,
vPs
(uε) = 2(εs − ηs), vcPs
(uε) = −2(εs − ηs). (4)
The displayed ideal identity and (4) show that all poles of uε have order at most 2 and lie above
the qb’s. Since QOK has valuation 1 at each such prime, Q2uε ∈ OK. So uε ∈ Q−2OK.
By (4), distinct ε’s give distinct valuation vectors, hence distinct elements uε. Therefore
|U| ≥ 2
tf
h(K)
≥ exp{(tlog 2 − log H)f}.
Set γ := tlog 2 − log H. The following result is the geometric part of the proof: a sequence of
admissible fields with the same split rational primes and γ > 0 already gives the desired planar
point sets.
Theorem 2.3. Suppose there is a sequence of admissible data (Lj , Kj = Lj (i), q1, . . . , qt), with
the same rational primes q1, . . . , qt, degrees fj = [Lj : Q] → ∞, and a constant H > 0, independent of j, such that h(Kj ) ≤ Hfj and γ := tlog 2 − log H > 0. Then there is a constant δ > 0
and infinitely many n such that ν(n) ≥ n
1+δ
.
For the proof of Theorem 2.3, fix one admissible datum in the sequence and suppress the index
j. Thus f = [L : Q], K = L(i), and the primes qb and their product Q are fixed. Proposition 2.2
gives |U| ≥ e
γf , where γ = tlog 2 − log H. Put D = Q2
, so that U ⊂ D−1OK. The next two
subsections construct the corresponding finite planar set.
2.1 Choosing a Window and Projecting
After an admissible datum is fixed, the set U supplied by Proposition 2.2 gives many norm-one
elements that will serve as translations in a Minkowski lattice. We choose a random translate of
this lattice, keep the points inside a product of discs, and count pairs whose difference lies in U.
7
For each real embedding of L, choose one extension σr : K ,→ C, r = 1, . . . , f, and use the
Minkowski map
Φ : K −→ V = C
f
, Φ(x) = (σ1(x), . . . , σf (x)).
We identify the fractional ideal D−1OK with the lattice Λ = Φ(D−1OK) ⊂ V , and also write U
for its image Φ(U) ⊂ Λ.
The boundedness condition below is an Archimedean one. For z = (z1, . . . , zf ) ∈ V , put kzk∞ =
max1≤r≤f |zr|, and let BR = {z ∈ V : kzk∞ ≤ R}. Thus BR is a product of f radius-R discs.
For a coset a + Λ, define Xa = (a + Λ) ∩ BR, Na = |Xa|, and
Ea = #{(x, x0
) ∈ X2
a
: x
0 − x ∈ U}.
Thus Na counts the bounded-norm lattice points in the lattice coset, while Ea counts the ordered
pairs among them whose difference is one of our norm-one translations.
Let b(R) = πR2 be the area of one radius-R disc, let a(R) be the overlap area of two radius-R
discs whose centers are distance 1 apart – the coordinatewise size of each translation in U by (3)
– and set ρR = a(R)/b(R). Then ρR → 1 as R → ∞.
Lemma 2.4. Choose R > 1/2 so large that log ρR > −γ/2. Then some nonempty coset a + Λ
satisfies Ea ≥ e
γf /2Na.
Proof. Averaging over a ∈ V /Λ with respect to Haar probability measure, the standard unfolding
identity gives
Ea[Na] = vol(BR)
covol(Λ) =
b(R)
f
covol(Λ).
For a fixed u ∈ U, the pairs with x
0 − x = u correspond to points in (a + Λ) ∩ BR ∩(BR − u). By
(3), every coordinate of this Minkowski-space translation has absolute value 1. Hence vol(BR ∩
(BR − u)) = a(R)
f
. Summing over u ∈ U and averaging over the torus gives
Ea[Ea] = |U|a(R)
f
covol(Λ) = |U|ρ
f
R Ea[Na].
If every nonempty coset had Ea < |U|ρ
f
RNa, then integrating over all cosets would contradict
the preceding identity; empty cosets contribute zero to both sides. Thus some nonempty coset
has Ea ≥ |U|ρ
f
RNa. Using |U| ≥ e
γf and the choice of R gives Ea ≥ e
γf /2Na.
Fix a coset supplied by Lemma 2.4, and write X = Xa and N = |X|. Any one of the chosen
complex coordinates may now be used to obtain a planar set. For concreteness, let π1 : V → C
be the first-coordinate projection, corresponding to the embedding σ1, and put P = π1(X) ⊂
C ' R
2
.
Lemma 2.5. The map π1 : X → C is injective. Moreover, ν(P) ≥
1
2
e
γf /2
|P|.
Proof. If x, x0 ∈ X and π1(x) = π1(x
0
), then x−x
0 = Φ(D−1β) for some β ∈ OK, with σ1(β) = 0.
Because σ1 is a field embedding, β = 0, so x = x
0
. Thus |P| = |X| = N.
Each ordered pair counted by Ea has the form (x, x + u), with u ∈ U, and it projects to an
ordered unit-distance pair because |π1(x + u) − π1(x)| = |π1(u)| = 1. Injectivity of π1 on X
8
shows that distinct ordered pairs in X2 give distinct ordered planar pairs. Since each unordered
unit segment has at most two orientations,
2ν(P) ≥ Ea ≥ e
γf /2
|P|.
2.2 The Size Bound
Lemma 2.5 gives many unit distances relative to the field degree. To turn this into a statement
about n = |P|, we need a uniform exponential upper bound for the number of points that can
fit in the finite window. This is a packing estimate in the Archimedean sup norm.
Lemma 2.6. Let n = |P|. Then n ≤ e
Bf
, where B = 2 log(4RD).
Proof. Since π1 is injective on X, it is enough to bound |X|. If x 6= x
0
in X, write x − x
0 =
Φ(D−1β), with β ∈ OK \ {0}. Then
Y
f
r=1
|σr(D
−1β)| = D
−f
| NK/Q(β)|
1/2 ≥ D−f
,
because the algebraic norm of a nonzero algebraic integer is a nonzero integer. Hence some
coordinate differs by at least D−1
, so X is D−1
-separated in the sup norm.
The open polydiscs of sup-norm radius D−1/2 centered at the points of X are pairwise disjoint
and all lie in BR+D−1/2
. Comparing volumes,
|X|

π(D
−1
/2)2
f ≤

π(R + D
−1
/2)2
f
.
Therefore
|P| = |X| ≤ (1 + 2RD)
2f ≤ (4RD)
2f = e
Bf
.
Proof of Theorem 2.3. For each j, Lemmas 2.4, 2.5, and 2.6 give a planar set Pj , with nj = |Pj |,
such that
ν(Pj ) ≥
1
2
nje
γfj/2
, nj ≤ e
Bfj
.
Also nj → ∞. Indeed, every ordered pair counted by Ea is determined by its two endpoints, so
Ea ≤ n
2
j
, while Lemma 2.4 gives Ea ≥ e
γfj/2nj . Thus nj ≥ e
γfj/2
.
From nj ≤ e
Bfj
, we obtain fj ≥ log nj/B. Hence
ν(Pj ) ≥
1
2
nje
γfj/2 ≥
1
2
n
1+γ/(2B)
j
.
Set δ = γ/(4B) > 0. Since nj → ∞, the factor 1/2 is absorbed for all sufficiently large j, and
ν(Pj ) ≥ n
1+δ
j
.
9
3 Producing the Fields
It remains to produce fields satisfying the hypotheses of Theorem 2.3. The construction starts
from a cyclic cubic field F, builds an infinite unramified pro-3 quotient tower over it, and uses
Chebotarev to choose fixed rational primes qb that split completely in every finite layer. Because
the tower is unramified, root discriminants stay bounded; after adjoining i, the class-number
estimate below gives the uniform exponential bound needed in the geometric criterion.
Remark 3.1. The class-field-theoretic construction is a specialization of the Hajir–Maire method
for building T-split S-ramified p-towers [HM01, Section 2]. In the present proof S is empty,
so the tower is unramified, and T is the set of primes of F above the selected rational primes
qb. The Frobenius-killing step below is the same tower-cutting mechanism developed further
by Hajir, Maire, and Ramakrishna [HMR21]: choose primes whose Frobenius classes lie in the
Frattini subgroup, impose those Frobenius elements as new relations, and retain enough Golod–
Shafarevich deficiency for the quotient tower to remain infinite.
3.1 Auxiliary Results for the Field Construction
We first state the number-theoretic results used directly in the construction. A rational prime
means a prime number in Z. A prime of a number field means a nonzero prime ideal in its ring
of integers, so one rational prime can have several primes of F above it. Appendix A records the
conventions and references behind these results.
The first proposition is the cyclotomic calculation that creates the base field. The conductor
language is recalled in Definition A.5. The general tool is the conductor–discriminant formula:
if a finite abelian field L/Q has character group X, then |DL| =
Q
ψ∈X f(ψ), where f(ψ) is the
conductor of the character ψ. The exact calculation is needed not only to bound a discriminant.
It lets us compare the discriminants of M and F; equality |DM| = |DF |
[M:F]
forces the relative
discriminant of M/F to be trivial, hence shows that M/F is unramified. This is what later gives
a large elementary abelian quotient of the unramified pro-3 Galois group.
Proposition 3.2. Let r1, . . . , r` be distinct rational primes congruent to 1 mod 3. For each i,
let Li be the cyclic cubic subfield of Q(ζri
), and put M = L1 · · ·L`
. Let χi be a cubic Dirichlet
character of conductor ri, and let F ⊂ M be the cyclic cubic field cut out by χ = χ1 · · · χ`
in the
sense of Definition A.5. Then the fields Li are totally real and linearly disjoint,
Gal(M/Q) =∼ (Z/3Z)
`
, Gal(M/F) =∼ (Z/3Z)
`−1
,
and, writing D =
Q
i
ri, |DF | = D2
. Moreover, M/F is everywhere unramified.
Proof. The standard cyclotomic facts are that Li
is totally real, has conductor ri
, and is ramified
only at ri
. Since the ramified rational primes are disjoint, the Li
’s are linearly disjoint, giving
the displayed Galois group for M/Q. The product character χ cuts out a cyclic cubic subfield
F ⊂ M, and the quotient Gal(M/F) has rank ` − 1.
Set D =
Q
i
ri
. The conductor–discriminant formula gives
|DF | = D2
, |DM| = D2·3
`−1
= |DF |
[M:F]
.
10
The tower discriminant formula for the relative discriminant (Definition A.6) says
|DM| = |DF |
[M:F] NF/Q(dM/F ).
The equality above therefore forces dM/F = OF , so there is no finite ramification in M/F. Both
fields are totally real, so there is no infinite ramification either. Hence M/F is everywhere
unramified. For background and references, see Proposition A.11, [Was97, Chapter 3, especially
Theorem 3.11], and [Neu99, Chapter VI].
The next proposition is the group-theoretic step that lets us impose splitting conditions without
destroying the tower. If G is a finitely generated pro-p group, its Frattini subgroup is Φ(G) =
T
M M, where M runs over maximal proper open subgroups of G; equivalently Φ(G) = Gp[G, G].
It consists of the “non-generators” of G: quotienting by elements in Φ(G) does not lower the
minimal number of generators, though it does add relations. Write d(G) for the minimal number
of topological generators, and r(G) for the minimal number of relations in a pro-p presentation.
Proposition 3.3. Let G be a finitely generated pro-p group. Then d(G) = dimFp G/Φ(G). If
g1, . . . , gk ∈ Φ(G) and N is their closed normal closure, then d(G/N) = d(G) and r(G/N) ≤
r(G) + k. For definitions and references, see Proposition A.8; in particular [RZ10, Section 2.8],
[Koc02, Theorem 4.10], [DdSMS99, Proposition 1.9(ii)].
We will apply the preceding proposition after choosing Frobenius elements that lie in Φ(G). The
next result is the relation-counting criterion that proves infinitude once the relation rank is small
compared with the generator rank.
Proposition 3.4 (Golod–Shafarevich inequality). If a finite nontrivial pro-p group has generator
rank d and relation rank r, then r > d2/4. Equivalently, a nontrivial finitely generated pro-p group
with r ≤ d
2/4 is infinite. See Proposition A.9, [GS64, GS65], and [Koc02, Chapter 11].
Proposition 3.5 (Shafarevich relation-rank estimate). Let F be a totally real cubic field, so
ζ3 ∈/ F, and let G = Gal(F
ur,3/F) be the Galois group of its maximal everywhere-unramified
pro-3 extension, in the sense of Definition A.3. Then r(G) ≤ d(G) +C0 for an absolute constant
C0. See Proposition A.10, [Sha63, Sha66], and [NSW08, Chapter X, Section 10].
We use Chebotarev to find rational primes that are already split at the finite level E(i). Complete
splitting in the normal closure of E(i) over Q simultaneously gives the three properties needed
below: the congruence qb ≡ 1 (mod 4), complete splitting in F, and trivial Frobenius in the
Frattini quotient G/Φ(G). The last property is what lets us kill the corresponding Frobenius
elements without decreasing the generator rank of the pro-3 tower.
Proposition 3.6 (Chebotarev density theorem). Let G = Gal(F
ur,3/F), and let E/F be the
finite extension corresponding to the Frattini quotient G/Φ(G). For any positive integer t, and
after excluding any prescribed finite set of rational primes, there exist distinct rational primes
q1, . . . , qt which split completely in the normal closure over Q of E(i). For each such prime
qb, qb ≡ 1 (mod 4) and qb splits completely in F, and every prime v | qb of F has Frobenius
class trivial in G/Φ(G). Hence a Frobenius representative at v lies in Φ(G). For references, see
Proposition A.12, [Neu99, Chapter VII, Section 13], and [Tsc26].
11
Proposition 3.7. There is an absolute constant Cclass > 0 such that every number field K
satisfies h(K) ≤ max{2,rd(K)}
Cclass[K:Q]
. The constant Cclass is absolute: it is independent
of the field K, its degree, and its signature. For fields with rd(K) ≥ 2, this is simply h(K) ≤
rd(K)
O([K:Q]) = |DK|
O(1). This is the class-number consequence of Minkowski’s ideal-class bound
used in Proposition A.13; see also [Neu99, Chapter I, Section 5] and [Lan94, Chapter V].
3.2 The Field Construction
We now assemble the results from Subsection 3.1. The parameter ` counts the auxiliary cyclic
cubic fields in the initial compositum. It will give t  `
2
split rational primes, while the constant
H`
in the class-number bound below has log H` = O(` log `).
Proposition 3.8. For all sufficiently large integers `, set t =

(` − 1)2/100
. Then one can find
a number field F, distinct rational primes q1, . . . , qt fixed independently of j, and fields Fj with
F0 = F, satisfying the following properties. Write fj = [Fj : Q] and Kj = Fj (i).
(P1) The base field F is totally real, cyclic cubic over Q, does not contain ζ3, and has controlled
root discriminant log rd(F) = O(` log `).
(P2) The fields form an infinite tower
F = F0 ⊂ F1 ⊂ F2 ⊂ · · ·
such that each Fj/F is finite Galois, everywhere unramified, and has 3-group Galois group.
Moreover fj → ∞.
(P3) Every Fj is totally real, and the root discriminant is constant: rd(Fj ) = rd(F).
(P4) Each qb, 1 ≤ b ≤ t, satisfies qb ≡ 1 (mod 4) and splits completely in every Fj .
(P5) There is a constant H`
, independent of j, such that
rd(Kj ) ≤ 2 rd(F), h(Kj ) ≤ H
fj
`
, log H` = O(` log `).
(P6) The contribution from the split primes dominates the class-number loss: tlog 2−log H` > 0.
Proof. We build the tower in four steps. We first construct F and a large elementary abelian
unramified 3-extension above it. We then impose the splitting conditions by passing to an infinite
quotient G of the maximal unramified pro-3 group. The finite layers of that quotient give the
fields Fj , and the last step checks the class-number and numerical bounds.
Step 1: construct F and the initial generator lower bound. Choose r1, . . . , r` to be the first `
rational primes with ri ≡ 1 (mod 3). Let Li be the cyclic cubic subfield of Q(ζri
), and put
M = L1 · · ·L`
. Let χi be a cubic Dirichlet character of conductor ri
. Let F be the cyclic cubic
field cut out by the character χ = χ1 · · · χ`
. The conductor language and the phrase “cut out”
are explained in Definition A.5; the cyclotomic calculation itself is Proposition 3.2. Applying
that proposition, F is a totally real cyclic cubic field, M/F is everywhere unramified, and
Gal(M/F) =∼ (Z/3Z)
`−1
.
12
Since F is totally real, it does not contain the non-real root of unity ζ3.
Because M/F is an everywhere-unramified 3-extension, the Galois group of the maximal
everywhere-unramified pro-3 extension, G = Gal(F
ur,3/F), has a quotient (Z/3Z)
`−1
, and so
d(G) ≥ ` − 1. (5)
This lower bound is what makes the later choice t = b(` − 1)2/100c compatible with the Golod–
Shafarevich relation count.
Writing D =
Q
i
ri
, Proposition 3.2 also gives |DF | = D2
. Since the ri are the first ` primes
congruent to 1 mod 3, the prime number theorem in arithmetic progressions [Dav00] gives
log rd(F) = 1
3
log |DF | =
2
3
X
i
log ri = O(` log `). (6)
This is the required root-discriminant bound for the base field. Together with the previous
paragraph, this proves property P1. The same bound will be used to prove property P5 after
the finite layers are constructed.
Step 2: construct an infinite quotient with trivial selected Frobenius classes. Shafarevich’s relationrank estimate (Proposition 3.5) gives
r(G) ≤ d(G) + C0 (7)
for an absolute constant C0, because F is totally real cubic and ζ3 ∈/ F.
Let E/F be the Frattini quotient extension corresponding to G/Φ(G), and put d = d(G) and
t =

(` − 1)2/100
. By Proposition 3.6, choose distinct rational primes q1, . . . , qt
, avoiding 3D,
with the stated splitting and Frattini-trivial Frobenius properties. We now pass to a quotient
in which the selected Frobenius elements are trivial, so that the selected primes split in all later
layers.
There are exactly
k = #{ v ⊂ OF : v | qb for some b } = 3t
such primes v of F, because each qb splits completely in the cubic field F. Choose one Frobenius
representative σv ∈ G for each of these primes, and let
N = hhσv : v | qb for some bii / G
be their closed normal closure. Set G = G/N. This adds at most k = 3t relations. Since these
representatives lie in Φ(G), the Frattini quotient identity from Proposition 3.3 gives d(G) = d,
while the relation count is bounded by
r(G) ≤ r(G) + k = r(G) + 3t ≤ d + C0 +
3d
2
100
.
For `, hence d, sufficiently large, the right side is < d2/4. By Golod-Shafarevich, again as stated
in Proposition 3.4, G is infinite. Thus G is infinite, and the selected Frobenius classes are trivial
in it. These two facts produce the infinite tower in property P2 and the complete splitting in
property P4.
13
Step 3: extract the tower and prove prescribed splitting. Choose a descending chain
G = H0 ⊃ H1 ⊃ H2 ⊃ · · ·
of open normal subgroups with indices tending to infinity, and let Fj be the corresponding fixed
fields. Then Fj/F is finite Galois, everywhere unramified, and has 3-group Galois group; since
the indices tend to infinity, fj → ∞. This proves property P2.
Since trivial Frobenius is equivalent to complete splitting (Definition A.7), the quotient makes
the selected Frobenius classes trivial, so each qb splits completely in every Fj : the Frobenius is
already trivial in G, hence also in each finite quotient corresponding to Fj/F. The congruence
qb ≡ 1 (mod 4) was built into the Chebotarev choice. This proves property P4.
The layers remain totally real: if a real place became complex in Fj/F, the decomposition
group at that infinite place would have order 2, impossible inside a 3-group. Finite unramified
extensions preserve root discriminant, so rd(Fj ) = rd(F). This proves property P3.
Step 4: prove the class-number and numerical bounds. Finally put Kj = Fj (i). The relative
discriminant dKj/Fj
divides 4OFj
, so
|DKj
| = |DFj
|
2 NFj/Q(dKj/Fj
) ≤ |DFj
|
2
4
fj
.
Taking 2fj -th roots, since [Kj : Q] = 2fj , gives rd(Kj ) ≤ 2 rd(F). Also, because qb ≡ 1 (mod 4)
and qb splits completely in Fj , each prime v | qb of Fj splits in Kj = Fj (i), as required for the
construction of Section 2. The class-number estimate in Proposition 3.7 therefore gives
h(Kj ) ≤ (2 rd(F))Cclass[Kj :Q] = H
fj
`
, H` = (2 rd(F))2Cclass
.
Thus log H` = O(log rd(F)) = O(` log `). This proves property P5.
Finally, the explicit choice of t gives
t =
$
(` − 1)2
100 %
≥
(` − 1)2
200
for all sufficiently large `. Combining this quadratic lower bound for t with log H` = O(` log `)
gives tlog 2 − log H` > 0 for all sufficiently large `, which proves property P6.
Proof of Theorem 1.1. Choose ` large enough that Proposition 3.8 applies and γ := tlog 2 −
log H` > 0. Then the fields Lj = Fj and fixed rational primes qb satisfy the hypotheses of
Theorem 2.3. Hence there is δ > 0 and a sequence of planar sets Pj , nj = |Pj | → ∞, with
ν(Pj ) ≥ n
1+δ
j
for all sufficiently large j. Since ν(nj ) is the maximum over all nj -point planar
sets, ν(nj ) ≥ ν(Pj ) ≥ n
1+δ
j
. The integers nj tend to infinity, so this gives infinitely many n.
Remark 3.9. The constants are fixed before the tower level j varies. First choose ` large enough
that the estimates above give γ = tlog 2 − log H` > 0. Chebotarev then gives fixed rational
primes q1, . . . , qt
, and hence the fixed product Q =
Q
b
qb. After R is chosen in the averaging
argument, these choices determine the fixed constants D = Q2 and B = 2 log(4RD). Finally set
δ = γ/(4B) > 0. This δ is fixed throughout the infinite tower. Since the degrees [Fj : Q] tend to
infinity, the point-set sizes nj produced by Theorem 2.3 also tend to infinity.
14
A Background Facts and Citations
This appendix records conventions and references used above. The main theorems are stated in
Section 3.1; the entries below supply the surrounding standard language and sources.
Field and Ramification Conventions
Definition A.1 (Basic field conventions). A number field is a finite extension of Q. A rational
prime is a prime number q ∈ Z, while a finite prime of a number field L is a nonzero prime ideal
p ⊂ OL. A field L is totally real if every embedding L ,→ C has image in R. See, for example,
[Neu99, Chapter I, Sections 1–5].
Definition A.2 (Splitting, ramification, and unramified extensions). Let M/F be a finite extension and let p be a finite prime of F. In the factorization
pOM =
Y
P|p
Pe(P/p)
,
the exponent e(P/p) is the ramification index. The prime p is unramified if all these indices
are 1, and it splits completely if there are [M : F] primes above it, all unramified and with
residue degree 1. For a rational prime q, complete splitting in L means qOL = p1 · · · p[L:Q] and
OL/pi =∼ Fq.
Infinite ramification concerns Archimedean places: a real place ramifies if it becomes complex.
Thus a totally real extension of a totally real field has no infinite ramification. “Everywhere
unramified” means unramified at all finite and infinite places.
Definition A.3 (Maximal unramified pro-p extension). For a number field F, F
ur,p denotes
the compositum of all finite everywhere-unramified Galois extensions of F whose Galois groups
are finite p-groups. Its Galois group Gal(F
ur,p/F) is a pro-p group, and its finite quotients
correspond to finite everywhere-unramified Galois p-group extensions of F.
Definition A.4 (CM fields). A CM field is a totally imaginary quadratic extension K/K+ of a
totally real field. The nontrivial automorphism of K/K+ is denoted c. In this paper K = L(i)
with L totally real, and for every complex embedding σ : K ,→ C, σ(c(α)) = σ(α). Consequently,
elements u with u c(u) = 1 have |σ(u)| = 1 in every complex embedding.
Definition A.5 (Conductors and fields cut out by characters). For a finite abelian extension
L/Q, the Kronecker–Weber theorem embeds L in a cyclotomic field Q(ζm). The field conductor
is the least such m. A Dirichlet character χ has conductor f(χ), the least modulus of a primitive
Dirichlet character inducing χ.
Choose a common modulus m for a finite subgroup X of Dirichlet characters, for instance a
common multiple of their conductors. Via Gal(Q(ζm)/Q) =∼ (Z/mZ)
×, the group X determines
the fixed field of the common kernel T
χ∈X ker χ. If X = hχi, we say that this field is cut out by
χ. Thus an order-3 character cuts out a cyclic cubic field.
Definition A.6 (Discriminants). The absolute discriminant of L is denoted DL. For an extension
M/F, the relative discriminant dM/F is an ideal of OF , and the tower formula is
|DM| = |DF |
[M:F] NF/Q(dM/F ).
15
Thus dM/F = OF is equivalent to no finite ramification in M/F. The root discriminant is
rd(L) = |DL|
1/[L:Q]
. Finite unramified extensions preserve root discriminant.
Definition A.7 (Frobenius elements). Let N/K be a finite Galois extension and let p be a finite
prime of K unramified in N. For a prime P | p of N, the Frobenius element FrobP/p ∈ Gal(N/K)
acts on the residue field by x 7→ x
|OK/p|
. In a nonabelian extension only its conjugacy class is
independent of P. The prime p splits completely in N exactly when this Frobenius class is the
identity. See [Neu99, Chapter VII, Section 13].
Group-Theoretic and Class-Field References
Proposition A.8. For a finitely generated pro-p group G, the Frattini subgroup satisfies Φ(G) =
T
M M = Gp[G, G], where M runs over maximal proper open subgroups. Burnside’s basis theorem gives d(G) = dimFp G/Φ(G). If g1, . . . , gk ∈ Φ(G) and N is their closed normal closure, then
d(G/N) = d(G) and r(G/N) ≤ r(G) + k. See [RZ10, Section 2.8], [Koc02, Theorem 4.10], and
[DdSMS99, Proposition 1.9(ii)].
Proposition A.9 (Golod–Shafarevich inequality). If a finite nontrivial pro-p group has generator
rank d and relation rank r, then r > d2/4. Equivalently, a nontrivial finitely generated pro-p
group with r ≤ d
2/4 is infinite. See [GS64, GS65] and [Koc02, Chapter 11].
Proposition A.10 (Shafarevich relation-rank estimate). Shafarevich’s estimate bounds the relation rank of Galois groups of maximal pro-p extensions with prescribed ramification. In the only
form used here, if F is totally real cubic, ζ3 ∈/ F, and G = Gal(F
ur,3/F), then r(G) ≤ d(G) + C0
for an absolute constant C0. See [Sha63, Sha66] and [NSW08, Chapter X, Section 10].
Proposition A.11. If r is a rational prime with r ≡ 1 (mod 3), the unique cyclic cubic subfield
of Q(ζr) is totally real, has conductor r, and is ramified only at r. For a finite abelian extension
L/Q with character group X, the conductor–discriminant formula is |DL| =
Q
χ∈X f(χ). For
characters with pairwise coprime conductors, f(χ1 · · · χm) = Q
i
f(χi), ignoring conductor-1 trivial factors. These are standard facts from cyclotomic class field theory; see [Was97, Chapter 3,
especially Theorem 3.11] and [Neu99, Chapter VI].
Proposition A.12 (Chebotarev density theorem). Chebotarev’s density theorem implies that,
after excluding finitely many bad primes, infinitely many rational primes split completely in any
prescribed finite Galois extension of Q. Applied to the normal closure over Q of E(i), where
E/F is the Frattini quotient extension corresponding to G/Φ(G), it gives the primes used in
Proposition 3.6. See [Neu99, Chapter VII, Section 13] and [Tsc26].
Proposition A.13. Minkowski’s ideal-class bound, combined with the elementary divisorfunction bound for the number of ideals of a given norm, gives h(K) ≤ max{2,rd(K)}
O([K:Q])
,
with an absolute implicit constant. Equivalently, when rd(K) ≥ 2, h(K) ≤ |DK|
O(1). See
[Neu99, Chapter I, Section 5] and [Lan94, Chapter V].
References
[ABS25] Noga Alon, Matija Bucić, and Lisa Sauermann. Unit and distinct distances in typical norms.
Geometric and Functional Analysis, 35:1–42, 2025.
16
[ÁP22] Péter Ágoston and Dömötör Pálvölgyi. An improved constant factor for the unit distance
problem. Studia Scientiarum Mathematicarum Hungarica, 2022.
[BBF+10] Ondřej Bílka, Kevin Buchin, Radoslav Fulek, Masashi Kiyomi, Yoshio Okamoto, Shin-ichi
Tanigawa, and Csaba D. Tóth. A tight lower bound for convexly independent subsets of the
Minkowski sums of planar point sets. Electronic Journal of Combinatorics, 17(1):Note 35,
2010.
[BMP05] Peter Brass, William O. J. Moser, and János Pach. Research Problems in Discrete Geometry.
Springer, New York, 2005.
[Bra96] Peter Brass. Erdős distance problems in normed spaces. Computational Geometry, 6(4):195–
214, 1996.
[Dav00] Harold Davenport. Multiplicative Number Theory, volume 74 of Graduate Texts in Mathematics.
Springer, New York, third edition, 2000. Revised by Hugh L. Montgomery.
[DdSMS99] John D. Dixon, Marcus P. F. du Sautoy, Avinoam Mann, and Dan Segal. Analytic Pro-p
Groups, volume 61 of Cambridge Studies in Advanced Mathematics. Cambridge University
Press, Cambridge, second edition, 1999.
[EF97] Paul Erdős and Peter C. Fishburn. Minimum planar sets with maximum equidistance counts.
Computational Geometry, 7(4):207–218, 1997.
[EPRS08] Friedrich Eisenbrand, János Pach, Thomas Rothvoß, and Nir B. Sopher. Convexly independent subsets of the Minkowski sum of planar point sets. Electronic Journal of Combinatorics,
15(1):Note 8, 2008.
[Erd46] Paul Erdős. On sets of distances of n points. American Mathematical Monthly, 53(5):248–250,
1946.
[GK15] Larry Guth and Nets Hawk Katz. On the Erdős distinct distances problem in the plane. Annals
of Mathematics, 181(1):155–190, 2015.
[GS64] E. S. Golod and I. R. Shafarevich. On the class field tower. Izv. Akad. Nauk SSSR Ser. Mat.,
28(2):261–272, 1964. English translation: Amer. Math. Soc. Transl. (2) 48 (1965), 91–102.
[GS65] E. S. Golod and I. R. Shafarevich. On class field towers. In Fourteen Papers on Logic, Algebra,
Complex Variables and Topology, volume 48 of American Mathematical Society Translations,
Series 2, pages 91–102. American Mathematical Society, Providence, RI, 1965. English translation of the 1964 Russian paper.
[GST25] Josef Greilhuber, Carl Schildkraut, and Jonathan Tidor. More unit distances in arbitrary
norms. Bulletin of the London Mathematical Society, 57(9):2885–2901, 2025.
[HM01] Farshid Hajir and Christian Maire. Asymptotically good towers of global fields. In Carles
Casacuberta, Rosa Maria Miró-Roig, Joan Verdera, and Sebastià Xambó-Descamps, editors,
European Congress of Mathematics, Vol. II (Barcelona, 2000), volume 202 of Progress in Mathematics, pages 207–218. Birkhäuser, Basel, 2001.
[HMR21] Farshid Hajir, Christian Maire, and Ravi Ramakrishna. Cutting towers of number fields. Annales Mathématiques du Québec, 45(2):321–345, 2021.
[Koc02] Helmut Koch. Galois Theory of p-Extensions. Springer Monographs in Mathematics. Springer,
Berlin, Heidelberg, 2002.
[KST54] Tamás Kővári, Vera T. Sós, and Pál Turán. On a problem of K. Zarankiewicz. Colloquium
Mathematicum, 3:50–57, 1954.
[Lan94] Serge Lang. Algebraic Number Theory, volume 110 of Graduate Texts in Mathematics. Springer,
New York, second edition, 1994.
17
[Mat11] Jiří Matoušek. The number of unit distances is almost linear for most norms. Advances in
Mathematics, 226(3):2618–2628, 2011.
[Neu99] Jürgen Neukirch. Algebraic Number Theory, volume 322 of Grundlehren der mathematischen
Wissenschaften. Springer, Berlin, Heidelberg, 1999. Translated from the German by Norbert
Schappacher; with a foreword by G. Harder.
[NSW08] Jürgen Neukirch, Alexander Schmidt, and Kay Wingberg. Cohomology of Number Fields,
volume 323 of Grundlehren der mathematischen Wissenschaften. Springer, Berlin, Heidelberg,
second edition, 2008.
[RZ10] Luis Ribes and Pavel Zalesskii. Profinite Groups, volume 40 of Ergebnisse der Mathematik und
ihrer Grenzgebiete. 3. Folge. Springer, Berlin, Heidelberg, second edition, 2010.
[Sha63] Igor R. Shafarevich. Extensions à points de ramification donnés (en russe). Publications
Mathématiques de l’IHÉS, 18:71–92, 1963.
[Sha66] Igor R. Shafarevich. Extensions with given points of ramification. American Mathematical
Society Translations, Series 2, 59:128–149, 1966. English translation by J. W. S. Cassels; title
also cited as “Extensions with prescribed ramification points”.
[SST84] Joel H. Spencer, Endre Szemerédi, and William T. Trotter. Unit distances in the Euclidean
plane. In Béla Bollobás, editor, Graph Theory and Combinatorics, pages 293–303. Academic
Press, London, 1984. Proceedings of the Cambridge Conference, 1983.
[Sze97] László A. Székely. Crossing numbers and hard Erdős problems in discrete geometry. Combinatorics, Probability and Computing, 6(3):353–358, 1997.
[Tsc26] N. Tschebotareff. Die Bestimmung der Dichtigkeit einer Menge von Primzahlen, welche zu
einer gegebenen Substitutionsklasse gehören. Mathematische Annalen, 95(1):191–228, 1926.
[Val05] Pavel Valtr. Strictly convex norms allowing many unit distances and related touching questions.
Manuscript, 2005.
[Was97] Lawrence C. Washington. Introduction to Cyclotomic Fields, volume 83 of Graduate Texts in
Mathematics. Springer, New York, second edition, 1997.
18