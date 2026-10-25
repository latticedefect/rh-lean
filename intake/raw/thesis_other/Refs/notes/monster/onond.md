Max-Planck-Institut für Mathematik
Bonn
O’Nan moonshine and arithmetic
by
John F. R. Duncan
Michael H. Mertens
Ken Ono
Max-Planck-Institut für Mathematik
Preprint Series 2017 (12)
O’Nan moonshine and arithmetic
John F. R. Duncan
Michael H. Mertens
Ken Ono
Max-Planck-Institut für Mathematik
Vivatsgasse 7
53111 Bonn
Germany
Department of Mathematics and
Computer Science
Emory University
400 Dowman Drive
Atlanta, GA 30322
USA
MPIM 17-12
O’NAN MOONSHINE AND ARITHMETIC
JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
Abstract. We prove the existence of a graded infinite-dimensional module for the sporadic
simple group of O’Nan, for which the McKay–Thompson series are weight 3/2 mock modular
forms. These series are linear combinations of generating functions for traces of singular
moduli, class numbers, and central critical values of quadratic twists of weight 2 modular
L-functions. As a consequence, for primes p dividing the order of the O’Nan group we obtain
congruences between O’Nan group character values and class numbers, p-parts of Selmer
groups, and Tate–Shafarevich groups of certain elliptic curves. This work represents the first
example of moonshine involving arithmetic invariants of this type, and provides evidence
supporting the view that moonshine is a phenomenon in which infinite-dimensional graded
modules organize the arithmetic of products of Jacobians of modular curves.
1. Introduction and Statement of Results
The sporadic simple groups are the twenty-six exceptions to the classification [1] of finite
simple groups: those examples that aren’t included in any of the natural families. So by
definition they are unnatural. Do they appear in nature?
At least for the monster, being the largest of the sporadics, the answer appears to be
positive. By the last decade of the last century, Ogg’s observation [59] on primes dividing
the order of the monster, McKay’s famous formula
196884 = 1 + 196883,
and the much broader family of coincidences observed by Thompson [71, 72] and Conway–
Norton [24], were proven by Borcherds [6] to reflect the existence of a certain distinguished
algebraic structure. This moonshine module, constructed by Frenkel–Lepowsky–Meurman
[36, 37, 38], admits the monster as its full symmetry group, and has modular functions for
traces. It is a cornerstone of monstrous moonshine, and indicates a pathway by which ideas
from theoretical physics, and string theory in particular, may ultimately reveal a natural
origin for the monster group and its curious connection to modularity.
In addition to the monster itself, nineteen of the sporadic simple groups appear as quotients
of subgroups of the monster. As such, we may expect that monstrous moonshine extends to
them in some form. This is consequent upon the generalized moonshine conjecture, which
was formulated by Norton [58] following preliminary observations of Conway–Norton [24]
and Queen [62], and has been recently proven in powerful work by Carnahan [17].
The theory of moonshine has deepened in this century. In 2010, Eguchi–Ooguri–Tachikawa
[34] sparked a resurgence in the field with their observation that the elliptic genus of a
K3 surface—a trace function arising from a non-linear sigma model with K3 target—is,
2010 Mathematics Subject Classification. 11F22, 11F37.
1
2 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
essentially, the product of an indefinite theta function and a q-series whose coefficients are
dimensions of modules for Mathieu’s largest sporadic group, M24. In fact, this q-series is a
mock modular form which, together with most of Ramanujan’s mock theta functions, belongs
to a family of distinguished examples [20] arising from a family of finite groups. This is umbral
moonshine [21, 22, 23], and the existence of corresponding umbral moonshine modules has
been verified by Gannon [40] in the case of M24, and in general by Griffin and two of the
authors of this work [32]. We refer the reader to [38, 39] for fuller discussions of monstrous
moonshine, and to [33] for an updated account that includes umbral developments.
Very recently, yet another form of moonshine has appeared in work of Harvey–Rayhaun
[48] which manifests a kind of half-integral weight enrichment of generalized moonshine for
Thompson’s sporadic group. The existence of a corresponding module has been confirmed
by Griffin and one of the authors [44].
All the umbral groups are involved in the monster in some way, so we are left to wonder
if there are natural explanations for the remaining six pariah sporadic groups: the Janko
groups J1, J3, and J4, the Lyons group Ly, the Rudvalis group Ru, and the O’Nan group
O’N. Can moonshine shed light on these groups too?
Rudvalis group analogues of the moonshine module were constructed in [29, 30], but the
physical significance of these structures is yet to be illuminated. In this work we present
a new form of moonshine which reveals a role for the O’Nan group in arithmetic: as an
organizing object for congruences between class numbers, p-parts of Selmer groups and
Tate–Shafarevich groups of elliptic curves. This is the first occurrence of moonshine of this
type. Since J1 is a subgroup of O’N, it shows that at least two pariah groups play an active
part in some of the deepest open questions in arithmetic.
1.1. Moonshine and Divisors. Before describing our results in more detail we offer a more
conceptual perspective on moonshine. Suppose that G is a finite group. Loosely speaking,
moonshine is a phenomenon which associates an infinite-dimensional graded G-module, say
V
G, to a collection of modular forms, one for each conjugacy class. For monstrous, umbral,
and Thompson moonshine we have
V
G =
M
m
V
G
m
moonshine
−−−−−−−−−−−→ (f[g]) ∈



L
[g]∈Conj(G)
M!
0
(Γ[g]) monstrous
L
[g]∈Conj(G)
H1
2
(Γ[g]) umbral, Thompson.
The defining feature of the f[g]
is that their mth coefficients equal the graded traces tr(g|V
G
m ).
In monstrous moonshine, the f[g] are Hauptmoduln for genus 0 groups Γ[g] (essentially
level o(g) congruence subgroups). At the cusp ∞, they have Fourier expansion
f[g] = q
−1 + O(q)
(note q := e
2πiτ throughout), and are holomorphic at other cusps. In particular, this means
that div(f[g]) = cz − ∞ for some z ∈ X(Γ[g]). In contrast, the f[g]
in umbral and Thompson
moonshine are not functions on modular curves, so it does not generally make sense to
consider their divisors. Instead, they are weight 1/2 harmonic Maass forms (with multiplier)
for Γ[g]
, which means that the McKay–Thompson series are generally mock modular forms,
O’NAN MOONSHINE AND ARITHMETIC 3
the holomorphic parts of the f[g]
. Although they are not functions on these modular curves,
it turns out that they actually encode even more information about divisors on X(Γ[g]). For
each discriminant D, there is a map ΨD for which
V
G =
M
m
V
G
m
moonshine
−−−−−−−−−−−→ (f[g])
ΨD
−−−−−→ (ΨD(f[g])) ∈
M
[g]∈Conj(G)
K(Γ[g]),
where K(Γ[g]) is the field of modular functions for Γ[g]
. The ΨD(f[g]) are generalized Borcherds
products as defined by Bruinier and one of the authors [16]. They are meromorphic modular
functions with a discriminant D Heegner divisor, and their fields of definition are dictated
by the Fourier coefficients of the f[g]
.
As the preceding discussion illustrates, monstrous, umbral, and Thompson moonshine are
(surprising) phenomena in which a single infinite-dimensional graded G-module organizes
information about divisors on products of modular curves that are in one-to-one correspondence with the conjugacy classes of G. Moreover, the levels of these modular curves are
(essentially) the orders of elements in these classes. In the case of monstrous moonshine, the
divisors are simple: they are of the form cz − ∞. In umbral and Thompson moonshine, we
obtain Heegner divisors on X(Γ[g]).
The appearance of Heegner divisors recalls the seminal work of Zagier [79] on traces of
singular moduli on X0(1). Loosely speaking, Zagier proved that the generating function for
such traces in D-aspect can be weight 3/2 weakly holomorphic modular forms. One of his
motivations was to offer a classical perspective on special cases of Borcherds’ work [7] on
infinite product expansions of modular forms with Heegner divisor.
Although Zagier’s paper has inspired too many papers to mention, we highlight an important note by Gross [45]. Gross observed that these types of theorems could be recast in
terms of generalized Jacobians with cuspidal moduli. In particular, the generalized Jacobian
of X0(1) with respect to the cuspidal divisor 2(∞) is isomorphic to the additive group, and
so the sum of the conjugates of Heegner points in the generalized Jacobian is equal to the
trace of their modular invariants.
Here we adopt this perspective. We view traces of singular moduli as functionals on
Heegner divisors, and we use the fact that their generating functions when summed over
these divisors are weight 3/2 weakly holomorphic modular forms. This phenomenon is an
extension of the celebrated theorem of Gross–Kohnen–Zagier [46] which asserts that the
generating function for Heegner divisors on X0(N) are weight 3/2 cusp forms with values
in the Jacobian of X0(N). This earlier theorem can be thought of as a result on central
critical values of quadratic twists of weight 2 modular L-functions. Recently, Bruinier–Li
[15] have developed Gross’ note, and obtained a general framework in which weight 3/2 mock
modular forms and modular forms naturally arise as generating functions of trace functionals
of Heegner divisors.
1.2. Main Results. In view of these developments, it is natural to seek weight 3/2 moonshine. One can loosely think of this as the moonshine obtained by summing weight 1/2
moonshine in D-aspect (e.g. umbral and Thompson moonshine), where the resulting McKay–
Thompson series are generating functions for the arithmetic of these Heegner divisors.
4 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
Namely, we seek moonshine of the form
V
G =
M
m
V
G
m
moonshine
−−−−−−−−−−−→ (f[g]) ∈
M
[g]∈Conj(G)
H3
2
(Γ[g]) ⊗ Jac(X(Γ[g])),
where Jac(X(Γ[g]) denotes a suitable generalized Jacobian of X(Γ[g]). In such moonshine, the
f[g] will be generating functions for suitable functionals over Heegner divisors. They will be
sums of generating functions for traces of singular moduli, class numbers, and square-roots
of central L-values of quadratic twists of weight 2 modular forms.
Here we establish the first example of moonshine of this type, and it is pleasing that pariah
sporadic groups appear. We prove moonshine for the O’Nan group O’N, a group discovered
in 1976 as part of the flurry of activity related to the classification of finite simple groups
[60] and shown not to be involved in the monster by Griess [43, Lemma 14.5]. It has order
#O’N = 29
· 3
4
· 5 · 7
3
· 11 · 19 · 31, and it has 30 conjugacy classes. It contains the first Janko
group J1, also not involved in the monster [75], as a subgroup.
Theorem 1.1. There is an infinite-dimensional (virtual) graded O’N-module
W := M
0<m≡0,3 (mod 4)
Wm
and weight 3/2 mock modular forms {F1A, F2A, . . . , F31A, F31B}, one for each conjugacy class,
with the property that
F[g] = −q
4 + 2 + X
0<m≡0,3 (mod 4)
tr(g|Wm)q
m.
Moreover, each F[g]
is on the group Γ0(4·o(g)) and satisfies the Kohnen plus space condition.
The mock modular forms F[g] will be precisely characterized in Section 3. They will turn
out to be sums of generating functions of traces of singular moduli for Hauptmoduln (cf.
Section 5), class numbers, and square-roots of central critical L-values of quadratic twists
of weight 2 modular forms (cf. Section 4.2.2). The Hauptmoduln which arise have levels
which are in one-to-one correspondence with the orders of elements in O’N. Namely, the
Hauptmoduln which arise are for the genus 0 modular curves
(1.1) {X0(N) : N = 1, . . . , 8, 10, 12, 16} ∪ {X
+
0
(N) : N = 11, 14, 15, 19, 20, 28, 31},
where X
+
0
(N) is the usual modular curve corresponding to the extension of Γ0(N) by the
level N Atkin–Lehner involutions.
Remark. We note that W is a virtual module, which means that the multiplicities of irreducible representations of O’N in Wm can be negative integers. However, the proof of
Theorem 1.1 will show that all such multiplicities are positive for m /∈ {7, 8, 12}
Remark. Using the description of the dimensions of the graded components Wm in terms of
traces of singular moduli (cf. Appendix D), we find that
dim W163 =
1
2
(α
2 + α − 393768),
O’NAN MOONSHINE AND ARITHMETIC 5
where
α =
l
e
π
√
163m
= d262537412640768743.999999999999250072...e
denotes the Ramanujan constant.
Remark. We have F1A = −q
−4 + 2 + 26752q
3 + 143376q
4 + O(q
7
). If we set F
(j)
1A
(τ ) :=
P
m=j mod 2
(dim Wm)q
m and ϑ
(j)
(τ ) := P
n=j mod 2
q
n
2
then F
(0)
1A ϑ
(0)+F
(1)
1A ϑ
(1) is the derivative
of the J-function, up to a scalar factor and a rescaling of τ . This leads to the identity
196884 = 5 · 1 + 2 · 26752 + 58311 + 85064,
where the summands on the right are dimensions of irreducible representations of O’N.
Armed with Theorem 1.1 and the explicit identities expressing the F[g]
in terms of singular moduli, class numbers and critical L-values, it is natural to ask whether the infinitedimensional O’N-module W reveals deep arithmetic information about the modular curves
they organize, which include the positive genus curves
{X0(11), X0(14), X0(15), X0(19), X0(20), X0(28), X0(31)}
related to the X
+
0
(N) in (1.1). For example, are there interesting congruences modulo primes
p|#O’N which relate the graded components Wm to classical objects in number theory and
arithmetic geometry? This is indeed the case, and we now describe surprising congruences
which relate graded dimensions and traces of W to class numbers and Selmer groups and
Tate–Shafarevich groups of elliptic curves.
Remark. Suppose that p is prime and gn (resp. gnp) are elements of O’N with order n (resp.
np). Then by Theorem 1.1, we have that tr(gn|Wm) ≡ tr(gnp|Wm) (mod p) for all m. In
particular, if o(g) = p, then for all m we have
dim Wm ≡ tr(g|Wm) (mod p).
The following theorem concerns congruences modulo small primes p and ideal class groups
of imaginary quadratic fields. Here and in the following, we denote by H(D) the Hurwitz class
number of positive definite binary quadratic forms of discriminant −D < 0 (cf. Section 5).
Theorem 1.2. Suppose that −D < 0 is a fundamental discriminant. Then the following
are true:
(1) If −D < −8 is even and g2 ∈ O’N has order 2, then
dim WD ≡ tr(g2|WD) ≡ −24H(D) ≡ 0 (mod 24
).
(2) If p ∈ {3, 5, 7},

−D
p

= −1 and gp ∈ O’N has order p, then
dim WD ≡ tr(gp|WD) ≡
(
−24H(D) (mod 32
) if p = 3,
−24H(D) (mod p) if p = 5, 7.
Remark. Systematic congruences which assert for 
−D
p

= −1 that
dim WD ≡ −24H(D) (mod p)
6 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
do not seem to hold for p ≥ 17. However, this congruence holds for p = 13, a bonus because
13 - #O’N.
Remark. As the proof of Theorem 1.2 will reveal, it holds true that if −D < −8 is an even
fundamental discriminant, then H(D) is even, and dim WD ≡ 0 (mod 24
).
In view of Theorem 1.2, it is natural to consider the primes p = 11, 19 and 31 which
also divide #O’N. For these primes, a refinement of the congruences above is necessary. In
particular, for the primes 11 and 19 we obtain congruences which relate dim WD to Selmer
groups and Tate–Shafarevich groups of elliptic curves (cf. [67, Chapter X]).
Let E/Q be an elliptic curve given by
E : y
2 + a1xy + a3y = x
3 + a2x
2 + a4x + a6
where a1, a2, a3, a4, a6 ∈ Z. For fundamental discriminants ∆, let E(∆) denote its ∆-
quadratic twist, and let rk(E(∆)) denote its Mordell–Weil rank over Q. The O’N-module W
encodes deep information about the Selmer and Tate–Shafarevich groups of the quadratic
twists of elliptic curves with conductor 11, 14, 15, and 19. To make this precise, suppose
that ` is an odd prime. Then for each curve E(∆) we have the short exact sequence
1 → E(∆)/`E(∆) → Sel(E(∆))[`] → X(E(D))[`] → 1,
where Sel(E(D))[`] is the `-Selmer group of E(∆), and X(E(D))[`] denotes the elements of
the Tate–Shafarevich group X(E(∆)) with order dividing `.
For p = 11 and 19, we let Ep/Q be the Γ0(p)-optimal elliptic curves given by the Weierstrass models
E11 : y
2 + y = x
3 − x
2 − 10x − 20,
E19 : y
2 + y = x
3 + x
2 − 9x − 15,
see [55, Elliptic Curve 11.a2, Elliptic Curve 19.a2]. We obtain the following congruence relating the graded dimension dim WD to class numbers of Selmer groups and Tate–Shafarevich
groups of such twists.
Theorem 1.3. Assume the Birch and Swinnerton-Dyer Conjecture. If p = 11 or 19 and
−D < 0 is a fundamental discriminant for which 
−D
p

= −1, and gp ∈ O’N has order p,
then the following are true.
(1) We have that Sel(Ep(−D))[p] 6= {0} if and only if
dim WD ≡ tr(gp|WD) ≡ −24H(D) (mod p).
(2) Suppose that L(Ep(−D), 1) 6= 0. Then we have that rk(E(−D)) = 0. Moreover, we
have p|#X(Ep(−D)) if and only if
dim WD ≡ tr(gp|WD) ≡ −24H(D) (mod p).
Remark. The claim about ranks in Theorem 1.3 (2) is unconditional thanks to the work of
Kolyvagin [54].
O’NAN MOONSHINE AND ARITHMETIC 7
Remark. By Goldfeld’s famous conjecture on ranks of quadratic twists of elliptic curves [42],
it turns out that the hypothesis in Theorem 1.3 (2) is expected to hold for 100% of the
−D for which 
−D
p

= −1. Therefore, for almost all such −D, we should have a test for
determining the presence of order p elements in these Tate–Shafarevich groups.
Remark. There is a more complicated congruence for the prime p = 31. For fundamental
discriminants −D < 0 satisfying
−D
31 
= −1, we have that dim WD ≡ tr(g31|WD) (mod 31)
are related to the central critical values of the −D twists of the L-function for the genus 2
curve
C : y
2 + (x
3 + x + 1)y = x
5 + x
4 + x
3 − x − 1
(cf. [55, Genus 2 Curve 961.a.961.3]). Its L-function arises from the two newforms in
S2(Γ0(31)) which are Galois conjugates. Namely, if φ := 1+√
5
2
then the two newforms are f
σ
and
f(τ ) := X∞
n=1
a(n)q
n = q + φq2 − 2φq3 + (φ − 1)q
4 + q
5 − (2φ + 2)q
6 + O(q
7
),
where σ(
√
5) = −
√
5. If p - 31 is prime, then the local L-factor Lp(T) at p is
Lp(T) := (1 − a(p)T + pT2
)(1 − σ(a(p))T + T
2
).
Remark. Apart from the claims about tr(g17|WD) (there are no elements of order 17 in O’N),
Theorem 1.3 holds for p = 17 as well. Namely, the congruences hold for E17, the optimal
Γ0(17) elliptic curve over Q (cf. [55, Elliptic Curve 17.a3]) given by
E17 : y
2 + xy + y = x
3 − x
2 − x − 14.
The two theorems on congruences above only pertain to the dimensions of the graded
components of the O’N-module W. We now turn to congruences for graded traces for
elements of order 2 and 3. To this end, we let E14 and E15 be the corresponding optimal
elliptic curves over Q (cf. see [55, Elliptic Curve 14.a6, Elliptic Curve 15.a5]) given by
E14 : y
2 + xy + y = x
3 + 4x − 6,
E15 : y
2 + xy + y = x
3 + x
2 − 10x − 10.
Using work of Skinner–Urban [68, 69] related to the Iwasawa main conjectures for GL2, we
obtain the following unconditional result.
Theorem 1.4. Assume the notation above, and suppose that N ∈ {14, 15}. If p is the unique
prime ≥ 5 dividing N, then let δp :=
p−1
2
and let p
0
:= N/p. If −D < 0 is a fundamental
discriminant for which 
−D
p

= −1 and 
−D
p
0

= 1, then the following are true.
(1) We have that Sel(EN (−D))[p] 6= {0} if and only if
tr(gp
0|WD) ≡ tr(gN |WD) ≡ δp · (H(D) − δpH
(p
0
)
(D)) (mod p).
(2) Suppose that L(EN (−D), 1) 6= 0. Then we have that rk(E(−D)) = 0. Moreover, we
have p|#X(EN (−D)) if and only if
tr(gp
0|WD) ≡ tr(gN |WD) ≡ δp · (H(D) − δpH
(p
0
)
(D)) (mod p).
8 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
Remark. We note that Theorem 1.4 does not apply for p = 2 (resp. p = 3) when N = 14
(resp. N = 15). In the case of p = 2 the work of Skinner–Urban does not apply. For p = 3
the connection between graded traces and central values of Hasse-Weil L-functions does not
hold. Namely, a critical hypothesis due to Kohnen in terms of eigenvalues of Atkin–Lehner
involutions fails (cf. Proposition 4.4).
Remark. In view of the new results presented here, it is natural to wonder where one should
look for further moonshine. It seems likely that other sporadic groups will fall within the
scope of weight 3/2 moonshine. In another direction, one can ask about other half-integral
weights. Also, it is natural to wonder if there are extensions of moonshine to Shimura curves
and varieties. Are there infinite-dimensional G-modules which organize the arithmetic of
their divisors?
1.3. Methods. To prove Theorem 1.1, we employ the theory of Rademacher sums, harmonic
Maass forms, and standard facts about the representation theory of finite groups. Namely, we
make use of the character table of O’N (cf. Table A.1), and the Schur orthogonality relations
for group characters. In Section 2, we first recall essential facts about harmonic Maass forms
and Rademacher sums. In Section 3, we prove a theorem which explicitly constructs weight
3/2 harmonic Maass forms, one for each conjugacy class of O’N. Furthermore, we establish
that the corresponding mock modular forms have integer Fourier coefficients. To complete
the proof, we apply the Schur orthogonality relations to these functions to construct weight
3/2 mock modular forms whose coefficients encode the multiplicities of the irreducibles of the
graded components of the alleged module W. The proof is complete once it is established
that these multiplicities are integral. Since the obstruction to integrality is bounded by
group theoretical considerations, the proof of integrality follows by confirming sufficiently
many congruence relations among these forms. These calculations confirm that W is a virtual
module. However, as mentioned earlier, it turns out that the multiplicities of each irreducible
are non-negative in Wm once m > 12. This claim follows from an analytic argument which
involves bounding sums of Kloosterman sums. These statements are proved in Section 4. In
Section 5 we recall properties of singular moduli, and we interpret the mock modular forms
number theoretically in terms of singular moduli and class numbers and cusp forms. We
prove Theorems 1.2, 1.3 and 1.4 in Section 6. These proofs require the explicit formulas
for the F[g]
, the results in Section 5, and the work of Skinner–Urban on the Birch and
Swinnerton-Dyer Conjecture. We conclude the paper in Section 7 with numerical examples
of some of these results.
Acknowledgements
The authors thank Michael Griffin, Dick Gross, Winfried Kohnen, Martin Raum, and Jeremy
Rouse for helpful comments. The authors also thank Drew Sutherland for calculations which
appear in the examples offered in this paper.
2. Rademacher Sums and Harmonic Maass Forms
Harmonic Maass forms are now a central topic in number theory. Their study originates
from the work of Bruinier–Funke [13] on geometric theta lifts and Zwegers’ seminal work
O’NAN MOONSHINE AND ARITHMETIC 9
[81] on Ramanujan’s mock theta functions. These realizations played a central role in the
work of Bringmann and one of the authors on the Andrews–Dragonette Conjecture and
Dyson’s partition ranks [10, 12]. For an overview on the subject of harmonic Maass forms
and its applications in number theory and various other fields of mathematics, including
mathematical physics, we refer the reader to [9, 26, 61, 80].
Here, we briefly recall the essential facts about harmonic Maass forms that are required
in this paper. Namely, we recall Rademacher sums, and we describe their projection to
Kohnen’s plus space.
2.1. Rademacher Sums. Here and throughout, we let τ = u + iv, u, v ∈ R denote a
variable in the upper half-plane H and we use the shorthands e(α) := e
2πiα and q := e(τ ).
Definition 2.1. We call a smooth function f : H → C a harmonic Maass form of weight
k ∈
1
2
Z of level N if the following conditions are satisfied:
(1) We have f|kγ(τ ) = f(τ ) for all γ ∈ Γ0(N) and τ ∈ H, where we define
f|kγ(τ ) := (
(cτ + d)
−k
f

aτ+b
cτ+d

if k ∈ Z
 c
d

εd
2k √
cτ + d
−2k
f

aτ+b
cτ+d

if k ∈
1
2 + Z.
with
εd := (
1 d ≡ 1 (mod 4),
i d ≡ 3 (mod 4).
and where we assume 4|N if k /∈ Z.
(2) The function f is annihilated by the weight k hyperbolic Laplacian,
∆kf := 
−v
2

∂
2
∂u2
+
∂
2
∂v2

+ ikv 
∂
∂u + i
∂
∂v f ≡ 0.
(3) There is a polynomial P(q
−1
) such that f(τ ) − P(e
−2πiτ ) = O(v
c
) for some c ∈ R as
v → ∞. Analogous conditions are required at all cusps of Γ0(N).
We denote the space of harmonic Maass forms of weight k, level N by Hk(Γ0(N)).
Remark. We note that condition (3) in the definition above differs from other definitions
which occur commonly in the literature. For example, harmonic Maass forms with principal
parts are those forms for which the O(v
c
) bound is replaced by O(e
−cv) for c > 0. Namely,
the harmonic Maass forms we consider here are permitted to have 0
th Fourier coefficients
which are essentially powers of v.
For the basic properties of these functions, we again refer to the literature mentioned
above. We mention however the following lemmas.
Lemma 2.2. Let f ∈ Hk(Γ0(N)) be a harmonic Maass form of weight k 6= 1. Then there is
a canonical splitting
(2.1) f(τ ) = f
+(τ ) + f
−(τ ),
10 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
where for some m0 ∈ Z we have the Fourier expansions
f
+(τ ) := X∞
n=m0
c
+
f
(n)q
n
,
and
f
−(τ ) := c
−
f
(0)(4πv)
1−k
k − 1
+
X∞
n=1
c
−
f
(n)n
k−1Γ(1 − k; 4πnv)q
−n
,
where Γ(α; x) denotes the usual incomplete Gamma function.
The q-series f
+ in (2.1)) is called the holomorphic part of the harmonic Maass form f. The
next lemma seems to have been missed by the literature.
Lemma 2.3. A harmonic Maass form whose holomorphic part vanishes at all cusps is a
(holomorphic) cusp form.
Proof. This is a direct consequence of the properties of the Bruinier–Funke pairing (cf.
Proposition 3.5 in [13]).
A convenient way to construct harmonic Maass forms or mock modular forms, which are
holomorphic parts of harmonic Maass forms, is through Rademacher sums. These were
introduced by Rademacher in his work on coefficients of the J-function [63], and further
developed in the context of moonshine mainly by Cheng, Frenkel and one of the authors
[18, 19, 31].
Rademacher sums can be thought of as low weight analogues of Poincaré series. For a
fixed level N and some K > 0, we define the set
ΓK,K2 (N) := 
(
a b
c d ) ∈ Γ0(N) : |c| < K and |d| < K2
	
.
For an integer µ, we can use this to formally define the Rademacher sum
R
[µ]
N,k(τ ) = lim
K→∞
X
γ∈Γ∞\ΓK,K2 (N)
q
µ
|kγ.
If convergent, these sums define mock modular forms of the indicated level and weight.
Convergence for these series however is in general a delicate matter when the weight k is
between 0 and 2. We will be interested in these series when the weight is k =
3
2
in which
case it has been established in [18, Section 5] that they do converge (possibly using a certain
regularization explained in loc. cit.) and define holomorphic functions on H.
By construction, Rademacher sums are 1-periodic and therefore have a Fourier expansion.
It is given in terms of infinite sums of Kloosterman sums
(2.2) Kk(m, n, c) := X∗
d (mod c)
c
d

ε
2k
d
e

md + nd
c

weighted by Bessel functions. Here we have that k ∈
1
2 + Z, c is divisible by 4, the ∗ at
the sum indicates that it runs over primitive residue classes modulo c, and d denotes the
multiplicative inverse of d modulo c. Computing the Fourier expansion of a Rademacher
sum is basically a standard computation, see for instance [19, Section 3.1] and [61, Section
8.3].
O’NAN MOONSHINE AND ARITHMETIC 11
Theorem 2.4. Assuming locally uniform convergence, then for µ ≤ 0 and k ∈
1
2 + N and
4|N, the Rademacher sum R
[µ]
N,k defines a mock modular form of weight k for Γ0(N) whose
shadow is given by a constant multiple of the Rademacher sum R
[−µ]
N,2−k
. Its Fourier expansion
is given by
R
[µ]
N,k(τ ) = q
µ +
X∞
n=1
c
[µ]
N,k(n)q
n
,
where
(2.3) c
[µ]
N,k(n) = −2πik




n
µ




k−1
2 X
c>0
c≡0 (mod N)
Kk(µ, n, c)
c
· Ik−1

4π
p
|µn|
c
!
for µ < 0 and
(2.4) c
[0]
N,k(n) = (−2πi)
k n
k−1
Γ(k)
X
c>0
c≡0 (mod N)
Kk(0, n, c)
c
k
.
The completion Rd[µ]
N,k of R
[µ]
N,k to a harmonic Maass form has a pole of order µ at the cusp
∞ and vanishes at all other cusps.
Remark. One can also consider Rademacher sums of weights ≤ 1/2, which are the main
subject of [18] and play a crucial rule in both umbral and Thompson moonshine. The
formulas look very similar in those cases, but since they are not needed, we omit them here.
2.2. Kohnen’s Plus Space. In [53], Kohnen introduced the notion of the so-called plus
space, a natural subspace of weight k +
1
2
cusp forms for Γ0(4N) which is isomorphic via
the Shimura correspondence to the space of weight 2k cusp forms of level N as a Hecke
module, provided that N is odd and square-free. This space is easily characterized via
Fourier expansions. Namely, it consists of all forms in Sk+ 1
2
(Γ0(4N)) (or, by extension,
M!
k+ 1
2
(Γ0(4N)) and also Hk+ 1
2
(Γ0(4N))) whose Fourier coefficients are supported on exponents n with n ≡ 0,(−1)k
(mod 4). There is a natural projection operator
| pr : Sk+ 1
2
(Γ0(4N)) → S
+
k+ 1
2
(Γ0(4N))
for N odd given in terms of slash operators (see loc. cit.), which extends to spaces of
weakly holomorphic modular forms and harmonic Maass forms. The action of this projection
operator on principal parts of harmonic Maass forms is described in the following lemma (cf.
Lemma 2.9 in [44]).
Lemma 2.5. Let N be odd and let f ∈ Hk+ 1
2
(Γ0(4N)) for some k ∈ N0. Suppose that
f
+(τ ) = q
−m +
X∞
n=0
anq
n
for some m > 0 with −m ≡ 0,(−1)k
(mod 4), and suppose also that f has a non-vanishing
principal part only at the cusp ∞ and is bounded at the other cusps of Γ0(4N). Then the
12 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
projection f| pr of f to the plus space has a pole of order m at ∞ and has a pole of order m
4
either at the cusp 1
N
if m ≡ 0 (mod 4), or at the cusp 1
2N
if −m ≡ (−1)k
(mod 4), and is
bounded at all other cusps.
For the purpose of this paper, we are particularly interested in the Fourier expansion
of weight 3/2 Rademacher sums projected to the plus space (see the following section).
Convergence for these follows along the same lines as in [18, Section 5]. The following
proposition gives their Fourier expansion explicitly.
Proposition 2.6. Consider the Rademacher sum R
[µ]
4N, 3
2
for µ ≤ 0 such that µ ≡ 0, 3
(mod 4) and N odd. Then we have that
R
[µ],+
4N, 3
2
(τ ) := 
R
[µ]
4N, 3
2
| pr
(τ ) = q
µ +
X
n>0
n≡0,3 (mod 4)
c
[µ],+
4N, 3
2
(n)q
n
,
where we have
(2.5) c
[µ],+
4N, 3
2
(n) = κ(µ, n)
X∞
c=1
(1 + δodd(Nc)) K3
2
(µ, n, 4Nc) · I(µ, n, Nc),
with
(2.6) κ(µ, n) := (
2πe
−
3
8

if µ = 0,
2πe
−
3
8

(n/|µ|)
1
4 otherwise,
(2.7) δodd(n) := (
1 if n is odd,
0 otherwise,
and
(2.8) I(µ, n, c) :=



(2πn)
1
2
c
3
2 Γ(3/2)
if m = 0,
I 1
2

4π
√
|µn|
c

c
otherwise.
The following proposition shows that the vanishing of Kloosterman sums automatically
forces certain even-level Rademacher sums to be in the plus space.
Proposition 2.7. The Rademacher sum R
[µ]
3
2
,4N
is automatically in the plus space if N is
even and µ ≡ 0, 3 (mod 4). Moreover, if N, µ ≡ 0 (mod 4), then the Fourier coefficients of
R
[µ]
3
2
,4N
are supported on exponents divisible by 4.
Proof. We begin by noting that if c is divisible by 8, then the Kloosterman sum K(m, n, c)
in (2.2) vanishes unless m − n ≡ 0, 3 (mod 4). If c is divisible by 16, the same sum vanishes
unless m ≡ n (mod 4). Therefore, the claim follows from Theorem 2.4. 
O’NAN MOONSHINE AND ARITHMETIC 13
Remark. This is an easy restatement (and slight correction) of [44, Lemma 2.10].
Remark. We note that the formulas in Proposition 2.6 also hold for even N if one defines the
projection operator pr for even levels as a suitable sieving operator, which one easily sees by
a comparison to Theorem 2.4.
3. The Relevant Mock Modular Forms
Here we use the results from the previous section to construct the weight 3/2 harmonic
Maass forms which we will later prove correspond to the McKay–Thompson series for the
O’N-module W whose existence shall be proved later. Namely, the main result here is the
following theorem.
Theorem 3.1. Assuming the notation above, the following are true.
(1) For every conjugacy class [g] of O’N there is a unique mock modular form
(3.1) F[g](τ ) = −q
−4 + 2 +X
n=1
a[g](n)q
n
of weight 3/2 for the group Γ0(4o(g)) satisfying the following conditions:
(a) F[g](τ ) lies in the Kohnen plus space, i.e., a[g](n) = 0 if n ≡ 1, 2 (mod 4).
(b) F[g](τ ) has a pole of order 4 at the cusp ∞, a pole of order 1
4
at the cusp 1
o(g)
if
o(g) is odd (as forced by the projection to the plus space, see Lemma 2.5), and
vanishes at all other cusps.
(c) We have a[g](3) = χ7(g), and a[g](4) = χ1(g) + χ12(g) + χ18(g), and a[g](7) as
given in Tables B.1 to B.3, where χj
, for j = 1, ..., 30, denotes the j
th irreducible
character of O’N as given in Table A.1.
(2) The function F[g](τ ) above has integer Fourier coefficients. Furthermore, if o(g) 6= 16,
then it is a weakly holomorphic modular form.
Remark. One can also give a more intrinsic description of the conditions in part (c) above.
The proof of the theorem will show that F[g]
is already determined by conditions (a) and (b)
in part (1), for the 19 conjugacy classes [g] such that o(g) ∈ { / 11, 14, 15, 19, 28, 31}. For the
remaining conjugacy classes we remark that whenever a prime p divides o(g), we need the
congruence
(3.2) a[g](n) ≡ a[g
0
](n) (mod p)
where o(g
0
) = o(g)/p in order for these to be generalized characters for O’N. Whenever one
can choose1
the coefficient a[g](n) for the function F[g]
, one picks the least integer in absolute
value satisfying (3.2) for all primes p | o(g).
Proof of Theorem 3.1. Let g ∈ O’N be any element. Then the difference of Rademacher
sums
Fe[g](τ ) := −R
[−4]
3
2
,4o(g)
(τ ) + 2R
[0]
3
2
,4o(g)
(τ )
1This turns out to be the case for n = 3 and o(g) ∈ {11, 15}, for n = 4 for o(g) ∈ {14, 19} and for
n ∈ {4, 7} for o(g) ∈ {28, 31}.
14 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
of level 4o(g) is a mock modular form with the correct principal part at infinity and vanishes
at all other cusps by Theorem 2.4. If o(g) is even, then we know from Proposition 2.7 that
this function is in the plus space. If on the other hand, o(g) is odd, then we use the projection
operator | pr to map it into the plus space, which by Lemma 2.5 introduces an additional pole
of order 1
4
at the cusp 1
o(g)
. This establishes the existence of a function satisfying properties
(a) and (b) in Theorem 3.1 (1).
By Lemma 2.3, we see immediately that the above properties determine a mock modular
form uniquely up to cusp forms. Unless o(g) ∈ {11, 14, 15, 19, 28, 31}, there are no cusp
forms of weight 3/2 in the plus space, so one checks directly that in all those cases condition
(c) is satisfied. In the remaining cases, condition (c) uniquely determines the contribution
from cusp forms, because, as one can check using standard computer algebra systems2
, any
weight 3/2 cusp form of one of the given levels in the plus space is uniquely determined by
the coefficients of q
3
, q4
, and q
7
.
It remains to show that for o(g) 6= 16 the function F[g]
is actually weakly holomorphic
instead of just mock modular. First suppose that o(g) is odd or 2||o(g). Then, because in
those cases o(g) is square-free, the shadow of F[g](τ ) must be a multiple of
ϑ(τ ) := X
n∈Z
q
n
2
,
which follows from the Serre-Stark basis theorem [66]. We compute the Bruinier–Funke
pairings (see Proposition 3.5 in [13])
{R\[−4],+
3
2
,4o(g)
(τ ), ϑ(τ )} = 2c and {R\[0],+
3
2
,4o(g)
(τ ), ϑ(τ )} = c,
where c is some constant, which immediately shows that the shadow of the mock modular
form F[g](τ ) = −R
[−4],+
3
2
,4o(g)
(τ ) + 2R
[0],+
3
2
,4o(g)
(τ ) is 0, whence it is indeed a weakly holomorphic
modular form.
If o(g) is divisible by 4 or 8, but not 16, the space of possible shadows is a priori 2-
dimensional, generated by ϑ(τ ) and ϑ(4τ ), but Proposition 2.7 and the fact that the shadow
of a Rademacher sum is again a Rademacher sum show that the shadow’s Fourier coefficients
must be supported on exponents divisible by 4. So in fact, only multiplies of ϑ(4τ ) can occur
as shadows and the same computation as above shows the claim, observing that the only
order left over is o(g) = 16.
4. Proof of Theorem 1.1
Here we prove that the mock modular forms given in Theorem 3.1 are McKay–Thompson
series for the infinite-dimensional O’N-module W. We begin by stating a refined form of
Theorem 1.1.
Theorem 4.1. There is an infinite-dimensional graded virtual O’N-module
W =
M∞
m=3
m≡0,3 (mod 4)
Wm
2The authors used Magma [8] for these computations
O’NAN MOONSHINE AND ARITHMETIC 15
such that we have
tr(g|Wm) = a[g](m),
for all m. Moreover, Wm is an honest O’N-module for m /∈ {7, 8, 12} (see Tables B.1 to B.3).
We break down the proof of this theorem into separate pieces. Using the Schur orthogonality relations on the irreducible represenations of O’N, we construct weight 3/2 mock
modular forms whose coefficients are the multiplicities of the irreducible components if and
only if W exists. Therefore, the proof of Theorem 4.1 boils down to proving that these
multiplicities are integral and non-negative for m 6∈ {7, 8, 12}. In Section 4.1 we establish
integrality of these alleged multiplicities, and then in Section 4.2 we establish the claim on
non-negativity.
4.1. Integrality of Multiplicities. For every prime p | #O’N, we find linear congruences
among the alleged McKay–Thompson series. Here, we prove these, but first we note that
their truth implies the following systematic congruences.
Theorem 4.2. Let gj ∈ O’N of order dj
, j = 1, 2, with d2 = p
c
· d1 for some prime number
p and c ≥ 1. Then we have the congruence
F[g1] ≡ F[g2] (mod p).
In Appendix C, we list these congruences, which sometimes hold with higher prime power
moduli than stated in Theorem 4.2. Assuming their correctness for the moment, we can
show integrality just as described in [44]. For the convenience of the reader, we recall the
method briefly.
Let C ∈ Z
30×∞ denote the matrix formed by the coefficients of the functions F[g](τ ) for
each of the 30 conjugacy classes of O’N (in practice one uses of course a 30 × B matrix
for some large B). Further denote by X ∈ Q
30×30 the matrix whose rows are indexed by
irreducible characters and whose columns are indexed by conjugacy classes of O’N, with
Xχ,[g]
:=
χ(g)
#C(g)
,
where C(g) denotes the centralizer of g ∈ O’N. By the first Schur orthogonality relation we
see that the matrix
m := XC
gives the multiplicities of each irreducible representation in the alleged virtual representation
in Theorem 4.1. Since there are repetitions among the rows of C, because the functions
F[g](τ ) depend only on the order of elements in [g], it does not have full rank, but by just
deleting the repetitions it does turn out to have full rank, which is 18. Let N∗ ∈ Z
18×30
denote the matrix performing this operation and let N ∈ Z
30×18 be the matrix that undoes
it, so that
m = XNN∗C.
Now for each prime p | #O’N, we can reduce the matrix N∗C according to the aforementioned
congruences as in [44] by left-multiplying by a matrix Mp ∈ Q18×18, which is easily seen to
have full rank. Hence we get
m = (XNM−1
p
) · (MpN∗C).
16 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
The congruences in Appendix C ensure that the matrix MpN∗C ∈ Q18×∞ has all integer
entries and one can check directly that the matrix XNM−1
p ∈ Q
30×18 has p-integral (rational)
entries for every p. This shows that m has p-integral entries as well for each p | #O’N, hence
its entries must be integers, as claimed.
It remains to show the congruences. Since by Theorem 3.1, all functions F[g](τ ) with
o(g) 6= 16 are weakly holomorphic modular forms, we can prove all the congruences not
involving F16ABCD with standard techniques from the theory of modular forms. Probably
the most uniform way would be to multiply each of the congruences by the unique cusp
form g in S
+
25
2
(Γ0(4)) such that g(τ ) = q
4 + O(q
5
) (which has integral coefficients), thereby
reducing the problem to congruences among holomorphic modular forms of weight 14, which
can be checked in all cases using the Sturm bound [70], which is at most 225 in all cases.
In order to prove the remaining 4 congruences, we note that
(4.1) F16ABCD(τ ) − 8H (4τ ) + 32H (16τ ) ∈ M
+,!
3
2
(Γ0(64))
is a weakly holomorphic modular form, where H (τ ) = P∞
n=0 H(n)q
n denotes the generating
function of the Hurwitz class numbers of binary quadratic forms (see Section 5 and [49, 76]).
This can be seen as follows: For each level N there is an even weight k and a unique (up
to normalization) holomorphic modular form gN (τ ), whose divisor is supported only at the
cusp ∞ of the modular curve X0(N) (see Lemma 13 in [64]). Using this, it is straightforward
to construct a weakly holomorphic modular form f16(τ ) = q
−4 +O(1) ∈ M
+,!
3
2
(Γ0(64)), which
has a pole of order 4 at ∞ and vanishing principal part at all other cusps. Hence the
difference F16ABCD(τ ) − f16(τ ) is a mock modular form for Γ0(64) of weight 3/2 which is
bounded at all cusps. The space of such forms is well-known to be generated by a basis
of M3
2
(Γ0(64)), as well as the functions H (τ ), H (4τ ), and H (16τ ). Solving the resulting
linear system implies the claim in (4.1).
We further remark that in each congruence involving F16ABCD(τ ), the factor in front of
said function has 2-adic valuation `−3, where the congruence is modulo 2
`
. It thus suffices to
show that the function 4H (4τ )−16H (16τ ) (which has rational, but 2-integral coefficients)
is congruent to a modular form modulo 2
2
, since then, the Sturm bound argument from
above can be used to prove the congruences in Appendix C (with the same bound as above).
To be more precise, we claim that
(4.2) 4H (4τ ) ≡ ϑ(16τ )
3 ≡ ϑ(16τ ) (mod 4),
where the second congruence is of course obvious. The Hurwitz class number H(n) is not 2-
integral if and only if n = 4m2
, since only then is there exactly one class of binary quadratic
forms containing the form m(x
2+y
2
), which is counted with multiplicity 1
2
, so that H(4m2
) ∈
1
2 + Z. Therefore we have the congruence 4H (τ ) ≡ ϑ(4τ ) (mod 4), ergo (4.2).
4.2. Positivity of Multiplicities. Denote by multj (n) the multiplicity of the irreducible
character χj of O’N in the virtual module Wn as in Theorem 4.1, whose associated generalized
character is given by the coefficients a•(n), cf. Theorem 3.1. Then the Schur orthogonality
O’NAN MOONSHINE AND ARITHMETIC 17
relations and the triangle inequality tell us that
(4.3)
multj (n) = X
[g]⊆O’N
1
#C(g)
a[g](n)χj (g)
≥
|a1(n)|
#O’N χj (1) −
X
[g]6=1A
|a[g](n)|
#C(g)
|χj (g)|,
where the summation runs through all conjugacy classes of O’N. Hence in order to show the
eventual positivity of all multj (n), we want to establish explicit lower bounds on a1(n) and
upper bounds on a[g](n) for g 6= 1. Recall that
F[g](τ ) = −q
−4 + 2 +X∞
n=1
a[g](n)q
n = −R
[−4]
3
2
,4o(g)
(τ ) + 2R
[0]
3
2
,4o(g)
(τ ) + cusp form.
We bound each of the components individually, following the strategy already employed in
[32, 40, 44], which we sketch briefly for the convenience of the reader. Note however that in
the cited papers, only the coefficients of one Rademacher sum had to be considered, since
the “corrections” there were known to come from weight 1
2 modular forms, whose coefficients
are bounded, while in our case, also the corrections can grow with n.
Since the computations necessary to bound the contribution coming from the Rademacher
sum R
[−4]
3
2
,4o(g)
, which is obviously going to be the dominant part, have been carried out in detail
in [40, 44], we omit them here. The idea is to use the known formula for the coefficients of
the Rademacher sum in terms of infinite sums of Kloosterman sums weighted by I-Bessel
functions, see Section 2. One then splits this sum into three parts, a dominant part, an
absolutely convergent remainder term and a value of a Selberg–Kloosterman zeta function,
the first two of which may be bounded by elementary means, and for the third, one uses
Proposition 4.1 in [44] (which we note is directly applicable to our situation).
4.2.1. Bounding Coefficients of Rademacher Sums. From Proposition 5.2 below, we see that
the index 0 Rademacher sum can be explicitly given in terms of generating functions of
generalized Hurwitz class numbers H(N)
(n) (see Section 5 for the definition). While strong
bounds for class numbers are known (see for instance Chapter 23 in [52] and the references
therein), they are usually not explicit. For our purposes, crude bounds on class numbers
suffice.
Proposition 4.3. For every N ∈ N, −D ≤ −5 a negative discriminant and ε > 0 we have
H
(N)
(D) ≤ [SL2(Z) : Γ0(N)]cεD
ε
·
√
D
2π

1 +
1
2
log D

,
where we can choose
cε =
Y
p<e
1
2ε
(2εp1/ log p−2ε
log p)
−1
.
Proof. First we note that we trivially have the bound H(N)
(D) ≤ [SL2(Z) : Γ0(N)]H(1)(D)
by definition. Now suppose for the moment that D is a fundamental discriminant. Then
18 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
Dirichlet’s class number formula gives
H(D) =
√
D
2π
· L

1,

−D
•
 .
Theorem 13.3 of Chapter 12 in [50] tells us that for D ≥ 5 we have the upper bound
L

1,

−D
•
 < 1 +
1
2
log D.
By [77, pp. 73f.], Dirichlet’s formula is also valid for non-fundamental discriminants if only
primitive forms are counted, so that we get the bound
H(D) ≤ τ(D)
√
D
2π

1 +
1
2
log D

,
where τ(n) denotes the number of square divisors of n. Considering the prime factorisation
of D, it is elementary to see that τ(D) ≤ cεDε
for any ε > 0 and cε as claimed.
This result together with Proposition 5.2 gives a sufficient and explicit bound for the
coefficients of the Rademacher sum R
[0]
3
2
,4o(g)
. For the actual computations we choose ε =
1
8
,
which yields cε ≈ 10.6766.
4.2.2. Bounding Coefficients of Cusp Forms. For g ∈ O’N with
o(g) ∈ {11, 14, 15, 19, 28, 31},
there are non-trivial cusp forms in S
+
3
2
(Γ0(4 · o(g))) contributing to our modular forms F[g]
,
see Appendix D. According to the Ramanujan–Petersson conjecture, the coefficients of these
cusp forms should grow like O(n
1
4 +ε
) (for n square-free), unconditional bounds (again for
square-free n) have been obtained by Iwaniec [51] for weights ≥ 5/2 and Duke [27] for weight
3/2 (see also [28]). These bounds have one main disadvantage for our purposes, namely that
the constants involved in them are not explicit or not computable. Here, we outline how
to give completely explicit and computable, but very crude, estimates for the cusp form
coefficients in question.
Let P
[m]
4N denote the cuspidal Poincaré series of weight 3/2 characterized by the Petersson
coefficient formula,
(4.4) hf, P[m]
4N i =
bf (m)
[SL2(Z) : Γ0(4N)]√
4m
∀ f(τ ) = X∞
n=1
bf (n)q
n ∈ S
+
3
2
(Γ0(4N)),
where the Petersson inner product on S
+
3
2
(Γ0(4N)) is defined by the usual double integral
hf1, f2i =
1
[SL2(Z) : Γ0(4N)] Z
Γ0(4N)\H
f1(τ )f2(τ )y
3
2
dx dy
y
2
.
The Fourier coefficients of these Poincaré series are given in terms of infinite sums of
Kloosterman sums times J-Bessel functions (see Proposition 4 in [53]), and essentially the
same computation used to bound the coefficients of the Rademacher sums R
[−4]
3
2
,4N
can be
used here as well. It is then only necessary to express the cusp forms G
(o(g)) (see again
O’NAN MOONSHINE AND ARITHMETIC 19
Appendix D) in terms of these Poincaré series, which is particularly easy in the cases where
o(g) 6= 31 is odd, since in those cases, the space S
+
3
2
(Γ0(4 · o(g))) is one-dimensional and
G
(o(g)) is a newform. Hence we have hG
(o(g)), P[m]
4N i = βhG
(o(g))
, G
(o(g))i, where we choose m
to be the order of G
(o(g)) at ∞. It therefore remains to compute the Petersson norm of the
newform G
(o(g)). This can be done by means of the following result due to Kohnen, which is
an explicit version of Waldspurger’s theorem (see Corollary 1 in [53]).
Proposition 4.4. Let N ∈ N be odd and square-free, f ∈ S
+
k+ 1
2
(Γ0(4N)) be a newform and
F ∈ S2k(Γ0(N)) the image of f under the Shimura correspondence. For a prime `|N, set
w` the eigenvalue of F under the Atkin–Lehner involution W` and choose a fundamental
discriminant D with (−1)kD > 0 and  D
`

= w`
for all `. Then we have
hf, fi =
hF, Fiπ
k
2
ω(N)
(k − 1)!|D|
k− 1
2L(F, D; k)
· |bf (|D|)|
2
,
where L(F, D; s) denotes the twist of the newform F by the quadratic character  D
•

and
ω(N) denotes the number of distinct prime divisors of N.
Since the twisted L-series has a functional equation of the usual type, there are efficient methods to compute its values numerically (the authors used the built-in intrinsics of
Magma [8]). Computing the Petersson norm of F is also possible to high accuracy, e.g. by
using the well-known relationship (cf. [25, 78])
hF, Fi =
vol(E)
4π
2
deg(ϕE),
if F is the newform is associated to the elliptic E/Q, the covolume of whose period lattice
we denote by vol(E) and whose modular parametrization3
is given by ϕE, or for N prime
using Theorem 2 in [78].
Remark. Kohnen’s result Proposition 4.4 has been extended to many situations, e.g. by Ueda
and his collaborators [73, 74] to certain even levels and forms not in the plus-space, see in
particular Corollary 1 in [56], so that the above reasoning carries over to o(g) ∈ {14, 28}, by
noting that G
(14) and G
(28) both arise from the unique normalized cusp form in S 3
2
(Γ0(28))
(not in the plus space), the former by applying sieve operators, the latter by applying the
V4-operator.
Remark. For o(g) = 31, the above reasoning only needs to be modified to take into account
that G
(31) is not a Hecke eigenform, but its decomposition into newforms is given in Appendix D. Using that these newforms are orthogonal, the only difference becomes that one
needs to take into account two Poincaré series instead of just one.
Putting the estimates for the Rademacher sums R
[−4]
3
2
,4o(g)
, R
[0]
3
2
,4o(g)
, as well as the occuring
cusp forms together and plugging them all into (4.3), one finds that the multiplicities are
3Every elliptic curve E we consider in this paper has deg(ϕE) = 1.
20 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
nonnegative as soon as n ≥ 109 (the worst case occurs for the characters χ1 and χ2).
Inspecting the remaining coefficients by computer then completes the proof of Theorem 4.1.
5. Traces of Singular Moduli
In this section, we discuss and recall some basic notation and facts about traces of singular moduli. Their study originates in seminal work by Zagier [79], and has since been an
important subject in number theory (cf. for instance [4, 11, 14, 57], just to name a few).
In the explicit context of moonshine for the Thompson group, traces of singular moduli of
these functions appeared e.g. in [48].
5.1. Genus Zero Orders. It is well-known that for an element g ∈ O’N with o(g) ∈/
{11, 14, 15, 19, 20, 28, 31}, the modular curve X0(o(g)) has genus 0, so that in those cases,
there is a Hauptmodul J
(o(g)), which can be given in terms of the Dedekind eta-function (cf.
Table 5.1), which is given by
η(τ ) := q
1
24 Y∞
n=1
(1 − q
n
).
o(g) 1 2 3 4 5 6
J
(o(g))(τ )
E4(τ)
3
∆(τ) − 744 η(τ)
24
η(2τ)
24 + 24 η(τ)
12
η(3τ)
12 + 12 η(τ)
8
η(4τ)
8 + 8 η(τ)
6
η(5τ)
6 + 6 η(τ)
5η(3τ)
η(2τ)η(6τ)
5 + 5
o(g) 7 8 10 12 16
J
(o(g))(τ )
η(τ)
4
η(7τ)
4 + 4 η(τ)
4η(4τ)
2
η(2τ)
2η(8τ)
4 + 4 η(τ)
3η(5τ)
η(2τ)η(10τ)
3 + 3 η(τ)
3η(4τ)η(6τ)
2
η(2τ)
2η(3τ)η(12τ)
3 + 3 η(τ)
2η(8τ)
η(2τ)η(16τ)
2 + 2
Table 5.1. Hauptmoduln for Γ0(o(g))
Let us introduce some notation. Denote by Q
(N)
−D the set of positive definite quadratic
forms Q = ax2 + bxy + cy2 =: [a, b, c] of discriminant −D = b
2 − 4ac < 0 such that N|a. It
is well-known that Γ0(N) acts on Q
(N)
−D with finitely many orbits, which correspond to the
so-called Heegner points on the modular curve X0(N). For Q = [a, b, c] ∈ Q(N)
−D, we denote
by τQ := −b+i
√
D
2a
the unique root of Q(x, 1) in H. For a function f : H → C invariant under
the action of Γ0(N) we then define the trace function
(5.1) Tr(N)
D (f) := X
Q∈Q(N)
−D/Γ0(N)
f(τQ)
ω(N)
(Q)
,
where ω
(N)
(Q) = 1
2
· # StabΓ0(N)(Q). Further let
H (N)
(τ ) := −
[SL2(Z) : Γ0(N)]
12
+
X
D>0
D≡0,3 (mod 4)
H
(N)
(D)q
D
O’NAN MOONSHINE AND ARITHMETIC 21
denote the generating function of the (generalized) Hurwitz class numbers of level N which
are defined as H(N)
(D) := Tr(N)
D (1). The special case of N = 1 yields the classical Hurwitz
class numbers H(1)(D) := H(D).
It is a straightforward consequence of Theorem 1.2 in [57], analogous to Theorem 1.2 in
[4], that we can describe the Fourier coefficients of the Rademacher sums R
[−4],+
3
2
,4o(g)
as traces
of the Hauptmoduln in Table 5.1.
Proposition 5.1. Let N ∈ N such that X0(N) has genus 0 and
(5.2) Tr(N)
4
(D) := 1
2

Tr(N)
D (J
(N)
2
) − Tr(N/d)
D (J
(N/d)
)

,
where J
(N)
2 = q
−2+O(q) is the unique modular function for Γ0(N) with this Fourier expansion
at infinity and no poles anywhere else and d := gcd(N, 2). Then we have
(5.3) T
(N)
(τ ) := −q
−4+
X
D>0
D≡0,3 (mod 4)
Tr(N)
4
(D)q
D = R
[−4],+
3
2
,4o(g)
(τ )−
c2
2
H (N)
(τ )+ c1
2
H (N/d)
(τ )
for some rational numbers c1 and c2. In particular, the function T (N) has integer Fourier
coefficients.
Remark. It should be pointed out that Theorem 1.2 in [57] is only stated for odd levels,
although the proof goes through for even levels as well.
Remark. The rational numbers cj
, j = 1, 2 in Proposition 5.1 are the constant terms of
the weight 0 Rademacher sums R
[−2]
0,N resp. R
[−1]
0,N/d. For a proof of the rationality of these
numbers, see Lemma 3.2 in [4].
For the Rademacher sum R
[0],+
3
2
,4·o(g)
, we get the following.
Proposition 5.2. For N ∈ N, let R := R
[0],+
3
2
,4N
denote the Rademacher sum of weight 3/2 of
level N and index 0. Then we have
R = −
12
ϕ(N)
X
d|N
d
[SL2(Z) : Γ0(d)]µ

N
d

H (d)
,
where µ and ϕ denote the Möbius function and Euler’s totient function respectively.
Proof. This follows from a straightforward modification of the proof of Theorem 1.2 in [57].

Note that the above proposition is indeed valid for all N, not just those where X0(N) has
genus 0.
Putting Propositions 5.1 and 5.2 together, we obtain explicit descriptions of the functions
F[g]
in terms of singular moduli which are given in Appendix D.
22 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
5.2. Positive Genus Orders. In the remaining cases, i.e. where
o(g) ∈ {11, 14, 15, 19, 20, 28, 31},
the modular curve X0(o(g)) has genus 2 for o(g) ∈ {28, 31} and 1 otherwise, so there is no
notion of a Hauptmodul there. However, it is known that for all these levels, the modular
curve X
+
0
(o(g)), the quotient of X0(o(g)) by Atkin–Lehner involutions, has genus 0 (see e.g.
[35]), so there exists a Hauptmodul J
(o(g),+)(τ ) for the group Γ
+
0
(o(g)), see Table 5.2. There,
fE19 denotes the weight 2 newform associated to the elliptic curve
E19 : y
2 + y = x
3 + x
2 − 9x − 15
([55, Elliptic Curve 19.a2]) and f31 = q +
1+√
5
2
q
2 + O(q
3
) denotes the unique newform in
S2(Γ0(31)) up to Galois conjugation (which is denoted by an exponent σ).
o(g) 11 14
J
(o(g),+)(τ ) −
E2(τ)−11E2(11τ)
10η(τ)
2η(11τ)
2 −
22
5 −
E2(τ)+2E2(2τ)−7E2(7τ)−14E2(14τ)
18η(τ)η(2τ)η(7τ)η(14τ) −
7
3
o(g) 15 19
J
(o(g),+)(τ ) −
E2(τ)+3E2(3τ)−5E2(5τ)−15E2(15τ)
16η(τ)η(3τ)η(5τ)η(15τ) −
5
2 −
E2(τ)−19E2(19τ)
18fE19 (τ) −
4
3
o(g) 20 28 31
J
(o(g),+)(τ )
η(2τ)
8η(10τ)
8
η(τ)
4η(4τ)
4η(5τ)
4η(20τ)
4 − 4
η(2τ)
6η(14τ)
6
η(τ)
3η(4τ)
3η(7τ)
3η(28τ)
3 − 3
√
5(f31(τ)+f
σ
31(τ)
2(f31(τ)−f
σ
31(τ) −
5
2
Table 5.2. Hauptmoduln for Γ
+
0
(o(g))
We can now again express the Fourier coefficients of the Rademacher sum R
[−4],+
3
2
,4o(g)
in terms
of singular moduli of holomorphic modular functions and class numbers.
Proposition 5.3. Let N ∈ N such that X
+
0
(N) has genus 0 and
(5.4) Tr(N,+)
4
(D) := 1
2

1
2
ω(N)
Tr(N)
D

J
(N,+)
2

−
1
2
ω(N/d)
Tr(N/d)
D

J
(N/d,+)

,
where J
(N,+)
2 = q
−2 + O(q) is the unique modular function for Γ0(N)
+ with this Fourier
expansion at infinity and no poles anywhere else and d := gcd(N, 2). Then we have
(5.5)
T
(N,+)(τ ) := q
−4 +
X
D>0
D≡0,3 (mod 4)
Tr(N,+)
4
(D)q
D = R
[−4],+
3
2
,4o(g)
(τ ) −
c2
2
H (N)
(τ ) + c1
2
H (N/d)
(τ )
O’NAN MOONSHINE AND ARITHMETIC 23
for some rational numbers c1 and c2, where ω(N) denotes the number of distinct prime
factors of N. Moreover, we have that T (N,+)(τ ) ∈ αN · q
−4Z[[q]], where
αN :=



1 if N ∈ {11, 15, 19, 31},
1
6
if N = 14,
1
4
if N = 28.
Proof. Proposition 5.1 turns out to be valid for all N, if one replaces the Hauptmodul J
(N)
by the completed Rademacher sum R[[−1]
0,N , normalized so that its constant term is 0 and J
(N)
2
by R[[−2]
0,N with the same normalization, which is the original formulation in [57]. Note that
these Rademacher sums coincide with the Hauptmoduln where applicable. Now we consider
for N0
||N, i.e. gcd(N0
, N/N0
) = 1, the Atkin–Lehner involution WN0. These involutions map
the set Q
(N)
−D/Γ0(N) bijectively to itself (see e.g. Section 1 of [46]), so that we have for any
Γ0(N)-invariant function f that
Tr(N)
D (f) = Tr(N)
D (f|WN0),
or alternatively, since there are exactly 2
ω(N) Atkin–Lehner involutions of level N, that
Tr(N)
D (f) = 1
2
ω(N)
Tr(N)
D (
X
N0
||N
f|WN0).
The function P
N0
||N
f|WN0 is then clearly Γ0(N)
+-invariant, hence in the case where f =
R[[−1]
0,N or R[[−2]
0,N has to coincide with J
(N,+) resp. J
(N,+)
2 up to a rational, additive constant,
which proves the result.
Again, the explicit expressions are given in Appendix D.
6. Number Theoretic Applications
In this section, we will prove the arithmetic applications of O’Nan moonshine given in
Theorems 1.2 to 1.4. All these proofs rely on the following easy observation.
Lemma 6.1. Let N > 1 be an integers and −D < 0 a discriminant which is not a square
in Z/NZ. Then the set Q
(N)
−D is empty. In particular, we have that Tr(N)
−D(f) = H(N)
(D) = 0
for any Γ0(N)-invariant function f.
Proof. A quadratic form [a, b, c] ∈ Q(N)
−D satisfies −D = b
2 − 4ac and N|a, hence if −D is not
a square modulo N, there cannot be any such forms.
6.1. Proof of Theorem 1.2. Suppose first that p ∈ {5, 7} and let D be as in Theorem 1.2.
The congruences in Appendix C together with the identities in Appendix D imply the congruence
dim(WD) ≡ tr(gp|WD) ≡ Tr(p)
4
(D) − 24H(D) + αpH
(p)
(D) (mod p)
24 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
for some integer αp. By Lemma 6.1, the terms Tr(p)
4
(D) and H(p)
(D) vanish for D as required,
proving the result. For p = 3, one replaces the modulus above by 3
2
, making the congruence
non-trivial.
For p = 2, we note that there is a congruence between dim WD and tr(g2|WD) modulo 2
11
by Appendix C. As one easily sees through a Sturm bound argument, we also have
dim WD ≡ tr(g2|WD) ≡ 0 (mod 16)
for D ≡ 4, 8 (mod 16), which is the case in particular when −D < 8 is an even fundamental
discriminant. The fact that for these D the class number is even can be seen in various
ways, for example by noting that by a famous theorem of Gauss and Hermite we have that
24H(D) = 2r3(D/4), where r3(n) is the number of representations of n as the sum of three
squares. Since −D is fundamental, it follows that D/4 is square-free and hence is not the
sum of three or just two equal squares. Through an easy case-by-case analysis one then finds
that r3(D/4) is always divisible by 8. Alternatively, one could also show the modular forms
congruence
X
n≡1,2 (mod 4)
r3(n)q
n ≡ 6
X∞
n=0
q
(2n+1)2
+ 4X∞
n=0
q
2(2n+1)2
(mod 8).
This completes the proof.
6.2. Preliminaries on Elliptic Curves. The proofs of Theorems 1.3 and 1.4 require a
little preparation which we provide in this section.
One of the most important open problems in the context of elliptic curves is certainly the
Birch and Swinnerton-Dyer Conjecture.
Conjecture 6.2. Let E/Q be an elliptic curve. Then we have that
(6.1) L
(r)
(E, 1)
r!ΩE
=
#X(E) · Reg(E)
Q
`
c`(E)
(#E(Q)tors)
2
,
where r denotes the order of vanishing of L(E, s) at s = 1, which equals the Mordell–Weil
rank of E, ΩE is the real period of E, Reg(E) denotes the regulator of the curve, the c`(E)
for prime ` are the Tamagawa numbers of E, and, finally, #E(Q)tors signifies the torsion
subgroup of the Q-rational points of E.
The weak Birch and Swinnerton-Dyer conjecture—that the order of vanishing of L(E, s)
at s = 1 equals the rank of E—was established for curves of ranks 0 and 1 through work
of Gross–Zagier [47] and Kolyvagin [54]. More recently, Bhargava–Shankar [5] proved, using
Kolyvagin’s theorem and the proof of the Iwasawa main conjectures for GL2 by Skinner–
Urban [69] (among other deep results), that a positive proportion of all elliptic curves satisfy
the weak Birch and Swinnerton-Dyer Conjecture.
It is known that the left-hand side of (6.1) is always a rational number, see for instance
[2, Theorem 3.2]. The following result shows that in certain situations, a local version of
Conjecture 6.2, which is going to be sufficient for our purposes, holds.
Theorem 6.3 ([68], Theorem C). Let E/Q be an elliptic curve and p ≥ 3 a prime of good
ordinary or multiplicative reduction. Further assume that the Gal(Q/Q)-representation E[p]
O’NAN MOONSHINE AND ARITHMETIC 25
is irreducible and that there exists a prime p
0 6= p at which E has multiplicative reduction
and E[p] ramifies. If L(E, 1) 6= 0, then we have that
ordp

L(E, 1)
ΩE

= ordp

#X(E)
Y
`
c`(E)
!
.
If L(E, 1) = 0, then we have Sel(E)[p] 6= {0}.
We are especially interested in quadratic twists of elliptic curves. In this context, the
following result by Agashe, giving the real period of such a twist, turns out to be very useful.
Lemma 6.4 ([3], Lemma 2.1). Let E/Q be an elliptic curve of conductor N and let −D < 0
be a fundamental discriminant coprime to N. Then we have that
ΩE(−D) = cE · c∞(E(−D)) · ω−(E)/
√
D,
where cE denotes the Manin constant of E, c∞(E(−D)) denotes the number of components
of E(−D) over R, and ω−(E) denotes the second period of the period lattice of E.
Remark. The famous Manin Conjecture states that cE = 1.
Combining this with a theorem of Kohnen [53] (cf. Proposition 4.4), we obtain the following.
Lemma 6.5. Let E/Q be an elliptic curve of odd, square-free conductor N and let −D < 0
be a fundamental discriminant satisfying
−D
`

= w`
, where w` denotes the eigenvalue of the
newform FE ∈ S2(Γ0(N)) associated to E and the Atkin–Lehner involution W`
, `|N. Denote
by D0 the smallest such discriminant. Further let fE(τ ) = P∞
n=3 bE(n)q
n ∈ S
+
3
2
(Γ0(4N)) be
the weight 3/2 cusp form associated to FE under the Shintani lift. For p ≥ 3 prime we then
have that
ordp

L(E(−D), 1)
ΩE(−D)

= ordp

L(E(−D0), 1)
ΩE(−D0)

+ ordp

bE(|D|)
2

.
Proof. By combining Proposition 4.4 and Lemma 6.4, we find for the fundamental discriminants −D < 0 as in the lemma that
(6.2) L(E(−D), 1)
ΩE(−D)
=
πhF, Fi
cE · c∞(E(−D))2ω(N)hf, fiω−(E)
· |bE(D)|
2
.
We see that the only quantities in this formula depending on D are c∞(E(−D)) and bE(D).
Since the former is always either 1 or 2 and p is odd, it doesn’t affect the p-adic valuation
at all, which proves the lemma.
Remark. If the conductor N is even but still square-free, the same result still holds along
the same lines, using the remark following Proposition 4.4. The exact formula in this case
only differs from (6.2) by a power of 2, which doesn’t affect the p-adic valuation.
26 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
6.3. Proofs. In this section, we prove Theorems 1.3 and 1.4. The proofs of both theorems
are very similar in their main steps, so we combine them here.
Proof of Theorems 1.3 and 1.4. By applying the expressions for the relevant F[g]
in terms of
traces of singular moduli, class numbers and weight 3/2 cusp forms in Appendix D, and the
congruences in Appendix C, we find that
dim(WD) ≡ tr(g11|WD) ≡ Tr(11)
4
(D) − 24H(D) + α11H
(11)(D) + γ11b11(D) (mod 11),
tr(g2|WD) ≡ tr(g14|WD) ≡ Tr(14)
4
(D) + δ7(H(D) − δ7H
(2)(D))
+ α7H
(7)(D) + β7H
(14)(D) + γ7b14(D) (mod 7),
tr(g3|WD) ≡ tr(g15|WD) ≡ Tr(15)
4
(D) + δ5(H(D) − δ5H
(3)(D))
+ α5H
(5)(D) + β5H
(15)(D) + γ5b15(D) (mod 5),
dim(WD) ≡ tr(g19|WD) ≡ Tr(19)
4
(D) − 24H(D) + α19H
(19)(D) + γ19b19(D) (mod 19),
where δp =
p−1
2
, αp, βp are some integers, γp are p-adic units, and bN (D) denotes the Dth
coefficient of the weight 3/2 cusp form G
(N)
specified in Appendix D. If −D is a fundamental
discriminant as specified in Theorems 1.3 and 1.4 respectively, then by Lemma 6.1, the
terms Tr(N)
4
(D) as well as H(p)
(D) and H(N)
(D) above disappear. This shows that the class
number congruences in our theorems hold if and only if p divides the coefficient bN (D), i.e.
by Lemma 6.54
if and only if ordp

L(EN (−D),1)
ΩEN (−D)

> 0.
Suppose for simplicity that L(EN (−D), 1) 6= 0. According to the Birch and SwinnertonDyer Conjecture 6.2, this implies that
ordp(#X(EN (−D))Y
`
c`(E(−D))) > 0,
so our theorems follow, conditionally on Conjecture 6.2, if the Tamagawa numbers c`(E(−D))
are never divisible by p in our cases. To establish this, we note (cf. [67, Appendix C, Table
15.1]) that for an elliptic curve E/Q we have that p|c`(E) if and only if the reduction
type of E at ` is In with p|n, which means that ord`(∆(E)) = n, where ∆(E) denotes
the (minimal) discriminant of E. An inspection of Tate’s algorithm for the computation
of Tamagawa numbers and the well-known formulas for minimal discriminants from the
Kraus–Laska algorithm reveals that in our case, because we are considering twists of elliptic
curves by fundamental discriminants, all the Tamagawa numbers must be in {1, 2, 3, 4}.
The argumentation in the case L(E(−D), 1) = 0 is similar. This completes the proof of
Theorem 1.3 for N ∈ {11, 19}.
The truth of Theorem 1.4 does not depend on the Birch and Swinnerton-Dyer Conjecture,
but rather on Skinner’s Theorem 6.3. A lemma of Serre [65, §2.8, Corollaire, p. 284]
shows that the Galois representations E14(−D)[7] and E15(−D)[5] are surjective and hence
irreducible. Furthermore, it is immediate to check that E14(−D) (resp. E15(−D)) has
4A Magma computation reveals that the ratio L(EN (−D0),1)
ΩEN (−D0)
for the smallest possible D0 in each case is
a p-adic unit.
O’NAN MOONSHINE AND ARITHMETIC 27
multiplicative reduction modulo 2 (resp. 3) and that E14(−D)[7] (resp. E15(−D)[5]) ramifies
there, so the conditions of Theorem 6.3 are satisfied, completing the proof of Theorem 1.4.
7. Examples
Here we offer some numerical examples which illustrate the congruences described in the
introduction.
7.1. Class Number Congruences. Here are example class number congruences that arise
from Theorem 1.2. Recall that this theorem offers congruences modulo 16, 9, 5, and 7 for
certain fundamental discriminants −D < 0 which satisfy given congruence conditions. The
three columns in Tables 7.1 to 7.4 are congruent, which illustrates the theorem.
D dim WD tr(g2|WD) −24H(D)
20 798588584512 ≡ 0 (mod 16) 576 ≡ 0 (mod 16) −48 ≡ 0 (mod 16)
24 116700...6880 ≡ 0 (mod 16) −1088 ≡ 0 (mod 16) −48 ≡ 0 (mod 16)
40 905977...8912 ≡ 0 (mod 16) −10304 ≡ 0 (mod 16) −48 ≡ 0 (mod 16)
Table 7.1. p = 2
D dim WD tr(g3|WD) −24H(D)
4 143376 ≡ 6 (mod 9) 6 ≡ 6 (mod 9) −12 ≡ 6 (mod 9)
7 8288256 ≡ 3 (mod 9) 12 ≡ 3 (mod 9) −24 ≡ 3 (mod 9)
19 392037661056 ≡ 3 (mod 9) 12 ≡ 3 (mod 9) −24 ≡ 3 (mod 9)
31 779869748441088 ≡ 0 (mod 9) 36 ≡ 0 (mod 9) −72 ≡ 0 (mod 9)
Table 7.2. p = 3
D dim WD tr(g5|WD) −24H(D)
3 26752 ≡ 2 (mod 5) 2 ≡ 2 (mod 5) −8 ≡ 2 (mod 5)
7 8288256 ≡ 1 (mod 5) 6 ≡ 1 (mod 5) −24 ≡ 1 (mod 5)
23 6103910176768 ≡ 3 (mod 5) 18 ≡ 3 (mod 5) −72 ≡ 3 (mod 5)
47 2548919136928993280 ≡ 0 (mod 5) 30 ≡ 0 (mod 5) −120 ≡ 0 (mod 5)
Table 7.3. p = 5
D dim WD tr(g7|WD) −24H(D)
4 143376 ≡ 2 (mod 7) 2 ≡ 2 (mod 7) −12 ≡ 2 (mod 7)
8 26124256 ≡ 4 (mod 7) 4 ≡ 4 (mod 7) −24 ≡ 4 (mod 7)
11 561346944 ≡ 4 (mod 7) 4 ≡ 4 (mod 7) −24 ≡ 4 (mod 7)
15 18508941312 ≡ 1 (mod 7) 8 ≡ 1 (mod 7) −48 ≡ 1 (mod 7)
71 49186850301388438689792 ≡ 0 (mod 7) 28 ≡ 0 (mod 7) −168 ≡ 0 (mod 7)
Table 7.4. p = 7
28 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
7.2. Selmer and Tate–Shafarevich Group Congruences. Theorems 1.3 and 1.4 offer
criteria for detecting elements in p-Selmer groups and Tate–Shafarevich groups of quadratic
twists of certain elliptic curves. Theorem 1.3 assumes the truth of the Birch and SwinnertonDyer Conjecture. Theorem 1.4 is unconditional thanks to results of Skinner–Urban.
Here we offer data related to the curves E14 and E15. In the notation of Theorem 1.4,
we consider fundamental discriminants −D such that 
−D
p

= −1 and 
−D
p
0

= 1. For
convenience let
H14(D) := δ7(H(D) − δ7H
(2)(D)), H15(D) := δ5(H(D) − δ5H
(3)(D)),
tr2(D) := tr(g2|WD), tr3(D) := tr(g3|WD),
Diff14(D) := H14(D) − tr2(D), Diff15(D) := H15(D) − tr3(D).
We have the following numerics5
. In Tables 7.5 and 7.6, the second and third columns offer
graded traces and differences of class numbers. The fourth and fifth columns offer Mordell–
Weil ranks and orders of Tate–Shafarevich groups assuming the Birch and Swinnerton-Dyer
Conjecture. By Theorem 1.4, these columns are congruent if and only the corresponding
p-Selmer group is nontrivial. First note that if these two columns are incongruent, then both
the Mordell–Weil rank over Q and the p-part of the Tate–Shafarevich groups are trivial.
However, when these columns are congruent, notice that either the rank is positive or the
Tate–Shafarevich group is nontrivial at p.
D tr2(D) H14(D) Diff14(D) (mod 7) rk(E14(−D)) #Xan(E14(−D))
15 -96256 -30 3 0 1
23 -1746944 -45 0 2 1
39 -165767168 -60 4 0 1
71 -156822906880 -105 4 0 1
79 -669595144192 -75 3 0 1
239 -6190369...040 -225 0 2 1
2671 -1630362...664 -345 0 0 49
Table 7.5. Examples for the curve E14
5The authors would like to thank Drew Sutherland for computing the elliptic curve invariants in Tables 7.5
and 7.6.
O’NAN MOONSHINE AND ARITHMETIC 29
D tr3(D) H15(D) Diff15(D) (mod 5) rk(E15(−D)) #Xan(E15(−D))
8 -188 -6 3 0 1
23 -11456 -18 2 0 1
47 -860032 -30 3 0 1
68 -15834144 -24 0 2 1
83 -96763256 -18 2 0 1
248 -10546706...288 -48 0 2 1
308 -45931281...288 -48 0 2 1
587 -54506997...592 -42 0 0 25
1523 -15706167...792 -42 0 0 25
Table 7.6. Examples for the curve E15
30 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
Appendix A. The Character Table of O’N
Here we give the character table of the O’Nan group O’N over the complex numbers. For
n ∈ N we let ζn := e
2πi
n and define
A :=
1 + 3√
5
2
, B := √
2,
C := −ζ19 − ζ
7
19 − ζ
8
19 − ζ
11
19 − ζ
12
19 − ζ
18
19 ,
D := −ζ
4
19 − ζ
6
19 − ζ
9
19 − ζ
10
19 − ζ
13
19 − ζ
15
19 ,
E := −ζ
2
19 − ζ
3
19 − ζ
5
19 − ζ
14
19 − ζ
16
19 − ζ
17
19 ,
F := i
√
5, G := √
7, H :=
−1 + i
√
31
2
.
We use A, B, &c. to denote images under the obvious Galois involutions. Note that C, D,
and E are in one Galois orbit as well, since
(X − C)(X − D)(X − E) = X
3 − X
2 − 6X + 7.
The character table is reproduced from Gap4 [41].
O’NAN MOONSHINE AND ARITHMETIC 31
1A 2A 3A 4A 4B 5A 6A 7A 7B 8A 8B 10
A 11
A 12
A 14
A 15
A 15
B 16
A 16
B 16
C 16
D 19
A 19
B 19
C 20
A 20
B 28
A 28
B 31
A 31
B
χ1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
χ2 10944 64 9 64 0 -1 1 17 3 0 0 -1 -1 1 1 -1 -1 0 0 0 0 0 0 0 -1 -1 1 1 1 1
χ3 13376 -64 11 64 0 1 -1 -1 -1 0 0 1 0 1 -1 1 1 0 0 0 0 0 0 0 -1 -1 1 1
H
H
χ4 13376 -64 11 64 0 1 -1 -1 -1 0 0 1 0 1 -1 1 1 0 0 0 0 0 0 0 -1 -1 1 1 H H
χ5 25916 -36 -4 20 4 1 0 -5 2 0 0 -1 0 2 -1 1 1 0 0 0 0 0 0 0
F
−
F -1 -1 0 0
χ6 25916 -36 -4 20 4 1 0 -5 2 0 0 -1 0 2 -1 1 1 0 0 0 0 0 0 0
−F F -1 -1 0 0
χ7 26752 128 22 0 0 2 2 -2 -2 0 0 -2 0 0 2 2 2 0 0 0 0 0 0 0 0 0 0 0 -1 -1
χ8 32395 75 -5 35 3 0 3 6 -1 3 -1 0 0 -1 -2 0 0 1 1 -1 -1 0 0 0 0 0 0 0 0 0
χ9 32395 75 -5 35 3 0 3 6 -1 -1 3 0 0 -1 -2 0 0 -1 -1 1 1 0 0 0 0 0 0 0 0 0
χ10 37696 -64 31 -64 0 1 -1 15 1 0 0 1 -1 -1 -1 1 1 0 0 0 0 0 0 0 1 1 -1 -1 0 0
χ11 52668 92 18 20 4 -2 2 -7 0 0 0 2 0 2 1 -2 -2 0 0 0 0 0 0 0 0 0 -1 -1 -1 -1
χ12 58311 71 -9 71 7 1 -1 1 1 -1 -1 1 0 -1 1 1 1 -1 -1 -1 -1 0 0 0 1 1 1 1 0 0
χ13 58311 71 -9 -1 -1 1 -1 1 1 3 -1 1 0 -1 1 1 1 -1 -1 1 1 0 0 0 -1 -1 -1 -1 0 0
χ14 58311 71 -9 -1 -1 1 -1 1 1 -1 3 1 0 -1 1 1 1 1 1 -1 -1 0 0 0 -1 -1 -1 -1 0 0
χ15 58653 -35 9 -35 -3 8 1 0 0 1 1 0 1 1 0 -1 -1 -1 -1 -1 -1 0 0 0 0 0 0 0 1 1
χ16 64790 70 -10 -70 2 0 -2 12 -2 0 0 0 0 2 0 0 0
B
−
B
−B B 0 0 0 0 0 0 0 0 0
χ17 64790 70 -10 -70 2 0 -2 12 -2 0 0 0 0 2 0 0 0
−B B B
−
B 0 0 0 0 0 0 0 0 0
χ18 85064 -56 14 -56 8 -1 -2 0 0 0 0 -1 1 -2 0 -1 -1 0 0 0 0 1 1 1 -1 -1 0 0 0 0
χ19 116963 35 -1 35 3 8 -1 0 0 -1 -1 0 0 -1 0 -1 -1 1 1 1 1 -1 -1 -1 0 0 0 0 0 0
χ20 143374 14 4 126 -2 -1 -4 0 0 2 2 -1 0 0 0 -1 -1 0 0 0 0 0 0 0 1 1 0 0 -1 -1
χ21 169290 90 0 -90 -2 0 0 -5 2 0 0 0 0 0 -1 0 0
B
−B B
−
B 0 0 0 0 0 1 1 -1 -1
χ22 169290 90 0 -90 -2 0 0 5 2 0 0 0 0 0 -1 0 0
−B B
−B B 0 0 0 0 0 1 1 -1 -1
χ23 175616 0 8 0 0 -4 0 0 0 0 0 0 1 0 0
A
A 0 0 0 0 -1 -1 -1 0 0 0 0 1 1
χ24 175616 0 8 0 0 -4 0 0 0 0 0 0 1 0 0 A A 0 0 0 0 -1 -1 -1 0 0 0 0 1 1
χ25 175770 90 0 90 -6 0 0 7 0 2 -2 0 1 0 -1 0 0 0 0 0 0 1 1 1 0 0 -1 -1 0 0
χ26 207360 0 0 0 0 0 0 -8 -1 0 0 0 -1 0 0 0 0 0 0 0 0 C E D 0 0 0 0 1 1
χ27 207360 0 0 0 0 0 0 -8 -1 0 0 0 -1 0 0 0 0 0 0 0 0 D C E 0 0 0 0 1 1
χ28 207360 0 0 0 0 0 0 -8 -1 0 0 0 -1 0 0 0 0 0 0 0 0 E D C 0 0 0 0 1 1
χ29 234080 -160 -10 0 0 0 2 7 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
G
−
G -1 -1
χ30 234080 -160 -10 0 0 0 2 7 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0
−G G -1 -1
Table A.1. Character table of O’N
32 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
Appendix B. Multiplicities of Irreducible Representations in W
We denote by Vj the O’N-module corresponding to the irreducible χj
in Table A.1.
The following table gives the multiplicities of Vj
in the (virtual) modules Wm in Theorem 4.1. Negative multiplicities are printed in bold.
m V1 V2 V3 V4 V5 V6 V7 V8 V9 V10
3 0 0 0 0 0 0 1 0 0 0
4 1 0 0 0 0 0 0 0 0 0
7 0 0 1 1 1 1 -2 0 0 2
8 -2 1 0 0 2 2 0 2 2 1
11 0 18 8 8 28 28 40 48 48 34
12 -1 33 44 44 76 76 88 98 98 122
15 0 406 581 581 1061 1061 1010 1252 1252 1568
16 0 978 1193 1193 2316 2316 2386 2892 2892 3362
19 2 9484 11205 11205 21948 21948 23114 27766 27766 31894
20 5 18951 23161 23161 44930 44930 46322 56156 56156 65271
23 2 144238 177831 177831 343685 343685 352892 428308 428308 499900
24 25 277191 338794 338794 656282 656282 677588 820362 820362 954783
27 212 1795740 2189365 2189365 4245047 4245047 4388491 5310882 5310882 6174470
28 286 3264537 3989983 3989983 7730566 7730566 7979966 9663217 9663217 11244510
31 1562 18513448 22644956 22644956 43863830 43863830 45258570 54815104 54815104 63803360
32 2964 32416998 39620773 39620773 76765848 76765848 79241546 95957290 95957290 111658534
35 15432 165271652 201946677 201946677 391304807 391304807 403986962 489174874 489174874 569165006
36 25645 279985728 342204752 342204752 663020690 663020690 684409504 828775828 828775828 964395212
Table B.1. Multiplicities, part I.
m V11 V12 V13 V14 V15 V16 V17 V18 V19 V20
3 0 0 0 0 0 0 0 0 0 0
4 0 1 0 0 0 0 0 1 0 0
7 0 0 0 0 2 0 0 2 2 2
8 2 2 4 4 3 4 4 2 7 8
11 72 80 80 80 64 88 88 96 144 176
12 164 173 178 178 185 197 197 261 359 444
15 2068 2296 2296 2296 2384 2556 2556 3458 4680 5754
16 4704 5208 5200 5200 5222 5782 5782 7598 10434 12788
19 45058 49802 49802 49802 49804 55314 55314 72214 99604 122014
20 91248 101087 101068 101068 101628 112302 112302 147407 202710 248454
23 696576 771644 771644 771644 777260 857476 857476 1127304 1548902 1898946
24 1333868 1476646 1476680 1476680 1485435 1640744 1640744 2154259 2962056 3630946
27 8633536 9557140 9557140 9557140 9609292 10618702 10618702 13936084 19166220 23493012
28 15710534 17393789 17393848 17393848 17495886 19326474 19326474 25374046 34889374 42767664
31 89122420 98675012 98675012 98675012 99266748 109640000 109640000 143966514 197940198 242639964
32 156007392 172723130 172723024 172723024 173735638 191914504 191914504 251967626 346455812 424687592
35 795291752 880491400 880491400 880491400 885616006 978320518 978320518 1284400160 1766091974 2164876128
36 1347430236 1491796517 1491796318 1491796318 1500546542 1657551544 1657551544 2176231689 2992317414 3668002182
Table B.2. Multiplicities, part II.
O’NAN MOONSHINE AND ARITHMETIC 33
m V21 V22 V23 V24 V25 V26 V27 V28 V29 V30
3 0 0 0 0 0 0 0 0 0 0
4 0 0 0 0 0 0 0 0 0 0
7 2 2 3 3 2 4 4 4 6 6
8 10 10 9 9 10 12 12 12 14 14
11 216 216 214 214 224 252 252 252 270 270
12 521 521 543 543 542 638 638 638 718 718
15 6746 6746 7057 7057 7006 8328 8328 8328 9492 9492
16 15102 15102 15671 15671 15680 18500 18500 18500 20884 20884
19 144268 144268 149402 149402 149782 176414 176414 176414 198703 198703
20 293374 293374 304323 304323 304596 359352 359352 359352 405676 405676
23 2241422 2241422 2326161 2326161 2327256 2746666 2746666 2746666 3102368 3102368
24 4287248 4287248 4447476 4447476 4451367 5251357 5251357 5251357 5927992 5927992
27 27742332 27742332 28775511 28775511 28804106 33976834 33976834 33976834 38348849 38348849
28 50498270 50498270 52385258 52385258 52431245 61854317 61854317 61854317 69824744 69824744
31 286490080 286490080 297207048 297207048 297456630 350929578 350929578 350929578 396169260 396169260
32 501453364 501453364 520191449 520191449 520647692 614220424 614220424 614220424 693367868 693367868
35 2556221884 2556221884 2651707883 2651707883 2654066434 3131025718 3131025718 3131025718 3534425359 3534425359
36 4331022760 4331022760 4492864127 4492864127 4496803456 5304984880 5304984880 5304984880 5988574304 5988574304
Table B.3. Multiplicities, part III.
Appendix C. Congruences
p = 31:
0 ≡ F1A − F31AB (mod 31)
p = 19:
0 ≡ F1A − F19ABC (mod 19)
p = 11:
0 ≡ F1A − F11A (mod 11)
p = 7:
0 ≡ F1A − F7AB (mod 73
)
≡ F2A − F14A (mod 7)
≡ F4AB − F28AB (mod 7)
p = 5:
0 ≡ F1A − F5A (mod 53
)
≡ F2A − F10A (mod 5)
≡ F3A − F15AB (mod 5)
≡ F4AB − F20AB (mod 5)
34 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
p = 3:
0 ≡ F1A − F3A (mod 35
)
≡ F2A − F6A (mod 32
)
≡ F4AB − F12A (mod 32
)
≡ F5A − F15AB (mod 32
)
p = 2:
0 ≡ F1A + 303F2A + 3024F4AB + 4864F8AB + 57344F16ABCD (mod 216)
≡ F2A + 7F4AB + 8F8AB + 112F16ABCD (mod 27
)
≡ F3A + F6A + 6F12A (mod 23
)
≡ F4AB + F8AB + 14F16ABCD (mod 24
)
≡ F5A + F10A + 6F20AB (mod 23
)
≡ F6A + F12A (mod 2)
≡ F7AB + F14AB (mod 23
)
≡ F8AB + 7F16ABCD (mod 23
)
≡ F10A + F20AB (mod 2)
≡ F14A + F28AB (mod 2)
O’NAN MOONSHINE AND ARITHMETIC 35
Appendix D. Traces of Singular Moduli
We give the explicit descriptions of F[g]
in terms of traces of singular moduli and class
numbers as described in Section 5.
F1A = T
(1)
,
F2A = T
(2) + 12H (1) − 12H (2)
,
F3A = T
(3) + 12H (1) − 12H (3)
,
F4AB = T
(4) + 12H (2) − 12H (4)
,
F5A = T
(5) + 6H (1) − 6H (5)
,
F6A = T
(6) − 12H (1) + 8H (2) +
21
2
H (3) −
13
2
H (6)
,
F7AB = T
(7) + 4H (1) − 4H (7)
,
F8AB = T
(8) + 4H (4) − 4H (8)
,
F10A = T
(10) − 6H (1) + +4H (2) +
11
2
H (5) −
7
2
H (10)
,
F11A = T
(11,+) +
12
5
H (1) −
6
5
H (11) −
4
5
G
(11)
,
F12A = T
(12) − 4H (2) + 4H (4) +
5
2
H (6) −
5
2
H (12)
,
F14A = T
(14,+) − 4H (1) +
8
3
H (2) +
15
4
H (7) −
41
24
H (14) +
8
3
G
(14)
,
F15AB = T
(15,+) − 3H (1) +
9
4
H (3) +
5
2
H (5) −
13
8
H (15) +
9
4
G
(15)
,
F16ABCD = T
(16) + 2H (8) − 2H (16)
,
F19ABC = T
(19,+) +
4
3
H (1) −
2
3
H (19) +
4
3
G
(19)
,
F20AB = T
(20,+) − 2H (2) + 2H (4) +
3
2
H (10) −
3
2
H (20)
,
F28AB = T
(28,+) −
4
3
H (2) +
4
3
H (4) +
25
24
H (14) −
25
24
H (28) +
8
3
G
(28)
,
F31AB = T
(31,+) +
4
5
H (1) −
2
5
H (31) +
3
5
G
(31)
.
Here, G
(N) denotes the unique weight 3/2 cusp form for Γ0(4N) in the plus space with
leading coefficient 1 if N < 28, G
(28) is the unique normalized cusp form in S 3
2
(Γ0(28))
hit with the V4-operator, and G
(31) ∈ S
+
3
2
(Γ0(124)) is the unique cusp form in this space
satisfying
G
(31)(τ ) = q
4 +
11
3
q
7 + O(q
8
).
36 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
There is exactly one newform f
(31) in S
+
3
2
(Γ0(124)) up to Galois conjugation and we have
f
(31)(τ ) = q
4 −
1 + √
5
2
q
7 −
1 −
√
5
2
q
8 +
1 + √
5
2
q
16 + O(q
20),
so that we can express g
(31) in terms of this newform as follows,
G
(31)(τ ) = 3 + 5√
5
6
f
(31)(τ ) + 3 − 5
√
5
6
f
(31)σ
(τ ),
where, as in Table 5.2, a superscript σ denotes Galois conjugation.
References
[1] M. Aschbacher, The status of the classification of the finite simple groups, Notices Amer. Math. Soc. 51
(2004), no. 7, 736–740. MR 2072045
[2] A. Agashe, A visible factor of the special L-value, J. Reine Angew. Math. 644 (2010), 159–187.
[3] , Squareness of the special L-values of twists, Int. J. Number Theory 6 (2010), no. 5, 1091–1111.
[4] L. Beneish and H. Larson, Traces of singular values of hauptmoduln, Int. J. Number Theory 11 (2015),
1027–1048.
[5] M. Bhargava and A. Shankar, Ternary cubic forms having bounded invariants and the proof of a positive
proportion of elliptic curves having rank 0, Ann. Math. 181 (2015), no. 2, 587–621.
[6] R. E. Borcherds, Monstrous moonshine and monstrous Lie superalgebras, Invent. Math. 109 (1992), no.
2, 405–444.
[7] , Automorphic forms on Os+2,2(R) and infinite products, Invent. Math. 120, (1995), 161-213.
[8] W. Bosma, J. Cannon, and C. Playoust. The Magma algebra system. I The user language, J. Symbolic
Comput., 24 (1997), no. 3–4, 235–265.
[9] K. Bringmann, A. Folsom, K. Ono, and L. Rolen, Harmonic Maass Forms and Mock Modular Forms:
Theory and Applications, Colloquium publications, Amer. Math. Soc. (2017), to appear.
[10] K. Bringmann and K. Ono, The f(q) mock theta function conjecture and partition ranks, Invent. Math.
165 (2006), 243–266.
[11] , Arithmetic properties of coefficients of half-integral weight harmonic Maass forms, Math. Ann.
337 (2007), 591–612.
[12] , Dyson’s ranks and Maass forms, Ann. Math. 171 (2010), 419–449.
[13] J. H. Bruinier and J. Funke, On two geometric theta lifts, Duke Math. J. 1 (2004), no. 125, 45–90.
[14] , Traces of CM values of modular functions, J. Reine Angew. Math. 594 (2006), 1–33.
[15] J. H. Bruinier and Y. Li, Heegner divisors in generalized Jacobians and traces of singular moduli, Algebra
Number Theory 10 (2016), no. 6, 1277–1300.
[16] J. H. Bruinier and K. Ono, Heegner divisors, L-functions, and harmonic weak Maass forms, Ann. Math.
172 (2010), 2135-2181.
[17] S. H. Carnahan, Generalized Moonshine IV: Monstrous Lie Algebras, preprint, available at https:
//arxiv.org/abs/1208.6254, 2012.
[18] M. C. N. Cheng and J. F. R. Duncan, On Rademacher Sums, the Largest Mathieu Group, and the
Holographic Modularity of Moonshine, Commun. Number Theory Physics 6 (3) (2012), 697–758.
[19] , Rademacher Sums and Rademacher Series, in W. Kohnen (ed.) and R. Weissauer (ed.) Conformal Field Theory, Automorphic Forms and Related Topics: CFT, Heidelberg, September 19-23, 2011,
Springer-Verlag, 2014, 143–182.
[20] , Optimal Mock Jacobi Theta Functions, preprint, available at https://arxiv.org/abs/1605.
04480, 2016.
[21] M. Cheng, J. Duncan, and J. Harvey, Umbral Moonshine, Commun. Number Theory Phys. 8 (2014),
no. 2, 101–242.
[22] , Umbral Moonshine and the Niemeier Lattices, Res. Math. Sci. 1 (2014), Art. 3, 81 pp.
O’NAN MOONSHINE AND ARITHMETIC 37
[23] , Weight One Jacobi Forms and Umbral Moonshine, preprint, 2017.
[24] J. H. Conway and S. P. Norton, Monstrous Moonshine, Bull. London Math. Soc. 11 (1979), 308–339.
[25] J. E. Cremonia, Computing the degree of the modular parameterization of a modular elliptic curve,
Math. Comp. 64 (1995), 1235-1250.
[26] A. Dabholkar, S. Murthy, D. Zagier, Quantum Black Holes, Wall Crossing, and Mock Modular Forms,
to appear in Cambridge Monographs in Mathematical Physics, available at http://arxiv.org/abs/
1208.4074.
[27] W. Duke, Hyperbolic distribution problems and half-integral weight Maass forms, Invent. Math. 92
(1988), 73–90.
[28] W. Duke and R. Schulze-Pillot, Representation of integers by positive ternary quadratic forms and
equidistribution of lattice points on ellipsoids, Invent. Math. 99 (1990), 49–57.
[29] J. F. R. Duncan, Moonshine for Rudvalis’s sporadic group I, arXiv:math/0609449.
[30] J. F. R. Duncan, Moonshine for Rudvalis’s sporadic group II, arXiv:math/0611355.
[31] J. F. R. Duncan and I. B. Frenkel, Rademacher sums, moonshine, and gravity, Commun. Number
Theory Phys. 5 (2011), no. 4, 1–128.
[32] J. F. R. Duncan, M. J. Griffin, and K. Ono, Proof of the Umbral Moonshine Conjecture, Res. Math. Sci.
2 (2015), Art. 26, 47 pp.
[33] J. F. R. Duncan, M. J. Griffin, and K.Ono, Moonshine, Res. Math. Sci. 2 (2015), Art. 11, 57 pp.
[34] T. Eguchi, H. Ooguri, and Y. Tachikawa, Notes on the K3 Surface and the Mathieu Group M24, Experiment. Math. 20 (2011), no. 1, 91–96.
[35] D. Ford, J. McKay, and S. P. Norton, More on replicable functions, Commun. Algebra 22 (1994), no.
13, 5175–5193.
[36] I. Frenkel, J. Lepowsky, and A. Meurman, A natural representation of the Fischer-Griess Monster
with the modular function J as character, Proc. Nat. Acad. Sci. U.S.A. 81 (1984), no. 10, Phys. Sci.,
3256–3260.
[37] , A moonshine module for the Monster, Vertex operators in mathematics and physics (Berkeley,
Calif., 1983), Math. Sci. Res. Inst. Publ., vol. 3, Springer, New York, 1985, pp. 231–273.
[38] , Vertex operator algebras and the Monster, Pure and Applied Mathematics, vol. 134, Academic
Press Inc., Boston, MA, 1988.
[39] T. Gannon, Monstrous moonshine: the first twenty-five years, Bull. London Math. Soc. 38 (2006), no. 1,
1–33.
[40] , Much ado about Mathieu, Adv. Math. 301 (2016), 322–358.
[41] The GAP Group, GAP – Groups, Algorithms, and Programming, Version 4.7.8; 2016, http://www.
gap-system.org.
[42] D. Goldfeld, Conjectures on elliptic curves over quadratic fields, in Num- ber theory, Carbondale 1979
(Proc. Southern Illinois Conf., Southern Illi- nois Univ., Carbondale, Ill., 1979), M. B. Nathanson, ed.,
Lect. Notes in Math. 751, Springer, Berlin, 1979, 108–118.
[43] R. L. Griess Jr., The friendly giant, Invent. Math. 69 (1982), no. 1, 1–102.
[44] M. J. Griffin and M. H. Mertens, A proof of the Thompson Moonshine Conjecture, Res. Math. Sci. 3
(2016), Art. 36, 32 pp.
[45] B. Gross, The classes of singular moduli in the generalized Jacobian, Geometry and arithmetic (Ed. C.
Faber et. al.), European Math. Soc., Zürich (2012), 137–141.
[46] B. Gross, W. Kohnen, and D. Zagier, Heegner Points and Derivatives of L-series. II, Math. Ann. 278
(1987), 497–562.
[47] B. Gross and D. Zagier, Heegner points and derivatives of L-series, Invent. Math. 85 (1986), 225–320.
[48] J. A. Harvey and B. C. Rayhaun, Traces of Singular Moduli and Moonshine for the Thompson Group,
Commun. Number Theory Phys. 10 (2016), no. 1, 23-62.
[49] F. Hirzebruch and D. Zagier, Intersection Numbers of Curves on Hilbert Modular Surfaces and Modular
Forms of Nebentypus, Invent. Math. 36 (1976), 57–113.
[50] Hua L. K., Introduction to Number Theory, Springer-Verlag Berlin Heidelberg New York, 1982.
38 JOHN F. R. DUNCAN, MICHAEL H. MERTENS, AND KEN ONO
[51] H. Iwaniec, Fourier coefficients of modular forms of half-integral weight, Invent. Math. 87 (1987), 385–
401.
[52] H. Iwaniec and E. Kowalski, Analytic Number Theory, Colloquium Publications 53, Amer. Math. Soc.,
Providence, RI., 2004.
[53] W. Kohnen, Fourier Coefficients of Modular Forms of Half-Integral Weight, Math. Ann. 271 (1985),
237–268.
[54] V. Kolyvagin, Finiteness of E(Q) and X(E, Q) for a class of Weil curves, Math. USSR Izv. 32 (1989),
523–541.
[55] The LMFDB Collaboration, The L-functions and Modular Forms Database, http://www.lmfdb.org,
2016, [Online, accessed 31 Jan. 2017].
[56] M. Manickam, B. Ramakrishnan, and T. C. Vasudevan, On Shintani correspondence, Proc. Indian Acad.
Sci. (Math Sci.) 99 (1989), 235–247.
[57] A. Miller and A. Pixton, Arithmetic traces of non-holomorphic modular invariants, Int. J. Number
Theory 6 (2010), 69–87.
[58] S. P. Norton, Generalized Moonshine, Proc. Symp. Pure Math 47 (1987), 208–209.
[59] A. P. Ogg, Automorphismes de courbes modulaires, Séminaire Delange-PisotPoitou (16e année:
1974/75), Théorie des nombres, Fasc. 1, Exp. No. 7, Secrétariat Mathématique, Paris, 1975, p. 8.
[60] M. E. O’Nan, Some evidence for the existence of a new simple group, Proc. London Math. Soc. 32
(1976), 421-479.
[61] K. Ono, Unearthing the visions of a master: harmonic Maass forms and number theory, Current Developments in Mathematics 2008 (2009), 347–454.
[62] L. Queen, Modular functions arising from some finite groups, Math. Comp. 37 (1981), no. 156, 547–580.
[63] H. Rademacher, The Fourier coefficients of the modular invariant J(τ ), Amer. J. Math. 60 (1938),
501–512.
[64] J. Rouse and J. J. Webb, Spaces of modular forms spanned by eta-quotients, Adv. Math. 272 (2015),
200–224.
[65] J.-P. Serre, Proprietés galoisiennes des points d’ordre fini des courbes elliptiques, Invent. Math. 15
(1972), 259–331.
[66] J-P. Serre and H. M. Stark, Modular Forms of Weight 1/2, Modular Functions of One Variable VI (J.-P.
Serre and D. B. Zagier, eds.), Lecture Notes in Mathematics, vol. 627, Springer Berlin Heidelberg, 1977,
27–67.
[67] J. H. Silverman, The arithmetic of elliptic curves, Springer, New York, 2009.
[68] C. Skinner, Multiplicative reduction and the cyclotomic main conjecture for GL2, Pacific J. Math. 283
(2016), no. 1, 171–200.
[69] C. Skinner and E. Urban, The Iwasawa main conjectures for GL2, Invent. Math. 195 (2014), no. 1,
1–277.
[70] J. Sturm, On the congruence of modular forms, Number Theory (New York, 1984-1985), Springer Lect.
Notes. Math. 1240, (1987), Springer, Berlin, 275-280.
[71] J. G. Thompson, Finite groups and modular functions, Bull. London Math. Soc. 11 (1979), no. 3,
347–351.
[72] , Some numerology between the Fischer-Griess Monster and the elliptic modular function, Bull.
London Math. Soc. 11 (1979), no. 3, 352–353.
[73] M. Ueda, The decomposition of the spaces of cusp forms of half-integral weight and trace formula of
Hecke operators, J. Math. Kyoto Univ. 28 (1988), 505–555.
[74] M. Ueda and S. Yamana, On newforms for Kohnen plus spaces, Math. Z. 264 (2010), 1–13.
[75] R. A. Wilson, Is J1 a subgroup of the Monster?, Bull. LMS 18 (1986), 349–350.
[76] D. Zagier, Nombres de classes et formes modulaires de poids 3/2, C. R. Acad. Sci. Paris Sér. A-B 281
(1975), no. 21, Ai, A883–A886.
[77] , Zetafunktionen und quadratische Körper - Eine Einführung in die höhere Zahlentheorie,
Springer-Verlag Berlin Heidelberg New York, 1981.
[78] , Modular parameterizations of elliptic curves, Canadian Math. Bull. 28 (1985), 372-384.
O’NAN MOONSHINE AND ARITHMETIC 39
[79] , Traces of singular moduli, in “Motives, Polylogarithms and Hodge Theory” (Eds. F. Bogomolov,
L. Katzarkov), Lecture Series 3, International Press, Somerville (2002), 209–244.
[80] , Ramanujan’s mock theta functions and their applications [d’après Zwegers and BringmannOno], Séminaire Bourbaki, 60ème année, 2006-2007, no. 986.
[81] S. Zwegers, Mock Theta Functions, Ph.D. thesis, Universiteit Utrecht, 2002.
Department of Mathematics and Computer Science, Emory University, 400 Dowman Drive,
Atlanta, GA 30322
E-mail address: john.duncan@emory.edu
Max-Planck-Institut für Mathematik, Vivatsgasse 7, D-53111 Bonn
E-mail address: mhmertens@mpim-bonn.mpg.de
Department of Mathematics and Computer Science, Emory University, 400 Dowman Drive,
Atlanta, GA 30322
E-mail address: ono@mathcs.emory.edu