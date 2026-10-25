Skip to main content
 
Texts
 
Video
 
Audio
 
Software
 
Images
Sign up for free
Log in
About Blog Events Projects Help Donate  Contact Jobs Volunteer
Full text of "On Borcherds products associated with lattices of prime discriminant"
See other formats
ON BORCHERDS PRODUCTS ASSOCIATED WITH LATTICES OF 

PRIME DISCRIMINANT 



JAN HENDRIK BRUINIER AND MICHAEL BUNDSCHUH 
Dedicated to the memory of Robert A. Rankin 



1. Introduction 

Let (V, q) be a real quadratic space and L G V an even lattice with dual L'. In the 
description of the theta lifting from elliptic modular forms on SL2(M) to modular forms for 
the orthogonal group of L it is often convenient to work with vector valued modular forms 
for the full group SL2(Z) rather than with scalar valued modular forms for congruence 
subgroups. In particular, such vector valued modular forms occur naturally in the theory 
of automorphic products due to Borcherds |Bolj . Their transformation behavior under 
SL2(Z) is dictated by the Weil representation associated with the discriminant group L'/L. 

However, there is no smooth structure theory for vector valued modular forms. For 
instance, they do not form a weight-graded algebra, and there is no natural action of the 
full Hecke algebra and the Galois group over Q. 

In the present note, we consider the special case that the discriminant group has odd 
prime order p. This implies that the lattice has even dimension. We show that the relevant 
spaces of vector valued modular forms can be described using scalar valued modular forms 
for the group Tq{p), whose Fourier expansion is supported on either the squares or the 
non-squares modulo p (see Theorem 1^1). In the proof we use some basic properties of the 
Weil representation and an idea due to Krieg, who considered the special case that L is 
given by the ring of integers in an imaginary quadratic field [KrJ. Related results for certain 
lattices of odd dimension were obtained earlier by Eichler, Zagier and Skoruppa (cf. \EZ\ 
chapter 5, |Skj ) . 

If the signature of L is (2, n) one obtains a very explicit description of the Borcherds lift- 
ing: It maps scalar valued modular forms of weight l — n/2 as above which are holomorphic 
except for a pole at the cusp oo to meromorphic modular forms for the orthogonal group 
attached to L. Furthermore, using the Serre-duality result of |Bc)2| one gets an existence 
criterion for Borcherds products involving a similar space of cusp forms of weight 1 + n/2 
for Tq{p) (see Theorem El). In section El we present these ideas in the special 0(2,2)-case 
of Hilbert modular surfaces of prime discriminant (Theorem |H1). Since we feel that this 
case is of particular interest and since there are no explicit examples in the literature so 
far (to the best of our knowledge), we work out some Borcherds products in detail. In 

Date: May 29, 2001, revision: December 3, 2001. 
1991 Mathematics Subject Classification. 11F41. 

The first author thanks the Number Theory Foundation for their generous support. 



2 



JAN H. BRUINIER AND M. BUNDSCHUH 



the computation of the Weyl vectors we need to apply a resuh of |Br2j . For instance, 
we construct the product of theta-series for Q(v^) considered by Gundlach in |Guj as a 
Borcherds product. 

2. Vector valued modular forms 

We begin by fixing some notation. We denote by L an even lattice of signature (6^, 6~) 
equipped with a non-degenerate quadratic form q[x) = ^{x,x). We write L' for the dual 
lattice, m = + for the dimension, and put r = b^ — b~ . 

Throughout we assume that the discriminant group L'/L has prime order p > 3. This 
implies that m and r are even. If S denotes the Gram matrix of L, then it is well known 
that (— 1)™/^ det(S') = {—ly^'^p is a discriminant and therefore congruent to 1 modulo 4. 
Thus p determines r modulo 4. 

The following argument shows that p modulo 4 together with the type of the quadratic 
form on L'/L induced by q determine r modulo 8: Let Xp(') = (p) denote the Dirichlet 
character given by the Legendre symbol and define 

{1, p = 1 (mod 4), 
p = 3 (mod 4). 

On L'/L = ¥p the quadratic form is equivalent to q{x) = ax'^/p, where a G Fp \ {0} is 
either a square or a non-square, i.e. the type of q is determined by e = Xp{c()- We use 
Milgrams formula for the general Gauss sum 

(1) Yl ^(^(^)) = vW^e(r/8), 

-yeL'/L 

where e(r) = e^""'^ as usual. The left hand side is equal to the standard Gauss sum 
Sa'(p) e(aa;^/p) = Xp{'^)^py/P- Inserting this into ((T)) we find that eSp = e(r/8). We obtain 
the following table for r modulo 8: 



p (mod 4) 


1 


3 


e = +1 





2 


e = -1 


4 


6 



Let T = (o i) and S = (i'q) denote the standard generators of SL2(Z), and write 
(e^)^gL//L for the standard basis of the group algebra C[L' / L]. Recall that there is a 
unitary representation p = pi oi SL2(Z) on C[L'/L] given by 



7' 



p{T)z^ = e(g(7))e, 
^^•^^^^ = ^T77^ 2^ e{-{-f,6))cs. 

V l^/^l 5eL'/L 



ON BORCHERDS PRODUCTS 



This is essentially the Weil representation corresponding to the quadratic module {L' /L, q). 
For further properties of p we refer to |Shl IBoH IBrll lUdj . The negative identity matrix 
acts as p{—E)t^ = (— l)'^/^e_-y. 

Let k E Z. Similarly as in |Bolj and |Brlj we denote by Ak,p the space of nearly holomor- 



phic modular forms for SL2(Z,) of weight k with representation p. These are C[L'/L]-valued 
holomorphic functions F{t) = J2-yeL'/L upper complex half-plane H satis- 

fying the usual transformation law and having a Fourier expansion 



F{^)= 2^ 2^ a(7,n)e(nr)c^. 



Thus F may have a pole at the cusp oo. The subspace of holomorphic modular forms 
(resp. cusp forms) is denoted by A4k,p (resp. Sk^p). 

The transformation behavior under —E implies that the components of F satisfy 



F, 



F_^, k = r/2 (mod 2), 
k^r/2 (mod 2). 

For the purposes of this paper we have to assume that k = r/2 (mod 2). 

3. Scalar valued modular forms 

We normalize the usual weight k Petersson slash operator on functions / : H ^ C by 

(/ UM)(r) = (det M)'=/2^cr + ci)-V(Mr) 

for M = ( " ^) G GL^(M). We will often omit the subscript k if it is clear from the context. 

We write Ak{p,Xp) for the space of nearly holomorphic modular forms of weight k for 
the group To{p) with character Xp- These are holomorphic functions on H which satisfy 
the transformation law / \k M = Xp{d)f ^ill (cd) ^ ^o{p) and are meromorphic at 
the cusps. The subspace of holomorphic modular forms (resp. cusp forms) is denoted by 
Mk{p,Xp) (resp. Sk{p,Xp))- Moreover, for e G {±1} we define the subspaces 



\ f = Xl^^'^)^" ^ Mp,Xp 



Xp) = < / = V a(ra)g" G Ak{p, Xp); a(^) = if Xp{n) 



Here q = e^'^*^ as usual. A classical Lemma due to Hecke (cf. |Ugg Lemma 6, p. 32) implies 
that 

^k{p, Xp) = ^tiP, Xp) © ^fc (P, Xp)- 
If / = Snez'^(^)'?" ^ ^kiP^Xp): then the Fourier polynomial 

^a(n)g" 

n<0 

is called the principal part of /. Finally, we define the spaces M^{p,Xp) and Sl{p,Xp) 
analogously. 



JAN H. BRUINIER AND M. BUNDSCHUH 



Let F G Ak,p and write = 0(7, for its components. It is well known that the 
restriction of p to ^o{p) acts on eo by multiplication with the character x(^) = Xp{d) for 
M = (erf) (see |Shj . |Odj ). Therefore the component Fq belongs to Ak{p,Xp)- Since the 
Fricke involution 



-1 
p 



acts on Ak{p,Xp)y the function Fq \ Wp is also contained in Ak{p,Xp)- By means of the 
operator Vp = ( q ° ) it can be rewritten as follows: 



Wp = Fo\S\Vp 



E ^7 1 Vp 



-reL'/L 

(2) = r^/^pi^-')/2 Y: F,{pr). 

We get the following Lemma. 

Lemma 1. The assignment F f , where 

f = '^p''~'"'Fo \Wp = \Y. ^.(P-)' 

defines an injective homomorphism Ak,p — > Al{p,Xp)- Here e = Xp(q^) given by the 
quadratic form on L'/L. The function f has the Fourier expansion 



2 

pq[^l)=n (p) 

Conversely, for given / = ^ Ak{p,Xp) we define a function H G ^fc,p as 

follows. The C[LYL]-valued function eo(/ | Wp) can be viewed as a nearly holomorphic 
modular form with representation p for the group Tq{p). Thus the induced function 

H= E {p{M)-hQ)f\Wp\M 

Mgro(p)\SL2(Z) 

belongs to ^fc,p- We now compute its Fourier expansion. A system of representatives for 
ro(p)\ SL2(Z) is given by 

I J), 5T^=(J forj = 0,...,p-L 



ON BORCHERDS PRODUCTS 5 

Therefore 

H = eo/ I W, + Y. {P(STT'^O) f I ("J Zl) 
j (p) ^ ^ 

= eo/ I W, + (-1) V'/' E {prnW^o) fir/p + j/p) 

j(p) 

V ^ -yeL'/L j (p) 

Using the assumption k = r/2 (mod 2) and inserting the Fourier expansion of /, we find 

■y£L'/L neZ j (p) 

76L'/L ngZ 

n=pg(7) (p) 

We obtain the following Proposition. 

Proposition 2. Le^ / = X]n'^(^)^" ^ Xp)- Then the function 

(3) ^= E e,F, = ^^/y/'-'/' E (p(M)-ieo) / I IVp I M. 

7eL7L A/Gro(p)\SL2(Z) 

belongs to Ak,p- The components have the Fourier expansion 

(4) ^0 = E + f'Y"'^"f I W^p, 

riGZ 
n=0 (p) 

(5) F,= J2 <n)e{nT/p) (7^0). 

raGZ 
n=pg(7) (p) 

If / G Xp), then the Fourier expansion of Fq can be simplified, avoiding the term 

/ I Wp (i.e. the Fourier expansion of / at the cusp 0). To this end, similarly as in jKrj, we 
first characterize y4^(p, Xp) using the Hecke operator Up defined by 



Observe that 



nez 

n=0 (p) 



for / as above. So our normalization of Up is slightly different than as usual. 



6 JAN H. BRUINIER AND M. BUNDSCHUH 

Lemma 3. Let f = J2ne:Z'^i^)l" ^ Xp) and e G {±1}- Then f belongs to Al{p,Xp), 
if and only if 

(6) f\Up = eep^f\Wp. 

Proof. The function h = f \ Up \ Wp is contained in Ak{p, Xp) & is equivalent to 

h = ee^^/p f. 

We have 

^ = J2f I (o I (p ) 

where the summation in ^p^, runs through all primitive residues modulo p. For a given 
j E Z that is coprime to p let b,d E Z such that jd — pb = 1. Then ^) G To{p) and 




= f\Wp\Vp + 5^a(n)g" ^ Xp(c^)e(-nci/p). 

riGZ d (p)* 

If we insert the value of the latter Gauss sum, we obtain 

(8) h = f\Wp\ \4> + £^v^5^Xp(n)a(r^)g^ 

ragZ 

From this identity the assertion can be deduced. For the implication we additionally 
have to use the fact that a nearly holomorphic modular form g E Ak{p,Xp) with Fourier 
coefficients c(n) vanishes identically, if c(n) = for all n coprime to p { |Ogg| Lemma 6). □ 

An alternative proof of this lemma can be obtained by considering the vector valued 
function F attached to / via Proposition [21 One has to insert and © into the formula 
(j21) for Fq I Wp and carefully compare Fourier expansions on both sides. 

Corollary 4. Let f be a holomorphic function on H that has the transformation behavior 
and the Fourier expansion of an element of Al{p,Xp) ■ Suppose that f is meromorphic (or 
holomorphic or vanishes, respectively) at the cusp oo. Then it is also meromorphic (or 
holomorphic or vanishes, respectively) at the cusp ~ WpOO. 



ON BORCHERDS PRODUCTS 7 

Theorem 5. Let f = J2n 0'{f^)(f' ^ ^kiVi Xv) ^^^'^ define F by ^ as before. Then F G Ak,p 
and the components F^ have the Fourier expansion 

(9) Fo = 2 J2 a{n)e{nT/p), 

n=0 (p) 

(10) F^= Yl <n)e{nT/p) (7^0). 

n=pq{-y) (p) 

The map f ^ F and the map described in Lemma Q] are inverse isomorphisms between 
^Up^Xp) andAk,p- 

Proof. According to Proposition |21 we only have to prove Q. It suffices to show that 

f\Up = z'-/'^f\Wp. 

But this immediately follows from Lemma El and the fact that i'^^'^ = eSp. □ 

From now on we assume that < 0. For an integer n we define 

2, if n = (mod p), 



;il) s{n) 



1, if n ^ (mod p). 



Moreover, we put 5 = Xp(~l)e- The next theorem gives a criterion for the existence of 
nearly holomorphic modular forms in v4|(p, Xp) with prescribed principal part. We need to 
consider the space of modular forms M^{p, Xp) of dual weight k = 2 — k > 2. Recall that 
there are the 2 Eisenstein series 

2 °° 

(12) G.= l + ^l^-^^5:d«-X,(%". 

V ) Apj 

oo 

(13) i7, = 5^^t/'^-^XpWt/)g" 

n=l d\n 

in M,^{p,Xp) (cf. |Hej Werke p. 818), the former corresponding to the cusp oo, the latter 
corresponding to the cusp 0. The linear combination 

(14) Ei = l + J2 B{n)q- = 1 + Yl E ^'^"^ M^) + SXpin/d)) 

n>l ^ '^P' n>l d\n 

belongs to M^{p, Xp)- The space M^{p, Xp) can be decomposed as a direct sum 

Miip,Xp) = CEi®Siip,Xp)- 

Theorem 6. There exists a nearly holomorphic modular form f G Al{p, Xp) with prescribed 
principal part X]n<o'^(^)^" (where a{n) = if Xpi^^) = if and only if 



n<0 



8 



JAN H. BRUINIER AND M. BUNDSCHUH 



for every cusp form g = J2m>o^i^)l"^ ^iiPyXp)- The constant term a(0) of f is given 
by the coefficients of the Eisenstein series E^: 

«(0) = -^$^s(n)aHS(-n). 

n<0 

Proof. Beside L we consider the lattice L(— 1), which is given by L as a Z-module but 
equipped with the quadratic form —(?(■)• The type of this quadratic form on L'/L is 
obviously determined by the sign 6 = Observe that the representation Pl(-i) 

attached to L{—1) is equal to the dual representation p = pi of pi- Thus, by Theorem El 
we find that the space A4k,p of vector valued modular forms of weight k with representation 
p can be identified with M^{p, Xp)- 

On the other hand we already know that Ak,p can be identified with Al{p, Xp)- 
According to Borcherds' duality theorem (Theorem 4.1 in |Bo2j . see also |Brlj chapter 
1.3), the obstructions to finding modular forms in Ak,p with prescribed principal part are 
given by modular forms in A4k,p- If we work out all identifications explicitly, we obtain 
the stated result. □ 

If one wants to use Theorems El and IHl in the context of Borcherds' theory of automorphic 
products, then the following two propositions will also be important (see section HJ. Notice 
that from the outset analogous results are not available for the corresponding spaces of 
vector valued modular forms (see [ Bo2] p. 227). 

For f = Yl (i{n)q^ G Ak{p, Xp) and a Galois automorphism a G Gal(C/Q) we define the 
cr-conjugate of / by 

r = 5^a'^(n)g". 

Here a'^{n) denotes the conjugate of a{n). It is well known that the spaces M^{p,x), 
where x denotes a quadratic character, have a basis consisting of modular forms with 
integral rational coefficients (cf. |DIj Corollary 12.3.8, Proposition 12.3.11). This implies 
that r e Ak{p,Xp)- 

Proposition 7. The space M^{p,Xp) has a basis of modular forms with integral rational 
coefficients. 

Proof. It is easily seen that M^{p, Xp) has a basis of modular forms with coefficients in the 
ring of integers of a fixed number field K. The assertion follows from the fact that the 
Galois group of K/Q acts on {p, Xp). □ 

Proposition 8. Let f = ^ a{n)q^ G v4^(p, Xp) o.iT'd suppose that a{n) G Q forn < 0. Then 
all coefficients a{n) are rational and have bounded denominator (i.e. there is a positive 
integer c such that cf has coefficients in li). 

Proof. Let o G Gal(C/Q). Then h = f — lies in Al{p,Xp)- The assumption on the 
coefficients a{n) with n < implies that h is holomorphic at the cusp oo. By Corollary 01 
it is also holomorphic at the cusp and therefore contained in M^{p,Xp)- Since A; < 0, it 
has to vanish identically. 



ON BORCHERDS PRODUCTS 



9 



Varying o", we find that / is invariant under Gal(C/Q) and therefore has rational co- 
efficients. Since the product /A^ of / with a large power of the delta function A = 
gnn>i(-'- ~ is contained in Mk+i2N(yP,Xp): it has coefficients with bounded denomi- 
nator. Hence / itself has coefficients with bounded denominator. □ 

4. BORCHERDS PRODUCTS ON HiLBERT MODULAR SURFACES 

The results of the previous section can be used to obtain a very smooth and explicit 
formulation of the Borcherds lifting (Theorem 13.3 in |Bolj . and |Bo2j ) for lattices of odd 
prime determinant and signature (2,6~). To simplify the presentation and notation we 
only illustrate this in the special 0(2, 2)-case of Hilbert modular surfaces. 

Let p = 1 (mod 4) be an odd prime and K = Q{^/p) the real quadratic field of discrim- 
inant p. Let O be the ring of integers and d = (i/p) the different in K. We write x ^-^ x' 
for the conjugation, N(x) = xx' for the norm in K, and tr(x) = x + x' for the trace in K. 

Then L = © (9, with the quadratic form q{a, b, A) = N(A) — ab for (a, b, A) G L, is an 
even lattice of signature (2,2). The dual lattice is L' = 1? ® c)^^ and the quadratic form 
on L' jL = ¥p represents the squares, i.e. e = 

By Theorem |S1 the space Ao,p of modular forms with representation p of weight k = 
is isomorphic to A^{p,Xp), and the space A^2,p of holomorphic modular forms with dual 
representation p of weight k = 2 is isomorphic to M2{p, Xp)- 

The Hilbert modular group Tk = SL2(C) acts on the product of two upper half planes 
in the usual way. We use {zi, Z2) as a standard variable on EI x HI and write (yi, 7/2) for its 
imaginary part. Recall that for every positive integer m the subset 

y {(zi, Z2) EUx M; aziZ2 + Xzi + \'z2 + 6 = 0} 

(a,6,A)GL' 
a6-N(A)=m/p 

defines a Fi^-invariant algebraic divisor T(m) on EI x H, the Hirzebruch-Zagier divisor 
of discriminant m. It is the inverse image of an algebraic divisor on the quotient = 
(H X M)/rK, which will also be denoted by T{m). Here we understand that all irreducible 
components of T{m) are assigned the multiplicity 1. This divisor is non-zero if Xpi^^) 7^ ~1 
and is compact if m is not the norm of an ideal in O. 
The subset 

S{m)= U {(zi,Z2)GHxH; Ayi + AV2 = 0} 

-N(A)=m/p 

of EI X EI is a union of hyperplanes of real codimension 1. It is invariant under the stabilizer 
of the cusp 00. For a subset C HI x HI and A G 0"^ we write {W, A) > 0, if Xyi + A'?/2 > 
for all (zi, Z2) G W. 

For basic facts on Hilbert modular forms we refer to [Fr], |Gej . It is well known that 
Hilbert modular forms on EI x EI for the group F;^ can be identified with modular forms for 
the orthogonal group of the lattice L. (In this identification the Hirzebruch-Zagier divisor 
T{m) essentially corresponds to the Heegner divisor y-m^-y in the terminology of Borcherds 



10 



JAN H. BRUINIER AND M. BUNDSCHUH 



Using Theorem Proposition and the above identifications, we may restate Theorem 
13.3 in |Bolj as follows: 

Theorem 9. Let f = Ylnez^i^)^"^ ^ ^oiP^Xp) ^'^^ assume that s{n)a{n) G Z for all 
n <0 (where s{n) is defined by HI I]) )- Then there is a meromorphic function '^{zi,Z2) on 
HI X EI with the following properties: 

1. ^ is a meromorphic modular form for T k with some unitary character of finite order. 
The weight of^ is equal to the constant coefficient a(0) of f . It can also he computed using 
Theorem [3 

2. The divisor of ^ is determined by the principal part of f . It equals 

s{n)a{n)T{—n). 

n<0 

3. Let W gM. xM. be a Weyl chamber attached to f , i.e. a connected component of 

HxH- y S{-n)] 

n<0 
a(n)7^0 

and put N = min{n; a{n) ^ 0}. The function \E' has the Borcherds product expansion 
^{z,,z,)=e{pwz,+p'^z,) n {l-e{vz, + v'z,)f^^'''^''^P^'''\ 

Here pw and p'^ are algebraic numbers in K that can be computed explicitly. The product 
converges normally for all {zi,Z2) with yiy2 > \N\/p outside the set of poles. 

4. There exists a positive integer c such that ^^'^ has integral rational Fourier coefficients 
with greatest common divisor 1. 

Note that automorphic products for are constructed in a different way in |Br2j . There 
the exponents are given by the coefficients of nearly holomorphic Poincare series of weight 
2. Using non-holomorphic Poincare series of weight as in |Brlj . these coefficients could 
be related to the coefficients of nearly holomorphic modular forms of weight 0. But this 
requires a considerable amount of work. An important point of the above formulation of 
Borcherds' theorem is that we also get the last assertion on the integrality properties of 
the Fourier coefficients of the lifting. This will be vital for some arithmetic applications. 

For the computation of the Weyl vector {pw,p'w) cannot apply the result of |Bolj 
(Theorem 10.4), since the lattice O is not isotropic. However, we may use the formula 
given in |Br2j p. 72 or |Brlj chapter 2.3. Let W be as in the theorem. It turns out that 
Pw, Pw are the uniquely determined numbers in K such that 

(15) pwyi + p'wy2 = ^s{n)a{n) ^ min(|A?/i|, |A'?/2|) 

n<0 Aeo-i 
A>0 
N(A)=n/p 

for all {zi, Z2) € W. Let eo > 1 be the fundamental unit of K. It has norm —1, because K 
has prime discriminant. For every negative integer n with a{n) 7^ there are only finitely 



ON BORCHERDS PRODUCTS 



11 



many X Ed ^ such that A > 0, N(A) = n/p, and 

Ayi + A'?/2 < 0, elXyi + e'^X'vi > 0, 
for all {zi, Z2) G W . Denote the set of these A by R{W^ n). By Dirichlets unit theorem we 



have 



min(|Ayi|,|A'i/2|)= E^o'^^^i-^^ 

Aeo-i X&R{W,n) \n>0 

\>0 
N(A)=n/p 




\eR(W,n) 



six A' 



fcQ i 



(16) =^ 5^ Mi/i + e'oA'y^). 

Inserting this into we obtain a formula for pvK and p'j;^/. In particular we find that 
these numbers are conjugate and contained in (tr£o)~^f~^- 

Finally, we remark that by Theorems 8 and 9 of |Br2j any meromorphic modular form 
for Tk, whose divisor is a linear combination of Hirzebruch-Zagier divisors, is given by a 
Borcherds product as in the above theorem. 

By a classical result of Hecke |Hej . the dimension of the space S2{p,Xp) (where p = 1 
(mod 4) is a prime) is equal to 2 [^^] • It is easily seen that the dimension of the obstruction 
space S'^(j9, Xp) is half the dimension of S2{p, Xp)- Hence, S'^(p, Xp) = if and only if p = 5, 
13, or 17. Let us assume that p is one of these primes. Then by Theorem IHl any Fourier 
polynomial can be realized as the principal part of a nearly holomorphic modular form in 
(p, Xp)- If m is a positive integer with Xp{^) ~1) write 

fm= Y ^rn{n)q'^ 

n>— m 

for the unique element of Aq(p, Xp), whose principal part is equal to s(m)~^g~'". The 
Borcherds lift of fm is a holomorphic modular form for Tk of weight am(0) = —B{m)/2, 
where B{m) is the m-th coefficient of the Eisenstein series E2 G M2{p,Xp)- The divisor 
of equals T{m). The functions fm can be easily constructed. We now indicate this in 
the case p = 5. 

The normalized Eisenstein series of weight 2 for ro(5) with trivial character is given by 

€2 = 1 + 6 Y^a{n) - 5a{n/5))q'', 

n>l 

where a{n) = J2d\n ^ denotes the sum of divisors of n. The Eisenstein series G2 and H2 
for ro(5) defined by (fT^ and (fT^ can be expressed in terms of the eta function rj = 
?^^^^nn>i (!-?") as follows: 

G2{t) = r/(r)Vr^(5r), //^(r) = vM'/r^ir). 



12 



JAN H. BRUINIER AND M. BUNDSCHUH 



In particular these Eisenstein series do not vanish on H. Thus ^21^2 ^ ^o(p?Xp) has a 
first order pole at oo and is holomorphic on EI and at the cusp 0. This implies that it 
equals j\. Similarly it can be seen that 



The function /s can be constructed as the product ^£'^(r) J(5r), where J(r) is the unique 
modular form of weight —2 for SL2(Z) that is holomorphic on EI and whose Fourier expan- 
sion starts with + 0(1). Now the other functions /m can be obtained inductively by 
multiplying the above functions with powers of j(5r) and subtracting suitable multiples 
of the jra' with smaller index vn! . Here j = q^^ + 744 + 196884g + . . . denotes the usual 
j-function. One finds that the first are: 

= g-i + 5 + 11 g - 54 + 55 + 44 - 395 + 340 + 296 q"^ - 1836 + . . . , 

= g-4 + 15 _ 216 g + 4959 g^ + 22040 g^ - 90984 g^ + 409944 g^ + 1388520 g^° + . . . , 

/g = 1 g-5 + 15 + 275 g + 27550 g^ + 43893 g^ + 255300 g^ + 4173825 g^ + . . . , 

/g = g-6 + 10 + 264 g - 136476 g^ + 306360 g^ + 616220 g® - 35408776 g^ + . . . , 

/g = g-9 + 35 - 3555 g + 922374 g^ + 7512885 g^ - 531 13164 g^ + 953960075 g^ + . . . , 

/lo = i g-io + 10 + 3400 g + 3471300 g^ + 9614200 g^ + 91620925 g^ + 5391558200 g^ + . . . . 

Since the divisor of the function \E'i is equal to T(l), it has to be equal to a multiple of 
the classical Hilbert modular form 6 constructed by Gundlach in [(juj as a product of 10 
theta functions. Because \E'i has integral coprime Fourier coefficients, and B has integral 
Fourier coefficients with greatest common divisor 64, we find \E'i = ^0. Let W be the 
Weyl chamber attached to f\ that contains the point (— ieo)? where = |(1 + ^/5) 
denotes the fundamental unit of Q(v^)- Since the set of A G c)~^ with norm —1/5 is given 
by {ieg'^/v^; n G Z}, we obtain that 



If the divisor T{m) on Xk is compact, then S'(m) is empty and EI x EI is the only Weyl 
chamber for fm- Thus 



U = G^/H^ifl + IO8/1) - 9/3 + 1128/1. 



R{W,-l) = {llVh]. 
According to (fTHI) we have pw = So/\f^- Thus \I'i has the product expansion 




(18) 



References 



[Bol 



R. E. Borcherds, Automorphic forms with singularities on Grassmannians, Invent. Math. 132 
(1998), 491-562. 



ON BORCHERDS PRODUCTS 



13 



[Bo2] R. E. Borcherds, The Gross-Kohnen-Zagier theorem in higher dimensions, Duke Math. J. 97 
(1999), 219-233. 

[Brl] J. H. Bruinier, Borcherds products on 0(2, ^) and Chern classes of Heegner divisors, Habihta- 
tionsschrift, Universitat Heidelberg (2000), http://www.mathi.uni-heidelberg.de/~bruimer/ 

[Br2] J. H. Bruinier, Borcherds products and Chern classes of Hirzebruch-Zagier divisors. Invent, math. 
138 (1999), 51-83. 

[DI] F. Diamond and J. Im, Modular forms and modular curves, Canadian Mathematical Society 

Conference Proceedings 17 (1995), 39-133. 
[EZ] M. Eichler and D. Zagier, The Theory of Jacobi Forms, Progress in Math. 55 (1985), Birkhauser. 
[Fr] E. Freitag, Hilbert Modular Forms, Springer- Verlag (1990). 
[Ge] G. van der Geer, Hilbert Modular Surfaces, Springer Verlag (1988). 

[Gu] K.-B. Gundlach, Die Bestimmung der Funktionen zur Hilbertschen Modulgruppe des Zahlkorpers 

Q(\/5), Math. Annalen 152 (1963), 226-256. 
[He] E. Hecke, Analytische Arithmetik der positiv definiten quadratischen Formen, Kgl. Danske Vid. 

Selskab. Math. fys. Med. XIII 12 (1940). Werke, 789-918. 
[Kr] A. Krieg, The Maass spaces on the Hermitean half-space of degree 2, Math. Ann. 289 (1991), 

663-681. 

Gruppen SL2(Zp), insbesondere SL2(Z2). I. Teil, Comment Math. Helvetici 51 (1976), 465-489. 
[Od] T. Oda, On Modular Forms Associated with Indefinite Quadratic Forms of Signature (2, n — 2), 

Math. Ann. 231 (1977), 97-144. 
[Ogg] A. Ogg, Survey of modular functions of one variable. In: Modular functions of one variable I, 

Lecture Notes in Mathematics 320 (1973), 1-36, Springer- Verlag. 
[Sh] T. Shintani, On construction of holomorphic cusp forms of half integral weight, Nagoya Math. 

J. 58 (1975), 83-126. 

[Sk] A'^. Skoruppa, Uber den Zusammenhang zwischen Jacobiformcn und Modulformen halbganzen 
Gewichts, Bonner Mathematische Schriften 159 (1985), Universitat Bonn. 

University of Wisconsin-Madison, Department of Mathematics, Van Vleck Hall, 480 
Lincoln Drive, Madison, WI 53706-1388, USA 
E-mail address: bruinier@math.wisc.edu 

Mathematisches Institut, Universtitat Heidelberg, Im Neuenheimer Feld 288, D-69120 
Heidelberg, Germany 

E-mail address: bundschu@mathi.uni-heidelberg.de 


