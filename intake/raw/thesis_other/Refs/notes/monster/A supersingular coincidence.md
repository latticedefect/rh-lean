The Ramanujan Journal (2022) 59:609–613
https://doi.org/10.1007/s11139-021-00526-4
A supersingular coincidence
G. K. Sankaran1
Received: 11 July 2021 / Accepted: 15 October 2021 / Published online: 20 December 2021
© The Author(s) 2021
Abstract
The 15 primes 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71 are called the supersingular primes: they occur in several contexts in number theory and also, strikingly,
they are the primes that divide the order of the Monster. It is also known that the
moduli space of (1, p)-polarised abelian surfaces is of general type for these primes.
In this note, we explain that apparently coincidental fact by relating it to other numbertheoretic occurences of the supersingular primes.
Keywords Supersingular primes · Abelian surface · Jacobi form · Monster
Mathematics Subject Classification 11F50 · 11F46 · 14K10
1 Introduction
The list of 15 primes
S ={2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}
known as the supersingular primes (https://oeis.org/A002267) appears in several different contexts. Here are five of them.
1. p ∈ S if and only if p divides the order of the Monster sporadic simple group.
2. p ∈ S if and only if g(X0(p)+) = 0, where X0(p)+ = H/Γ0(p)+ is the modular
curve associated with the group Γ0(p)+ < GL(2, Q).
3. p ∈ S if and only if the supersingular values of the j-invariant all lie in Fp.
4. p ∈ S if and only if the space J cusp
2,p of Jacobi cusp forms of weight 2 and index p
is of dimension 0.
5. If p ∈/ S then the moduli space Ap of complex abelian surfaces with a polarisation
of type (1, p) is of general type.
B G. K. Sankaran
G.K.Sankaran@bath.ac.uk
1 Department of Mathematical Sciences, University of Bath, Bath BA2 7AY, UK
123
610 G. K. Sankaran
Of these, (1)–(3) are described in [13], where the equivalence of the conditions
in (2) and (3) is proved. In [13] a prize (a bottle of Jack Daniels) is offered for an
explanation of why the condition in (1) is equivalent to those in (2) and (3): it is still
unclaimed. Monstrous moonshine [2] provides a route from (1) to (2), but not in the
other direction: see [3] for further details and [1] for some recent developments.
This note is primarily about (5). The proof that Ap is of general type for p ∈/ S is
due to Erdenberger [5], and specialists in moduli of abelian surfaces are occasionally
asked to explain the apparent coincidence [11]. In fact the answer consists of a series
of well-known facts, but because they are not all well known to the same people, the
question still recurs. The purpose of this note is to set the answer out clearly.
2 Moduli of abelian surfaces
An abelian surface equipped with a polarisation of type (1, d) (for d ∈ N) may be
thought of as a complex torus C2/Λ, where Λ ⊂ C2 is the subgroup (lattice) generated
by the columns of Ω = (Id ,τ) for
Id :=
10
0 d

,τ =

τ1 τ2
τ2 τ3

∈ H2 ={τ = t
τ ∈ M2×2(C) | Im τ> 0}.
The paramodular group
Γd =

γ ∈ GL(4, Q) | t
γ
 0 Id
−Id 0

γ =
 0 Id
−Id 0

acts on the Siegel upper half-plane H2 by fractional linear transformations

AB
CD
: τ −→ (Aτ + B)(Cτ + D)
−1.
This group action is properly discontinuous and the quotient Ad := H2/Γd is a coarse
moduli space for (1, d)-polarised abelian varieties. It is a quasi-projective variety, and
one may ask for its Kodaira dimension, or more precisely, for the Kodaira dimension
κ(Yd ) of a desingularisation Yd of a projective compactification A¯
d . For more on this
and related spaces, see [12].
In practice one expects that Ad is of general type, i.e. κ(Yd ) = 3, except for
some small values of d. Very loosely, this is because k-fold differential forms on
Yd correspond to suitable modular forms of weight 3k for Γd , and these become
abundant as d grows at least for k sufficiently divisible. However, not every modular
form of weight 3k will do: obstructions come from the boundary A¯
d \ Ad and from
the branching of H2 → Ad .
The obstructions at the boundary may be overcome by using the low-weight cusp
form trick [7]: if we can find a cusp form f2 of weight 2 for Γd then we may consider
modular forms f of weight 3k of the form f = f k
2 fk , where fk is a modular form
123
A supersingular coincidence 611
of weight k. These are also abundant, if d and k are large enough, and because they
vanish to high order at the boundary, the associated differential forms extend.
The branching behaviour has to be analysed separately, and it depends on the
factorisation of d. For that reason much work in this direction has concentrated, for
simplicity, on the case d = p prime. The case d = p2 has some simplifying features
and was treated in [8,14].
By this method, it was shown in [15] that Ap is of general type for p > 173.
Because of the inefficient compactification used there, the effective constraint on p
came from the branching, so all that was necessary was to verify that a weight 2 cusp
form exists for all p > 173. Such a form may be obtained by lifting a Jacobi cusp form
of weight 2 and index p according to Gritsenko ([7, Theorem 3], [6]). The dimension
of the space of Jacobi cusp forms is computed in [4,17] and in this case it takes the
form [7,15]
dim J cusp
2,p = 
p
j=1
1 + j
6

− δ6(j) −
 j 2
4p

,
where δ6(j) = 1 if 6| j and 0 otherwise. This is positive for all p > 173.
Erdenberger [5] found a better compactification and was able to reduce the condition
imposed by the branching from p > 173 to p ≥ 37, so that the existence of the Jacobi
form becomes the effective constraint. Then, it is easy to compute from the formula
above that p ∈ S exactly when no Jacobi cusp form of weight 2 and index p exists,
i.e. when the condition in (4) holds.
It is not necessarily to be expected that Ap is of general type exactly when p ∈/ S .
The method of proof of [5] fails for p ∈ S , as we shall see, and it is known that
Ad is unirational (so in particular not of general type) for some small values of d,
including all primes p ≤ 11: see [9]. However, if p ≥ 13, nothing currently excludes
the possibility that Ap is of general type.
On the other hand, the possibility that Ap is unirational, other than in the known
cases p ≤ 11, is excluded. Gritsenko [6] showed that Ad has non-negative Kodaira
dimension, so is not uniruled, for all d ≥ 13, prime or not, except possibly for d = 14,
15, 16, 18, 20, 24, 30, 36. Of these, the cases d = 14, 16, 18, 20 have since been
settled in [10] (such Ad are in fact unirational) and only for d = 15, 24, 30, 36 is
nothing known about the Kodaira dimension of Ad .
3 Modular forms
Since we have now established a connection between (4) and (5), to achieve a moderately satisfactory explanation of the apparently coincidental appearance of S in (5)
we should show, without direct computation, that the conditions in (2) and (4) are
equivalent. (A fully satisfactory explanation would also involve (1): this we are not
able to give.) This is well known among specialists in Jacobi forms, and follows easily
from a small part of [17].
123
612 G. K. Sankaran
It is shown in [17] that the space Jk,d of Jacobi forms of weight k and index d is
isomorphic (even as a Hecke module) to a certain subspace M−
2k−2(d) of the space
M2k−2(d) of modular forms of weight 2k − 2 for Γ0(d). This subspace is defined by
M−
2k−2(d) = M−
2k−2(d) ∩ M2k−2(d), where M−
2k−2(d) is the space of weight 2k − 2
modular forms for Γ0(d) that satisfy an extra condition on the behaviour under the
Fricke involution w: τ → −1
dτ , namely
f
−1
dτ

= (−1)
kdk−1τ 2k−2 f (τ ).
In our case (k = 2 and d = p) this is equivalent to saying that f is a modular form of
weight 2 for the group Γ0(p)+ < GL(2, Q) generated by Γ0(p) and w =
 01
−d 0

.
See, for example, the definition of automorphic form in [16, Chapter 2]. So if there is
a weight 2, index p Jacobi form, then Γ0(p)+ has a weight 2 modular form.
Conversely, inspecting the definition of M in [17] we find that there are no other
conditions for p prime: simply M2k−2(p) = M2k−2(p). This can be seen at once,
for instance, from [17, Eq. (4), p. 116], since M2(1) ⊂ M2(1) = 0. In other words,
the space of Jacobi forms in this case is isomorphic exactly to the space of weight 2
modular forms for Γ0(p)+. Moreover, the isomorphism respects cusp forms: see [17,
Theorem 5].
We remark that for k = 2 and p square-free (in particular for p prime) there are
no Eisenstein series, so the condition (3) is equivalent to the same statement but with
J cusp
2,p replaced by J2,p.
However, Ogg [13] shows that the modular curve X0(p)+ corresponding to Γ0(p)+
is of genus 0 precisely for p ∈ S , i.e. he shows (2). One can compute the dimension
of the space of weight 2 forms from the formulae given in [16, Theorem 2.23]: it is
g + m − 1, where g is the genus of X0(p)+ and m is the number of cusps. Because
p is prime, the curve X0(p) has two cusps, which are interchanged by the Fricke
involution; so m = 1, and so the space of modular forms for Γ0(p)+ has dimension
g (i.e. they are all cusp forms, as one should also expect from the remark above). So
for p ∈ S , there can be no weight 2, index p Jacobi forms; so we definitely cannot
prove that Ap is of general type result by the methods of [5,15] for any p ∈ S .
Open Access This article is licensed under a Creative Commons Attribution 4.0 International License, which
permits use, sharing, adaptation, distribution and reproduction in any medium or format, as long as you give
appropriate credit to the original author(s) and the source, provide a link to the Creative Commons licence,
and indicate if changes were made. The images or other third party material in this article are included
in the article’s Creative Commons licence, unless indicated otherwise in a credit line to the material. If
material is not included in the article’s Creative Commons licence and your intended use is not permitted
by statutory regulation or exceeds the permitted use, you will need to obtain permission directly from the
copyright holder. To view a copy of this licence, visit http://creativecommons.org/licenses/by/4.0/.
123
A supersingular coincidence 613
References
1. Aricheta, V.M.: Supersingular elliptic curves and moonshine. SIGMA Symmetry Integr. Geom. Methods Appl. 15, 17 (2019)
2. Borcherds, R.E.: Monstrous moonshine and monstrous Lie superalgebras. Invent. Math. 109, 405–444
(1992)
3. Duncan, J.F.R., Ono, K.: The Jack Daniels problem. J. Number Theory 161, 230–239 (2016)
4. Eichler, M., Zagier, D.: The Theory of Jacobi Forms. Progress in Mathematics, vol. 55. Birkhäuser
Boston, Inc., Boston (1985)
5. Erdenberger, C.: The Kodaira dimension of certain moduli spaces of Abelian surfaces. Math. Nachr.
274–275, 32–39 (2004)
6. Gritsenko, V.: Irrationality of the moduli spaces of polarized Abelian surfaces. Int. Math. Res. Not. 6,
235–243 (1994)
7. Gritsenko, V.: Irrationality of the moduli spaces of polarized abelian surfaces. Abelian varieties (Egloffstein, 1993), 63–84, de Gruyter, Berlin (1995)
8. Gritsenko, V., Sankaran, G.K.: Moduli of Abelian surfaces with a (1, p2) polarisation. Izv. Ross. Akad.
Nauk. Ser. Mat. 66, 19–26 (1997)
9. Gross, M., Popescu, S.: The moduli space of(1, 11)-polarized Abelian surfaces is unirational. Compos.
Math. 126, 1–23 (2001)
10. Gross, M., Popescu, S.: Calabi-Yau three-folds and moduli of abelian surfaces II. Trans. Am. Math.
Soc. 363, 3573–3599 (2011)
11. He, Y.-H., McKay, J.: Sporadic and exceptional. arXiv:1505.06742, (2015)
12. Hulek, K., Kahn, C., Weintraub, S.: Moduli Spaces of Abelian Surfaces: Compactification, Degenerations, and Theta Functions. Expositions in Mathematics, vol. 12. de Gruyter, Berlin (1993)
13. Ogg, A.: Automorphismes de courbes modulaires. Séminaire Delange-Pisot Poitou (16e année:
1974/75), Théorie des nombres, Fasc. 1, Exp. No. 7, 8 pp. Secrétariat Mathématique, Paris (1975)
14. O’Grady, K.: On the Kodaira dimension of moduli spaces of Abelian surfaces. Compos. Math. 72,
121–163 (1989)
15. Sankaran, G.K.: Moduli of polarised Abelian surfaces. Math. Nachr. 188, 321–340 (1997)
16. Shimura, G.: Introduction to the arithmetic theory of automorphic functions. Kanô Memorial Lectures,
No. 1. Publications of the Mathematical Society of Japan 11. Iwanami Shoten, Publishers, Tokyo;
Princeton University Press, Princeton, N.J. (1971)
17. Skoruppa, N., Zagier, D.: Jacobi forms and a certain space of modular forms. Invent. Math. 94, 113–146
(1988)
Publisher’s Note Springer Nature remains neutral with regard to jurisdictional claims in published maps
and institutional affiliations.
123