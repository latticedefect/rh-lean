# String theory, _N_ = 4 SYM and Riemann hypothesis Masazumi Honda[1][∗] , Takuya Yoda[2][†] 

1 _Center for Gravitational Physics, Yukawa Institute for Theoretical Physics Kyoto University, Sakyo-ku, Kyoto 606-8502, Japan_ 

2 _Department of Physics, Kyoto University, Sakyo-ku, Kyoto 606-8502, Japan_ 

April 2022 

## **Abstract** 

We discuss new relations among string theory, four-dimensional _N_ = 4 supersymmetric Yang-Mills theory (SYM) and the Riemann hypothesis. It is known that the Riemann hypothesis is equivalent to an inequality for the sum of divisors function _σ_ ( _n_ ). Based on previous results in literature, we focus on the fact that _σ_ ( _n_ ) appears in a problem of counting supersymmetric states in the _N_ = 4 SYM with _SU_ (3) gauge group: the Schur limit of the superconformal index plays a role of a generating function of _σ_ ( _n_ ). Then assuming the Riemann hypothesis gives bounds on information on the 1 _/_ 8-BPS states in the _N_ = 4 SYM. The AdS/CFT correspondence further connects the Riemann hypothesis to the type IIB superstring theory on _AdS_ 5 _×S_[5] . In particular, the Riemann hypothesis implies a miraculous cancellation among Kaluza-Klein modes of the supergravity multiplet and D3-branes wrapping supersymmetric cycles in the string theory. We also discuss possibilities to gain new insights on the Riemann hypothesis from the physics side. 

> ∗masazumi.honda(at)yukawa.kyoto-u.ac.jp 

> †t.yoda(at)gauge.scphys.kyoto-u.ac.jp 

YITP-22-30, KUNS2920 

## **1 Introduction** 

The Riemann hypothesis is the conjecture that the Riemann zeta function _ζ_ ( _s_ ) has nontrivial zeroes only along the line Re( _s_ ) = 1 _/_ 2, where the trivial zeroes are at _s_ = _−_ 2 _n_ with _n ∈_ Z+. This is an important problem especially in number theory as the zeroes of the zeta function have significant information on prime number distribution, and indeed one of the millennium prize problems by Clay Mathematics Institute. While this is originally a purely mathematical problem, its physical realization – since the Hilbert-P´olya conjecture [1,2] – has been discussed in various problems of physics (see e.g. review [3–5]), including quantum mechanics, statistical mechanics, random matrix theory and string theory [6–10]. In this paper, we point out new relations among the Riemann hypothesis, string theory and gauge theory. 

There are various equivalent statements of the Riemann hypothesis. Here we focus on one of them [11] in terms of the sum of divisors function _σ_ ( _n_ ) : 

**==> picture [265 x 25] intentionally omitted <==**

where[�] _d|n_[stands][for][the][sum][over][the][integers] _[d]_[which][divide] _[n]_[.][It][was][proven][in][[11]][that][the][Riemann] hypothesis is equivalent to the following inequality[1] (c.f. fig. 1) [11]: 

**==> picture [320 x 12] intentionally omitted <==**

where the equality holds only for _n_ = 1 and _Hn_ is the harmonic number defined by 

**==> picture [264 x 29] intentionally omitted <==**

In this paper we discuss implications of the inequality (1.2) to physics: gauge theory and string theory. We start with pointing out that there is a physical quantity in the four-dimensional _N_ = 4 supersymmetric Yang-Mills theory (SYM) which takes a form of a generating function of the sum of divisors function _σ_ ( _n_ ) according to previous results in the literature [13–16]. The quantity is a supersymmetric (SUSY) index called the Schur index in the _N_ = 4 SYM with gauge group _SU_ (3). The Schur index is a special limit of a four-dimensional superconformal index and counts the difference between the numbers of bosonic and fermionic SUSY states annnihilated by two Poincare supercharges: 

**==> picture [313 x 19] intentionally omitted <==**

where _F_ is fermion number, _E_ is energy and _R_ is an _R_ -charge. The Schur index of the _SU_ (3) _N_ = 4 SYM is known to take the following form [13–17] 

**==> picture [297 x 29] intentionally omitted <==**

which is the generating function of _σ_ ( _n_ ). Therefore _σ_ ( _n_ ) corresponds to the difference between the numbers of bosonic and fermionic 1 _/_ 8-BPS states with the quantum number _E − R_ = _n −_ 1. This enables us to rephrase the Riemann hypothesis in the language of the _N_ = 4 SYM. In particular the Riemann hypothesis claims bounds on information on the 1 _/_ 8-BPS states in the _SU_ (3) _N_ = 4 SYM. Furthermore the AdS/CFT correspondence [18] gives an interpretation of the Schur index from the dual string theory [19] and then leads us to relations between the Riemann hypothesis and string theory. We argue that the Riemann hypothesis implies a huge cancellation among Kaluza-Klein modes of the supergravity multiplet and D3-branes wrapping supersymmetric cycles in the type IIB superstring theory on _AdS_ 5 _× S_[5] . We also discuss possibilities to gain some insights on the Riemann hypothesis from the physics side. 

This paper is organized as follows. In sec. 2, we discuss the Schur index of the _N_ = 4 SYM and its relation to the Riemann hypothesis. In sec. 3, we discuss its interpretations from the string theory via the AdS/CFT correspondence. Sec. 4 is devoted to discussions. 

> 1This inequality was derived from the Robin’s inequality [12]: _σ_ ( _n_ ) _≤ eγ n_ log log _n_ for _n ≥_ 5041 with the Euler constant _γ_ . 

1 

**==> picture [222 x 132] intentionally omitted <==**

**----- Start of picture text -----**<br>
300<br>250 ●<br>●<br>● ●<br>200 ●<br>● ●<br>● ● ● ●<br>150 ● ● ● ● ●<br>● ● ● ● ● ●● ● [●] ●●● ● ● ●<br>10050 ●●●● [●] ●●●●● [●] ●●●●●●●●●●● [●] ●●●●●●●●●●●●● ●●●●● ● ●●● ●● [●] ● ● ● ● ● ● ● ● ● ●<br>+● [++][●●] [+][●●][++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++++][●●●●●●] n<br>20 40 60 80 100<br>**----- End of picture text -----**<br>


Figure 1: A comparison of _σ_ ( _n_ ) (blue circle) and _Hn_ + _e[H][n]_ log _Hn_ (red plus) in (1.2) up to _n_ = 100. 

## **2** _N_ = 4 **SYM and Riemann hypothesis** 

In this paper we study a SUSY index called the Schur index which is a limit of a four-dimensional superconformal index. In general, SUSY indices can be defined through partition functions of SUSY theories on manifolds including _S_[1] . The most elementary one is the Witten index [20] of SUSY quantum mechanics given by 

**==> picture [286 x 13] intentionally omitted <==**

where the trace is over the entire Hilbert space, _β_ is a radius of _S_[1] and _F_ is the fermion number operator. While it apparently depends on _β_ , it is known that there are typically the same numbers of bosonic and fermionic non-SUSY states, which always have non-zero energies, and only SUSY states with zero energy give net contributions to the Witten index: 

**==> picture [285 x 14] intentionally omitted <==**

where the trace is now over the SUSY states. Therefore the Witten index is independent of _β_ and gives a difference between the numbers of bosonic and fermionic SUSY states. More generally one can consider a refinement by chemical potentials of global symmetries which can be both internal symmetries and isometries of space, and generic SUSY index is schematically represented as 

**==> picture [327 x 31] intentionally omitted <==**

where _Qi_ ’s are the conserved charges of global symmetries commuting with a part of supercharges. Expanding this leads us to 

**==> picture [350 x 25] intentionally omitted <==**

where _d_ B/F( _{Qi}_ ) denotes the number of bosonic/fermionic SUSY states with the quantum numbers _{Qi}_ . One advantage to study SUSY index is that it is SUSY invariant and can be often computed exactly. Therefore SUSY index has been used to explore strong coupling behavior of SUSY theories. 

Superconformal index is a Witten index [20] of a radially quantized SUSY theory (i.e. on R _× S[d][−]_[1] ) refined by chemical potentials of global symmetries. It is also related to counting of SUSY operators via the state/operator correspondence in conformal field theory as R _× S[d][−]_[1] is conformally flat[2] . In the case of 4d 

> 2Strictly speaking, superconformal index can be defined even for non-conformal theory and the state/operator correspondence holds only for the superconformal cases. 

2 

_N_ = 2 SUSY theory, the superconformal index is defined as[3] 

**==> picture [346 x 19] intentionally omitted <==**

where ( _j_ 1 _, j_ 2) is the Cartan part of the _S_[3] isometry _SO_ (4) _≃ SU_ (2) _× SU_ (2), _R_ is the Cartan part of _SU_ (2) _R_ and _r_ is the _U_ (1) _r_ charge. The trace is over the SUSY states annihilated by one Poincare supercharge with 

**==> picture [284 x 11] intentionally omitted <==**

Then the Schur index is defined as the following limit of the superconformal index[4] 

**==> picture [285 x 11] intentionally omitted <==**

which amounts to counting the SUSY states annihilated by two Poincare supercharges with 

**==> picture [283 x 11] intentionally omitted <==**

in addition to (2.6). The trace representation of the Schur index is[5] 

**==> picture [381 x 19] intentionally omitted <==**

From now on, we focus on the four-dimensional _N_ = 4 supersymmetric Yang-Mills theory which is the low energy worldvolume theory of D3-branes in the type IIB string theory. The _N_ = 4 SYM consists of an _N_ = 2 vector multiplet and one adjoint hypermultiplet in 4d _N_ = 2 language. It is known that the superconformal index of any _N_ = 1 Lagrangian theory has a finite dimensional integral representation with dimensions rank( _G_ ) [24–29], which is physically an integration over gauge holonomy along _S_[1] . For the case of the Schur index in the _N_ = 4 SYM with gauge group _G_ , it is given by 

**==> picture [413 x 36] intentionally omitted <==**

where _|W_ ( _G_ ) _|_ denotes the rank of the Weyl group of _G_ and 

**==> picture [331 x 29] intentionally omitted <==**

There are various works which wrote down a closed form of the Schur index of the _N_ = 4 SYM for various gauge groups [13–17]. Here we are particularly interested in the _G_ = _SU_ (3) case: 

**==> picture [298 x 23] intentionally omitted <==**

where _E_ 2( _q_ ) is the Eisenstein series _E_ 2 _k_ ( _q_ ) with _k_ = 1 defined by 

**==> picture [365 x 29] intentionally omitted <==**

> 3This representation is associated with certain supercharge in the notation of [21] (up to rescaling of the fugacities). In 4d _N_ = 1 language, it is written as 

_I_ SCI = TrSUSY�( _−_ 1) _[F] p[j]_[1][+] _[j]_[2][+][1] 2 _[r][N]_[ =1] _q[−][j]_[1][+] _[j]_[2][+] 2[1] _[r][N]_[ =1] _v_ 23 _[r][N]_[ =1] _[−]_[3] _[R]_[�] _,_ 

> where _v_ = ( _pq_ )[2] _[/]_[3] _t[−]_[1] . 

> 4More precisely, minimally we need _q_ = _t_ . Although _p_ can be arbitrary for this case, the index is known to be independent of _p_ . 

> 5It has been conjectured [22] that the Schur index can be also computed from BPS spectrum on Coulomb branch captured by the wall-crossing formula in [23]. 

3 

The Eisenstein series is also known to have the following representation 

**==> picture [342 x 29] intentionally omitted <==**

Plugging this into (2.12), we find 

**==> picture [124 x 29] intentionally omitted <==**

Thus the Schur index of the _SU_ (3) _N_ = 4 SYM is the generating function of the sum of divisors function _σ_ ( _n_ ). The sum of divisors function _σ_ ( _n_ ) directly corresponds to the difference between the numbers of bosonic and fermionic 1 _/_ 8-BPS states with the quantum number _E − R_ = _n −_ 1. Therefore the Riemann hypothesis (1.2) is physically rephrased as follows: the difference of the numbers of the bosonic and fermionic 1 _/_ 8-BPS states with _E − R_ = _n −_ 1 in the _SU_ (3) _N_ = 4 SYM is less than or equal to _Hn_ + _e[H][n]_ log _Hn_ . 

## **3 String theory and Riemann hypothesis** 

The AdS/CFT correspondence tells us that the _SU_ ( _N_ ) _N_ = 4 SYM is dual to the type IIB superstring theory on _AdS_ 5 _× S_[5] [18]. A natural question is whether the relation between the _N_ = 4 SYM and the Riemann hypothesis can be translated to the string theory language. Here we provide such a relation based on a recent proposal on an interpretation of the Schur index of the _N_ = 4 SYM from the gravity side for finite _N_ [19] (see also [30–32]). 

Before that, let us recall the dictionary of the AdS/CFT correspondence [18]. The plank length _ℓp_ and the string length _ℓs_ in the unit of the AdS radius _R_ are related to _N_ and the ’t Hooft coupling _λ_ by 

**==> picture [300 x 22] intentionally omitted <==**

In the large _N_ -limit and strong ’t Hooft coupling limit, the _N_ = 4 SYM should be approximated by the type IIB supergravity on _AdS_ 5 _× S_[5] . Correspondingly, it is known that the superconformal index of the _N_ = 4 SYM in the large- _N_ limit[6] is described by Kaluza-Klein (KK) modes of the supergravity multiplet [24]. When _N_ is finite, the dictionary tells us that quantum gravity effect becomes important. In particular, rewriting the dictionary in terms of the D3-brane tension _T_ D3 as 

**==> picture [261 x 22] intentionally omitted <==**

it is clear that the D3-branes have finite tensions for finite _N_ and physical quantities likely get effects of extended D3-branes. 

The proposal in [19] manifests the above intuitions for the Schur index. The authors [19] first decomposed the Schur index of the _U_ ( _N_ ) _N_ = 4 SYM as 

**==> picture [311 x 28] intentionally omitted <==**

where _I_ KK( _q_ ) is the Schur index for the _U_ ( _∞_ ) case, equivalent to the contribution from the KK modes[7] : 

**==> picture [310 x 28] intentionally omitted <==**

> 6The ’t Hooft coupling is irrelevant in this discussion since the superconformal index is insensitive to _λ_ . 

> 7In terms of plethystic exponential, it is written as _I_ KK( _q_ ) = Pexp � 12 _−qq[−]_ 1 _−q_[2] _q_[2] �. 

4 

The second factor _In[BDF]_ ( _q_ ; _N_ ), based on the exact computation in [14], is given by 

**==> picture [357 x 28] intentionally omitted <==**

The proposal in [19] is about an interpretation of the object _In[BDF]_ ( _q_ ; _N_ ) from the string theory side: it comes from contributions from D3-branes wrapping SUSY cycles. Concretely, there are 1 _/_ 8-BPS brane configurations on the string theory side [33] which are given by the intersection of a holomorphic surface _h_ ( _X, Y, Z_ ) = 0 and _S_[5] = _{_ ( _X, Y, Z_ ) _||X|_[2] + _|Y |_[2] + _|Z|_[2] = 1 _}_ [34]. Then the authors in [19] proposed 

**==> picture [307 x 29] intentionally omitted <==**

where _I_ ( _n_ 1 _,n_ 2) denotes the contribution from _n_ 1 D3-branes wrapped on _X_ = 0 and _n_ 2 D3-branes wrapped on _Y_ = 0 (see [19] for details). To get the result for the _SU_ ( _N_ ) case, we can simply use the following relation 

**==> picture [320 x 28] intentionally omitted <==**

Then we find the Schur index for the _SU_ ( _N_ ) case as 

**==> picture [336 x 31] intentionally omitted <==**

Note that the first factor is the same as the generating function for the number of _M_ -colored partitions[8] with _M_ = 3: 

**==> picture [291 x 31] intentionally omitted <==**

where _Y[⃗]_ denotes the set of _M_ Young diagrams of _U_ ( _M_ ) and _|Y[⃗] |_ is the total number of boxes of _Y[⃗]_ . To see a relation to the Riemann hypothesis, let us go back to the _SU_ (3) case: 

**==> picture [393 x 65] intentionally omitted <==**

Compared with the expression (1.5), the RHS in (3.10) must generate the sum of divisors function _σ_ ( _n_ ) and the Riemann hypothesis claims that it is bounded by _Hn_ + _e[H][n]_ log _Hn_ , which is asymptotically _O_ ( _n_ log log _n_ ) for large _n_ . This implies that we have a kind of miraculous cancellations between the first and second factors in (3.10): the first factor generates factorially growing coefficients with positive definite sign while the second one gives _O_ ( _n_[3] ) coefficients with alternate signs. Let us explicitly demonstrate it. The first factor in (3.10) is expanded as 

**==> picture [446 x 45] intentionally omitted <==**

> 8It may be interesting to note that this factor is formally the same as the Nekrasov instanton partition function [35] of _U_ ( _M_ ) _N_ = 2 _[∗]_ theory with vanishing equivariant mass [36, 37] although the parameter _q_ here is not apparently related to complex gauge coupling. 

5 

while the second factor is expanded as 

**==> picture [366 x 29] intentionally omitted <==**

Multiplying the two factors, we find 

**==> picture [410 x 29] intentionally omitted <==**

whose coefficients are indeed the sum of divisors function _σ_ ( _n_ ). The cancellations may imply that there is a more appropriate string language which describes the net contributions to the Schur index more directly. This might be something like bound states of the KK modes and the wrapping D3-branes. 

## **4 Discussions** 

In this paper we have pointed out the new relations among the _N_ = 4 SYM, string theory and Riemann hypothesis. We started with noting the fact that the Schur index of the _SU_ (3) _N_ = 4 SYM is the generating function of the sum of divisors function _σ_ ( _n_ ) [13–17], which appears in the statement (1.2) equivalent to the Riemann hypothesis. In this identification, _σ_ ( _n_ ) corresponds to the difference between the numbers of bosonic and fermionic 1 _/_ 8-BPS states with the quantum number _E − R_ = _n −_ 1, and the Riemann hypothesis claims the upper bound on that. Then the AdS/CFT correspondence allows us to interpret it from the viewpoint of the string theory. According to the proposal in [19], the Schur index has contributions from the KK modes of the supergravity multiplet and wrapping D3-branes, and their complicated combinations give the sum of divisors function after the miraculous cancellations. 

An immediate question is whether it is just a coincidence or there is a deep physical origin. One might also ask why the _SU_ (3) _N_ = 4 SYM is “selected”. At least the structure discussed in this paper does not seem unique for the _SU_ (3) _N_ = 4 SYM because there is another theory called _D_[ˆ] 4( _SU_ (3)) _N_ = 2 superconformal theory which has the same Schur index as the _SU_ (3) _N_ = 4 SYM after the rescaling _q → q_[2] [15]. Regardless of these questions, it would be extremely interesting if one can give some implications on the Riemann hypothesis from the physics side. One possible scenario would be that some constraints by physical requirements could (un)support the Riemann hypothesis. For example, while unitarity bound would be too obvious, we could consider constraints by quasi-modularity [16,38], information theoretic inequalities [39,40] and/or something else for the Schur index. 

It may be also useful to look at the Schur index from different viewpoints. In this paper we have discussed the Schur index from the viewpoint of SUSY states counting. It is also known that the superconformal index is proportional to a SUSY partition function on a space with a topology of _S_[1] _× S_[3] : 

**==> picture [286 x 12] intentionally omitted <==**

where _E_ SUSY is so-called supersymmetric Casimir energy [41]. Then the AdS/CFT correspondence tells us that this is dual to the partition function of the type IIB superstring theory on _AdS_ 5 _× S_[5] . It might be helpful to interpret the relation to the Riemann hypothesis from this viewpoint. 

The Schur index of the _N_ = 4 SYM is also known to correspond to physical quantities in other theories. First, it is known that the Schur index of the _SU_ ( _N_ ) _N_ = 4 SYM corresponds to the partition function of the 2d _SU_ ( _N_ ) _q_ -deformed Yang-Mills theory on torus in the zero area limit [21,42] in a similar spirit to the AGT relation [43]. Because the _q_ -deformed YM appears also in a problem of counting BPS black holes in type II superstring on a local Calabi-Yau threefold [44], this gives another connection between the string theory and Riemann hypothesis. Second, it is also expected that the Schur index of the _N_ = 4 SYM with gauge group _G_ corresponds to a torus partition function of a chiral algebra called an _N_ = 4 super- _W_ algebra 

6 

with rank( _G_ ) generators [45]. Because there is also an argument which derives a chiral algebra structure from the SUSY localization on _AdS_ 5 [46], it may also imply a new relation between the string theory and Riemann hypothesis. These viewpoints may give some insights on the Riemann hypothesis. 

There may be also a connection to black hole microstate counting as the superconformal index is known to account for SUSY black hole entropy on the string theory side [47–50] similar to the spirit of the seminal work by Strominger-Vafa [51]. Although the Schur index itself does not seem to capture the black hole entropy due to cancellations, the Macdonald index, which counts the same sector as the Schur index but with a refinement, has a limit to reproduce the black hole entropy [47]. To explore such a connection, it may be useful to consider the “Cardy limit” [52–54]. A connection between the black hole and the Riemann hypothesis might be expected also by noting the two intuitions that black holes are related to chaos (see e.g. [55,56]) and chaos is related to the Riemann hypothesis (see e.g. [3–5]). 

In this paper we have focused on connections between string theory and the Riemann hypothesis for the Riemann zeta function. It would be illuminating to explore connections for other types of zeta functions. For example, while we have focused on the _SU_ (3) case of the _N_ = 4 SYM, the Schur indices for other gauge groups may be related to more general zeta functions. One possible hint may be the fact that there appear Macmahon’s generalized sum of divisors function [57] and more general Eisenstein series for _SU_ ( _N_ ) case [15,16]. 

## **Acknowledgment** 

This work was inspired by an April Fool’s joke tweet made by T. Y. in 2021 while this work itself is not a joke. M. H. would like to than So Matsuura for some conversations. M. H. is supported by MEXT Q-LEAP, JST PRESTO Grant Number JPMJPR2117 and JSPS Grant-in-Aid for Transformative Research Areas (A) JP21H05190. T. Y. is supported by Sasakawa Scientific Research Grant from The Japan Science Society, and by JST SPRING Grant Number JPMJSP2110. 

## **References** 

- [1] A. Odlyzko, “Correspondence about the origins of the Hilbert-Polya Conjecture.” `http://www.dtc.umn.edu/~odlyzko/polya/` . 

- [2] H.L.Montgomery, “The pair correlation of zeros of the zeta function,” _Proc. Sympos. Pure Math._ **24** (1973) 181. 

- [3] D. Schumayer and D. A. W. Hutchinson, “Physics of the Riemann Hypothesis,” _Rev. Mod. Phys._ **83** (2011) 307–330, `arXiv:1101.3116 [math-ph]` . 

- [4] M. Wolf, “Will a physicist prove the Riemann hypothesis?,” _Rept. Prog. Phys._ **83** no. 3, (2020) 036001, `arXiv:1410.1214 [math-ph]` . 

- [5] M. R. Watkins, “number theory and physics archive.” `http://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/physics.htm` . 

- [6] Y.-H. He, V. Jejjala, and D. Minic, “On the Physics of the Riemann Zeros,” _J. Phys. Conf. Ser._ **462** no. 1, (2013) 012036, `arXiv:1004.1172 [hep-th]` . 

- [7] Y.-H. He, V. Jejjala, and D. Minic, “From Veneziano to Riemann: A String Theory Statement of the Riemann Hypothesis,” _Int. J. Mod. Phys. A_ **31** no. 36, (2016) 1650201, `arXiv:1501.01975 [hep-th]` . 

- [8] S. L. Cacciatori and M. Cardella, “Equidistribution Rates, Closed String Amplitudes, and the Riemann Hypothesis,” _JHEP_ **12** (2010) 025, `arXiv:1007.3717 [hep-th]` . 

7 

- [9] C. Angelantonj, M. Cardella, S. Elitzur, and E. Rabinovici, “Vacuum stability, string density of states and the Riemann zeta function,” _JHEP_ **02** (2011) 024, `arXiv:1012.5091 [hep-th]` . 

- [10] S. L. Cacciatori and M. A. Cardella, “Uniformization, Unipotent Flows and the Riemann Hypothesis,” `arXiv:1102.1201 [math.NT]` . 

- [11] J. C. Lagarias, “An elementary problem equivalent to the riemann hypothesis,” _The American Mathematical Monthly_ **109** no. 6, (2002) 534–543. 

- [12] G. Robin, “Grandes valeurs de la fonction somme des diviseurs et hypothese de riemann,” _J. Math. Pures Appl._ **63** (1984) 187–213. 

- [13] J. Bourdier, N. Drukker, and J. Felix, “The exact Schur index of _N_ = 4 SYM,” _JHEP_ **11** (2015) 210, `arXiv:1507.08659 [hep-th]` . 

- [14] J. Bourdier, N. Drukker, and J. Felix, “The _N_ = 2 Schur index from free fermions,” _JHEP_ **01** (2016) 167, `arXiv:1510.07041 [hep-th]` . 

- [15] M. J. Kang, C. Lawrie, and J. Song, “Infinitely many 4D N=2 SCFTs with a=c and beyond,” _Phys. Rev. D_ **104** no. 10, (2021) 105005, `arXiv:2106.12579 [hep-th]` . 

- [16] C. Beem, S. S. Razamat, and P. Singh, “Schur Indices of Class _S_ and Quasimodular Forms,” `arXiv:2112.10715 [hep-th]` . 

- [17] Y. Pan and W. Peelaers, “The exact Schur index in closed form,” `arXiv:2112.09705 [hep-th]` . 

- [18] J. M. Maldacena, “The Large N limit of superconformal field theories and supergravity,” _Int. J. Theor. Phys._ **38** (1999) 1113–1133, `arXiv:hep-th/9711200 [hep-th]` . [Adv. Theor. Math. Phys.2,231(1998)]. 

- [19] R. Arai, S. Fujiwara, Y. Imamura, and T. Mori, “Schur index of the _N_ = 4 _U_ ( _N_ ) supersymmetric Yang-Mills theory via the AdS/CFT correspondence,” _Phys. Rev. D_ **101** no. 8, (2020) 086017, `arXiv:2001.11667 [hep-th]` . 

- [20] E. Witten, “Constraints on Supersymmetry Breaking,” _Nucl. Phys._ **B202** (1982) 253. 

- [21] A. Gadde, L. Rastelli, S. S. Razamat, and W. Yan, “Gauge Theories and Macdonald Polynomials,” _Commun. Math. Phys._ **319** (2013) 147–193, `arXiv:1110.3740 [hep-th]` . 

- [22] C. Cordova and S.-H. Shao, “Schur Indices, BPS Particles, and Argyres-Douglas Theories,” _JHEP_ **01** (2016) 040, `arXiv:1506.00265 [hep-th]` . 

- [23] M. Kontsevich and Y. Soibelman, “Stability structures, motivic Donaldson-Thomas invariants and cluster transformations,” `arXiv:0811.2435 [math.AG]` . 

- [24] J. Kinney, J. M. Maldacena, S. Minwalla, and S. Raju, “An Index for 4 dimensional super conformal theories,” _Commun.Math.Phys._ **275** (2007) 209–254, `arXiv:hep-th/0510251 [hep-th]` . 

- [25] C. Romelsberger, “Counting chiral primaries in N = 1, d=4 superconformal field theories,” _Nucl. Phys._ **B747** (2006) 329–353, `arXiv:hep-th/0510060 [hep-th]` . 

- [26] F. A. Dolan and H. Osborn, “Applications of the Superconformal Index for Protected Operators and q-Hypergeometric Identities to N=1 Dual Theories,” _Nucl. Phys._ **B818** (2009) 137–178, `arXiv:0801.4947 [hep-th]` . 

- [27] S. Nawata, “Localization of N=4 Superconformal Field Theory on _S_[1] x _S_[3] and Index,” _JHEP_ **11** (2011) 144, `arXiv:1104.4470 [hep-th]` . 

8 

- [28] Y. Imamura, “Relation between the 4d superconformal index and the _S_[3] partition function,” _JHEP_ **09** (2011) 133, `arXiv:1104.4482 [hep-th]` . 

- [29] B. Assel, D. Cassani, and D. Martelli, “Localization on Hopf surfaces,” _JHEP_ **1408** (2014) 123, `arXiv:1405.5144 [hep-th]` . 

- [30] O. Aharony, F. Benini, O. Mamroud, and P. Milan, “A gravity interpretation for the Bethe Ansatz expansion of the _N_ = 4 SYM index,” _Phys. Rev. D_ **104** (2021) 086026, `arXiv:2104.13932 [hep-th]` . 

- [31] D. Gaiotto and J. H. Lee, “The Giant Graviton Expansion,” `arXiv:2109.02545 [hep-th]` . 

- [32] Y. Imamura, “Finite-N superconformal index via the AdS/CFT correspondence,” _PTEP_ **2021** no. 12, (2021) 123B05, `arXiv:2108.12090 [hep-th]` . 

- [33] I. Biswas, D. Gaiotto, S. Lahiri, and S. Minwalla, “Supersymmetric states of N=4 Yang-Mills from giant gravitons,” _JHEP_ **12** (2007) 006, `arXiv:hep-th/0606087` . 

- [34] A. Mikhailov, “Giant gravitons from holomorphic surfaces,” _JHEP_ **11** (2000) 027, `arXiv:hep-th/0010206` . 

- [35] N. A. Nekrasov, “Seiberg-Witten Prepotential From Instanton Counting,” _Adv. Theor. Math. Phys._ **7** (2004) 831–864, `arXiv:hep-th/0206161` . 

- [36] V. Pestun, “Localization of gauge theory on a four-sphere and supersymmetric Wilson loops,” _Commun. Math. Phys._ **313** (2012) 71–129, `arXiv:0712.2824 [hep-th]` . 

- [37] T. Okuda and V. Pestun, “On the instantons and the hypermultiplet mass of N=2* super Yang-Mills on _S_[4] ,” _JHEP_ **03** (2012) 017, `arXiv:1004.1222 [hep-th]` . 

- [38] S. S. Razamat, “On a modular property of N=2 superconformal theories in four dimensions,” _JHEP_ **10** (2012) 191, `arXiv:1208.5056 [hep-th]` . 

- [39] Y. Zhou, “Information Theoretic Inequalities as Bounds in Superconformal Field Theory,” `arXiv:1607.05401 [hep-th]` . 

- [40] Y. Zhou, “Universal Features of Four-Dimensional Superconformal Field Theory on Conic Space,” _JHEP_ **08** (2015) 052, `arXiv:1506.06512 [hep-th]` . 

- [41] B. Assel, D. Cassani, L. Di Pietro, Z. Komargodski, J. Lorenzen, and D. Martelli, “The Casimir Energy in Curved Space and its Supersymmetric Counterpart,” _JHEP_ **07** (2015) 043, `arXiv:1503.05537 [hep-th]` . 

- [42] A. Gadde, L. Rastelli, S. S. Razamat, and W. Yan, “The 4d Superconformal Index from q-deformed 2d Yang-Mills,” _Phys. Rev. Lett._ **106** (2011) 241602, `arXiv:1104.3850 [hep-th]` . 

- [43] L. F. Alday, D. Gaiotto, and Y. Tachikawa, “Liouville Correlation Functions from Four-dimensional Gauge Theories,” _Lett.Math.Phys._ **91** (2010) 167–197, `arXiv:0906.3219 [hep-th]` . 

- [44] M. Aganagic, H. Ooguri, N. Saulina, and C. Vafa, “Black holes, q-deformed 2d Yang-Mills, and non-perturbative topological strings,” _Nucl. Phys. B_ **715** (2005) 304–348, `arXiv:hep-th/0411280` . 

- [45] C. Beem, M. Lemos, P. Liendo, W. Peelaers, L. Rastelli, _et al._ , “Infinite Chiral Symmetry in Four Dimensions,” _Commun.Math.Phys._ **336** no. 3, (2015) 1359–1433, `arXiv:1312.5344 [hep-th]` . 

- [46] F. Bonetti and L. Rastelli, “Supersymmetric localization in AdS5 and the protected chiral algebra,” _JHEP_ **08** (2018) 098, `arXiv:1612.06514 [hep-th]` . 

9 

- [47] S. Choi, J. Kim, S. Kim, and J. Nahmgoong, “Large AdS black holes from QFT,” `arXiv:1810.12067 [hep-th]` . 

- [48] F. Benini and P. Milan, “Black holes in 4d _N_ = 4 Super-Yang-Mills,” `arXiv:1812.09613 [hep-th]` . 

- [49] M. Honda, “Quantum Black Hole Entropy from 4d Supersymmetric Cardy formula,” _Phys. Rev. D_ **100** no. 2, (2019) 026008, `arXiv:1901.08091 [hep-th]` . 

- [50] A. Arabi Ardehali, “Cardy-like asymptotics of the 4d _N_ = 4 index and AdS5 blackholes,” _JHEP_ **06** (2019) 134, `arXiv:1902.06619 [hep-th]` . 

- [51] A. Strominger and C. Vafa, “Microscopic origin of the Bekenstein-Hawking entropy,” _Phys. Lett._ **B379** (1996) 99–104, `arXiv:hep-th/9601029 [hep-th]` . 

- [52] L. Di Pietro and Z. Komargodski, “Cardy formulae for SUSY theories in _d_ = 4 and _d_ = 6,” _JHEP_ **12** (2014) 031, `arXiv:1407.6061 [hep-th]` . 

- [53] A. Arabi Ardehali, “High-temperature asymptotics of supersymmetric partition functions,” _JHEP_ **07** (2016) 025, `arXiv:1512.03376 [hep-th]` . 

- [54] L. Di Pietro and M. Honda, “Cardy Formula for 4d SUSY Theories and Localization,” _JHEP_ **04** (2017) 055, `arXiv:1611.00380 [hep-th]` . 

- [55] Y. Sekino and L. Susskind, “Fast Scramblers,” _JHEP_ **10** (2008) 065, `arXiv:0808.2096 [hep-th]` . 

- [56] S. H. Shenker and D. Stanford, “Black holes and the butterfly effect,” _JHEP_ **03** (2014) 067, `arXiv:1306.0622 [hep-th]` . 

- [57] P. A. MacMahon, “The Divisors of Numbers,” _Proceedings of the London Mathematical Society_ **s2-19** no. 1, (01, 1921) 305–340. 

10 

