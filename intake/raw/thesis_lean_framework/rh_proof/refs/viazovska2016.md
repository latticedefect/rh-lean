# **The sphere packing problem in dimension 8** 

Maryna S. Viazovska 

April 5, 2017 

In this paper we prove that no packing of unit balls in Euclidean space R[8] has density greater than that of the _E_ 8-lattice packing. 

**Keywords:** Sphere packing, Modular forms, Fourier analysis **AMS subject classification:** 52C17, 11F03, 11F30 

## **1 Introduction** 

The sphere packing constant measures which portion of _d_ -dimensional Euclidean space can be covered by non-overlapping unit balls. More precisely, let R _[d]_ be the Euclidean vector space equipped with distance _∥· ∥_ and Lebesgue measure Vol( _·_ ). For _x ∈_ R _[d]_ and _r ∈_ R _>_ 0 we denote by _Bd_ ( _x, r_ ) the open ball in R _[d]_ with center _x_ and radius _r_ . Let _X ⊂_ R _[d]_ be a discrete set of points such that _∥x − y∥≥_ 2 for any distinct _x, y ∈ X_ . Then the union 

**==> picture [82 x 25] intentionally omitted <==**

is a _sphere packing_ . If _X_ is a lattice in R _[d]_ then we say that _P_ is a _lattice sphere packing_ . The _finite density_ of a packing _P_ is defined as 

**==> picture [177 x 27] intentionally omitted <==**

We define the _density_ of a packing _P_ as the limit superior 

**==> picture [103 x 18] intentionally omitted <==**

The number be want to know is the supremum over all possible packing densities 

**==> picture [101 x 27] intentionally omitted <==**

1 

## called the _sphere packing constant_ . 

For which dimensions do we know the exact value of ∆ _d_ ? Trivially, in dimension 1 we have ∆1 = 1. It has long been known that a best packing in dimension 2 is the familiar hexagonal lattice packing, in which each disk is touching six others. The first proof of this result was given by A. Thue at the beginning ot twentieth century [18]. However, his proof was considered by some experts incomplete. A rigorous proof was given by L. Fejes T´oth in 1940s [10]. The density of the hexagonal lattice packing is _π_[therefore][∆][2][=] _π_[The][packing][problem][in][dimension][3][turned] ~~_√_~~ 12[,] ~~_√_~~ 12 _[≈]_[0] _[.]_[90690.] out to be more difficult. Johannes Kepler conjectured in his essay “On the six-cornered snowflake” (1611) that no arrangement of equally sized spheres filling space has density greater than _π_[This][density][is][attained][by][the][face-centered][cubic][packing][and][also] ~~_√_~~ 18[.] by uncountably many non-lattice packings. The Kepler conjecture was famously proven by T. Hales in 1998 [11] and therefore we know that ∆3 = ~~_√_~~ _π_ 18 _[≈]_[0] _[.]_[74048.][In 2015 Hales] and his 21 coauthors published a complete formal proof of the Kepler conjecture that can be verified by automated proof checking software. Before now, the exact values of the sphere packing constants in all dimensions greater than 3 have been unknown. A list of conjectural best packings in dimensions less than 10 can be found in [6]. Upper bounds for the sphere packing constants ∆ _d_ as _d ≤_ 36 are given in [4]. Surprisingly enough, these upper bounds and known lower bounds on ∆ _d_ are extremely close in dimensions _d_ = 8 and _d_ = 24. 

The main result of this paper is the proof that 

**==> picture [101 x 26] intentionally omitted <==**

This is the density of the _E_ 8-lattice sphere packing. Recall that the _E_ 8-lattice Λ8 _⊂_ R[8] is given by 

**==> picture [234 x 33] intentionally omitted <==**

Λ8 is the unique up to isometry positive-definite, even, unimodular lattice of rank 8. The name derives from the fact that it is the root lattice of the _E_ 8 root system. The minimal distance between two points in Λ8 is _√_ 2. The _E_ 8-lattice sphere packing is the packing of unit balls with centers at ~~_√_~~ 12[Λ][8] _[.]_[Our][main][result][is] 

**Theorem 1.** _No packing of unit balls in Euclidean space_ R[8] _has density greater than that of the E_ 8 _-lattice packing._ 

Furthermore, our proof of Theorem 1 combined with arguments given in [4, Section 8] implies that the _E_ 8-lattice sphere packing is the unique periodic packing of maximal density. 

The paper is organized as follows. In Section 2 we explain the idea of the proof of Theorem 1 and describe the methods we use. In Section 3 we give a brief overview of the theory of modular forms. In Section 4 we construct supplementary radial functions _a_ , _b_ : R[8] _→ i_ R, which are eigenfunctions of the Fourier transform and have double zeroes at 

2 

almost all points of Λ8. This construction is crucial for our proof of Theorem 1. Finally, in Section 5 we complete the proof. 

## **2 Linear programming bounds** 

Our proof of Theorem 1 is based on linear programming bounds. This technique was successfully applied to obtain upper bounds in a wide range of discrete optimization problems such as error-correcting codes [7], equal weight quadrature formulas [8], and spherical codes [13, 16]. In exceptional cases linear programming bounds are optimal [5]. However, in general linear programming bounds are not sharp and it is an open question how big the errors of such bounds can be. It is known [2] that the linear programming bounds for the minimal number of points in an equal weight quadrature formula on the sphere _S[d]_ are asymptotically optimal up to a constant depending on _d_ . Linear programming bounds can also be applied to the sphere packing problem. Kabatiansky and Levenshtein [13] deduced upper bounds for sphere packing from their results on spherical codes. 

In 2003 Cohn and Elkies [4] developed linear programming bounds that apply directly to sphere packings. Using their new method they improved the previously known upper bounds for the sphere packing constant in dimensions from 4 to 36. The most striking results obtained by this technique are upper bounds for dimensions 8 and 24. For example, their upper bound for ∆8 was only 1 _._ 000001 times greater than the lower bound, which is given by the density of the _E_ 8 sphere packing. This bound can be improved even further by more extensive computer computations. 

We explain the Cohn–Elkies linear programming bounds in more detail. To this end we recall a few definitions from Fourier analysis. The _Fourier transform_ of an _L_[1] function _f_ : R _[d] →_ C is defined as 

**==> picture [225 x 33] intentionally omitted <==**

where _x · y_ = 12 _[∥][x][∥]_[2][+][1] 2 _[∥][y][∥]_[2] _[−]_[1] 2 _[∥][x][−][y][∥]_[2][is][the][standard][scalar][product][in][R] _[d]_[.] A _C[∞]_ function _f_ : R _[d] →_ C is called a _Schwartz function_ if it tends to zero as _∥x∥→∞_ faster then any inverse power of _∥x∥_ , and the same holds for all partial derivatives of _f_ . The set of all Schwartz functions is called the _Schwartz space_ . The Fourier transform is an automorphism of this space. We will also need the following wider class of functions. We say that a function _f_ : R _[d] →_ C is _admissible_ if there is a constant _δ >_ 0 such that _|f_ ( _x_ ) _|_ and _|f_[�] ( _x_ ) _|_ are bounded above by a constant times (1 + _|x|_ ) _[−][d][−][δ]_ . The following theorem is the key result of [4]: 

**Theorem 2.** _(Cohn, Elkies [4]) Suppose that f_ : R _[d] →_ R _is an admissible function, is not identically zero, and satisfies:_ 

**==> picture [259 x 12] intentionally omitted <==**

3 

� _f_ ( _x_ ) _≥_ 0 _for all x ∈_ R _[d] ._ (2) 

_and_ 

_Then the density of d-dimensional sphere packings is bounded above by_ 

**==> picture [192 x 32] intentionally omitted <==**

Without loss of generality we can assume that a function _f_ in Theorem 2 is radial, i. e. its value at each point depends only on the distance between the point and the origin [4, p. 695]. For a radial function _f_ 0 : R _[d] →_ R we will denote by _f_ 0( _r_ ) the common value of _f_ 0 on vectors of length _r_ . Henceforth we assume _d_ = 8. The Poisson summation formula implies 

**==> picture [137 x 31] intentionally omitted <==**

Hence, if a function _f_ satisfies conditions (1) and (2) then 

**==> picture [50 x 29] intentionally omitted <==**

We say that an admissible function _f_ : R[8] _→_ R is _optimal_ if it satisfies (1), (2) and _f_ (0) _/f_[�] (0) = 2[4] . 

The main step in our proof of Theorem 1 is the explicit construction of an optimal function. It will be convenient for us to scale this function by _√_ 2. 

**Theorem 3.** _There exists a radial Schwartz function g_ : R[8] _→_ R _which satisfies:_ 

**==> picture [265 x 48] intentionally omitted <==**

_Moreover, the values g_ ( _x_ ) _and g_ �( _x_ ) _do not vanish for all vectors x with ∥x∥_[2] _∈/_ 2Z _>_ 0 _._ 

Theorem 2 applied to the optimal function _f_ ( _x_ ) = _g_ ( _√_ 2 _x_ ) immediately implies Theorem 1. Additionally, the function _g_ satisfies the conclusions of [4, Conjecture 8.1]. This implies the uniqueness of the densest periodic sphere packing in R[8] . 

Let us briefly explain our strategy for the proof of Theorem 3. First, we observe that conditions (3)–(5) imply additional properties of the function _g_ . Suppose that there exists a Schwartz function _g_ such that the conditions (3)–(5) hold. The Poisson summation formula states 

**==> picture [256 x 26] intentionally omitted <==**

Since _∥ℓ∥≥ √_ 2 for all _ℓ ∈_ Λ8 _\{_ 0 _}_ , conditions (3) and (5) imply 

**==> picture [256 x 26] intentionally omitted <==**

4 

On the other hand, conditions (4) and (5) imply 

**==> picture [256 x 26] intentionally omitted <==**

� Therefore, we deduce that _g_ ( _ℓ_ ) = _g_ ( _ℓ_ ) = 0 for all _ℓ ∈_ Λ8 _\{_ 0 _}_ . Moreover, the first derivatives _d_[and] _d_[also][vanish][at][all][Λ][8][-lattice][points][of][length][bigger][than] _dr[g]_[(] _[r]_[)] _dr[g]_[�][(] _[r]_[)] _√_ 2. We will say that _g_ and _g_ � have double zeroes at these points. This property gives us a hint on constructing the function _g_ explicitly. 

In Section 5 a function _g_ satisfying (3)–(5) is given in a closed form. Namely, it is defined as an integral transform (Laplace transform) of a _modular form_ of a certain kind. The next section is a brief introduction to the theory of modular forms. 

## **3 Modular forms** 

Let H be the upper half-plane _{z ∈_ C _|_ Im ( _z_ ) _>_ 0 _}_ . The modular group Γ(1) := PSL2(Z) acts on H by linear fractional transformations 

**==> picture [86 x 25] intentionally omitted <==**

Let _N_ be a positive integer. The _level N principal congruence subgroup_ of Γ(1) is 

**==> picture [230 x 14] intentionally omitted <==**

A subgroup Γ _⊂_ Γ(1) is called a _congruence subgroup_ if Γ( _N_ ) _⊂_ Γ for some _N ∈_ N. An important example of a congruence subgroup is 

**==> picture [197 x 15] intentionally omitted <==**

Let _z ∈_ H, _k ∈_ Z, and � _ac db_ � _∈_ SL2(Z). The _automorphy factor_ of weight _k_ is defined as 

**==> picture [125 x 15] intentionally omitted <==**

The automorphy factor satisfies the _chain rule_ 

**==> picture [158 x 12] intentionally omitted <==**

Let _F_ be a function on H and _γ ∈_ PSL2(Z). Then the _slash operator_ acts on _F_ by 

**==> picture [133 x 12] intentionally omitted <==**

The chain rule implies 

**==> picture [110 x 12] intentionally omitted <==**

A _(holomorphic) modular form_ of integer weight _k_ and congruence subgroup Γ is a holomorphic function _f_ : H _→_ C such that: 

5 

1. _f |kγ_ = _f_ for all _γ ∈_ Γ and 

2. for each _α ∈_ Γ(1) the function _f |kα_ has Fourier expansion 

**==> picture [150 x 31] intentionally omitted <==**

for some _nα ∈_ N and Fourier coefficients _cf_ ( _α, m_ ) _∈_ C. 

Let _Mk_ (Γ) be the space of modular forms of weight _k_ for the congruence subgroup Γ. A key fact in the theory of modular forms is that the spaces _Mk_ (Γ) are finite dimensional. We consider several examples of modular forms. For an even integer _k ≥_ 4 we define the _weight k Eisenstein series_ as 

**==> picture [299 x 32] intentionally omitted <==**

Since the sum converges absolutely, it is easy to see that _Ek ∈ Mk_ (Γ(1)). The Eisenstein series possesses the Fourier expansion 

**==> picture [304 x 31] intentionally omitted <==**

where _σk−_ 1( _n_ ) =[�] _d|n[d][k][−]_[1][.][In][particular,][we][have] 

**==> picture [156 x 68] intentionally omitted <==**

The infinite sum (9) does not converge absolutely for _k_ = 2. On the other hand, the expression (10) converges to a holomorphic function on the upper half-plane and therefore we set 

**==> picture [285 x 31] intentionally omitted <==**

This function is not modular, but it satisfies 

**==> picture [279 x 24] intentionally omitted <==**

The proof of this identity can be found in [20, Section 2.3]. The weight two Eisenstein series _E_ 2 is an example of a _quasimodular form_ [20, Section 5.1]. 

6 

Another example of modular forms we consider are _theta functions_ [20, Section 3.1]. We define three theta functions (so-called “Thetanullwerte”) as 

**==> picture [123 x 87] intentionally omitted <==**

The group Γ(1) is generated by the elements _T_ = ([1] 0[1] 1[) and] _[ S]_[=] � _−_ 01 10 �. These elements act on the fourth powers of the theta functions in the following way 

**==> picture [270 x 75] intentionally omitted <==**

and 

**==> picture [262 x 31] intentionally omitted <==**

**==> picture [262 x 14] intentionally omitted <==**

Moreover, these three theta functions satisfy the _Jacobi identity_ 

**==> picture [245 x 14] intentionally omitted <==**

The theta functions _θ_ 00[4] _[, θ]_ 01[4][,][and] _[θ]_ 10[4][belong][to] _[M]_[2][(Γ(2)).] A _weakly-holomorphic modular form_ of integer weight _k_ and congruence subgroup Γ is a holomorphic function _f_ : H _→_ C such that: 

1. _f |kγ_ = _f_ for all _γ ∈_ Γ, 

2. for each _α ∈_ Γ(1) the function _f |kα_ has Fourier expansion 

**==> picture [155 x 32] intentionally omitted <==**

for some _n_ 0 _∈_ Z and _nα ∈_ N. 

For an _m_ -periodic holomorphic function _f_ and _n ∈ m_[1][Z][we][will][denote][the] _[n]_[-th][Fourier] coefficient of _f_ by _cf_ ( _n_ ) so that 

**==> picture [120 x 30] intentionally omitted <==**

7 

We denote the space of weakly-holomorphic modular forms of weight _k_ and group Γ by _M_[!][The][spaces] _[M]_[!][are][infinite][dimensional.][Probably][the][most][famous][weakly-] _k_[(Γ).] _k_[(Γ)] holomorphic modular form is the _elliptic j-invariant_ 

**==> picture [73 x 28] intentionally omitted <==**

This function belongs to _M_ 0[!][(Γ(1))][and][has][the][Fourier][expansion] 

**==> picture [407 x 14] intentionally omitted <==**

where _q_ = _e_[2] _[πiz]_ . Using a simple computer algebra system such as PARI GP or Mathematica one can compute the first hundred terms of this Fourier expansion within a few seconds. An important question is to find an asymptotic formula for _cj_ ( _n_ ), the _n_ -th Fourier coefficient of _j_ . Using the Hardy-Ramanujan circle method [17, p. 460 – 461] or the non-holomorphic Poincar´e series [15] one can show that 

**==> picture [323 x 32] intentionally omitted <==**

where 

**==> picture [233 x 36] intentionally omitted <==**

and _Iα_ ( _x_ ) denotes the modified Bessel function of the first kind defined as in [1, Section 9.6]. A similar convergent asymptotic expansion holds for the Fourier coefficients of any weakly holomorphic modular form [12, p.660 – 662], [3, Propositions 1.10 and 1.12]. Such a convergent expansion implies effective estimates for the Fourier coefficients. 

For a comprehensive introduction to the theory of modular forms we refer the reader to [20] and [9]. 

## **4 Fourier eigenfunctions with double zeroes at lattice points** 

In this section we construct two radial Schwartz functions _a, b_ : R[8] _→ i_ R such that 

**==> picture [234 x 28] intentionally omitted <==**

which double zeroes at all Λ8-vectors of length greater than _√_ 2. Recall that each vector of Λ8 has length _√_ 2 _n_ for some _n ∈_ N _≥_ 0. We define _a_ and _b_ so that their values are purely imaginary because this simplifies some of our computations. We will show in Section 5 that an appropriate linear combination of functions _a_ and _b_ satisfies conditions (3)–(5). 

8 

First, we will define the function _a_ . To this end we consider the following weakly holomorphic modular forms: 

**==> picture [260 x 58] intentionally omitted <==**

The modular form _E_ 4[3] _[−][E]_ 6[2][does][not][vanish][in][the][upper][half-plain,][hence] _[ϕ][−]_[2][and] _[ϕ][−]_[4] have no poles in H. Analogously to (20), the Fourier coefficients of _ϕ−_ 2 and _ϕ−_ 4 satisfy 

**==> picture [374 x 31] intentionally omitted <==**

We define 

**==> picture [298 x 46] intentionally omitted <==**

The function _φ_ 0( _z_ ) is not modular; however the identity (12) implies the following transformation rule: 

**==> picture [325 x 23] intentionally omitted <==**

Moreover, we have 

**==> picture [320 x 29] intentionally omitted <==**

where _Df_ ( _z_ ) = 21 _πi dzd[f]_[(] _[z]_[).][These identities combined with (20) and (25) give the asymp-] totic formula for the Fourier coefficients _cφ−_ 4( _n_ ), _cφ−_ 2( _n_ ), and _cφ_ 0( _n_ ). The first several terms of the corresponding Fourier expansions are 

**==> picture [407 x 14] intentionally omitted <==**

**==> picture [407 x 31] intentionally omitted <==**

where _q_ = _e_[2] _[πiz]_ . For _x ∈_ R[8] we define 

**==> picture [397 x 85] intentionally omitted <==**

9 

We observe that the contour integrals in (35) converge absolutely and uniformly for _x ∈_ R[8] . Indeed, _φ_ 0( _z_ ) = _O_ ( _e[−]_[2] _[πiz]_ ) as Im ( _z_ ) _→∞_ . Therefore, _a_ ( _x_ ) is well defined. Now we prove that _a_ satisfies condition (21). 

**Proposition 1.** _The function a defined by_ (35) _belongs to the Schwartz space and satisfies_ 

**==> picture [59 x 12] intentionally omitted <==**

_Proof._ First, we prove that _a_ is a Schwartz function. From (20), (25), and (31) we deduce that the Fourier coefficients of _φ_ 0 satisfy 

**==> picture [138 x 15] intentionally omitted <==**

Thus, there exists a positive constant _C_ such that 

**==> picture [182 x 23] intentionally omitted <==**

We estimate the first summand in the right-hand side of (35). For _r ∈_ R _≥_ 0 we have 

**==> picture [344 x 88] intentionally omitted <==**

where _C_ 1 and _C_ 2 are some positive constants and _Kα_ ( _x_ ) is the modified Bessel function of the second kind defined as in [1, Section 9.6]. This estimate also holds for the second and third summand in (35). For the last summand we have 

**==> picture [264 x 40] intentionally omitted <==**

Therefore, we arrive at 

**==> picture [202 x 28] intentionally omitted <==**

It is easy to see that the left hand side of this inequality decays faster then any inverse _d[k]_ power of _r_ . Analogous estimates can be obtained for all derivatives _dr[k][a]_[(] _[r]_[).] 

Now we show that _a_ is an eigenfunction of the Fourier transform. We recall that the Fourier transform of a Gaussian function is 

**==> picture [286 x 16] intentionally omitted <==**

10 

Next, we exchange the contour integration with respect to _z_ variable and Fourier transform with respect to _x_ variable in (35). This can be done, since the corresponding double integral converges absolutely. In this way we obtain 

**==> picture [421 x 85] intentionally omitted <==**

Now we make a change of variables _w_ = _[−] z_[1][.][We][obtain] 

**==> picture [285 x 130] intentionally omitted <==**

Since _φ_ 0 is 1-periodic we have 

**==> picture [360 x 102] intentionally omitted <==**

This finishes the proof of the proposition. 

Next, we check that _a_ has double zeroes at all Λ8-lattice points of length greater then _√_ 2. 

**Proposition 2.** _For r > √_ 2 _we can express a_ ( _r_ ) _in the following form_ 

**==> picture [318 x 40] intentionally omitted <==**

11 

_Proof._ We denote the right hand side of (37) by _d_ ( _r_ ). It is easy to see that _d_ ( _r_ ) is welldefined. Indeed, from the transformation formula (29) and the expansions (34)–(32) we obtain 

**==> picture [161 x 50] intentionally omitted <==**

Hence, the integral (37) converges absolutely for _r > √_ 2. We can write 

**==> picture [319 x 85] intentionally omitted <==**

From (29) we deduce that if _r > √_ 2 then _φ_ 0 _−z_ 1 _z_[2] _e[πir]_[2] _[ z] →_ 0 as Im ( _z_ ) _→∞_ . There� � fore, we can deform the paths of integration and rewrite 

**==> picture [341 x 130] intentionally omitted <==**

Now from (29) we find 

**==> picture [288 x 110] intentionally omitted <==**

12 

Thus, we obtain 

**==> picture [317 x 85] intentionally omitted <==**

This finishes the proof. 

Finally, we find another convenient integral representation for _a_ and compute values of _a_ ( _r_ ) at _r_ = 0 and _r_ = _√_ 2. 

**Proposition 3.** _For r ≥_ 0 _we have_ 

**==> picture [355 x 75] intentionally omitted <==**

_The integral converges absolutely for all r ∈_ R _≥_ 0 _._ 

_Proof._ Suppose that _r > √_ 2. Then by Proposition 2 

**==> picture [207 x 38] intentionally omitted <==**

From (34)–(29) we obtain 

**==> picture [360 x 23] intentionally omitted <==**

For _r > √_ 2 we have 

**==> picture [390 x 38] intentionally omitted <==**

Therefore, the identity (38) holds for _r > √_ 2. 

On the other hand, from the definition (35) we see that _a_ ( _r_ ) is analytic in some neighborhood of [0 _, ∞_ ). The asymptotic expansion (39) implies that the right hand side of (38) is also analytic in some neighborhood of [0 _, ∞_ ). Hence, the identity (38) holds on the whole interval [0 _, ∞_ ). This finishes the proof of the proposition. 

13 

From the identity (38) we see that the values _a_ ( _r_ ) are in _i_ R for all _r ∈_ R _≥_ 0. In particular, we have 

**Proposition 4.** _We have_ 

**==> picture [333 x 26] intentionally omitted <==**

_Proof._ These identities follow immediately from the previous proposition. 

Now we construct function _b_ . To this end we consider the modular form 

**==> picture [254 x 29] intentionally omitted <==**

It is easy to see that _h ∈ M−_[!] 2[(Γ][0][(2)).][Indeed,][first][we][check][that] _[h][|][−]_[2] _[γ]_[=] _[h]_[for][all] _γ ∈_ Γ0(2). Since the group Γ0(2) is generated by elements ([1] 2[0] 1[)][and][(][ 1] 0[1] 1[)][it][suffices][to] check that _h_ is invariant under their action. This follows immediately from (13)–(18) and (42). Next we analyze the poles of _h_ . It is known [14, Chapter I Lemma 4.1] that _θ_ 10 has no zeros in the upper-half plane and hence _h_ has poles only at the cusps. At the cusp _i∞_ this modular form has the Fourier expansion 

**==> picture [243 x 13] intentionally omitted <==**

Let _I_ = ([1] 0[0] 1[),] _[T]_[= (][ 1] 0[1] 1[),][and] _[S]_[=] � 01 _−_ 01 � be elements of Γ(1). We define the following three functions 

**==> picture [254 x 45] intentionally omitted <==**

More explicitly, we have 

**==> picture [298 x 28] intentionally omitted <==**

**==> picture [300 x 60] intentionally omitted <==**

The Fourier expansions of these functions are 

_ψI_ ( _z_ ) = _q[−]_[1] + 144 _−_ 5120 _q_[1] _[/]_[2] + 70524 _q −_ 626688 _q_[3] _[/]_[2] + 4265600 _q_[2] + _O_ ( _q_[5] _[/]_[2] ) _,_ (49) _ψT_ ( _z_ ) = _q[−]_[1] + 144 + 5120 _q_[1] _[/]_[2] + 70524 _q_ + 626688 _q_[3] _[/]_[2] + 4265600 _q_[2] + _O_ ( _q_[5] _[/]_[2] ) _,_ (50) _ψS_ ( _z_ ) = _−_ 10240 _q_[1] _[/]_[2] _−_ 1253376 _q_[3] _[/]_[2] _−_ 48328704 _q_[5] _[/]_[2] _−_ 1059078144 _q_[7] _[/]_[2] + _O_ ( _q_[9] _[/]_[2] ) _._ (51) 

14 

For _x ∈_ R[8] define 

**==> picture [333 x 86] intentionally omitted <==**

Now we prove that _b_ satisfies condition (22). 

**Proposition 5.** _The function b defined by_ (52) _belongs to the Schwartz space and satisfies_ 

**==> picture [67 x 15] intentionally omitted <==**

_Proof._ Here, we repeat the arguments used in the proof of Proposition 1. First we show that _b_ is a Schwartz function. We have 

**==> picture [348 x 88] intentionally omitted <==**

There exists a positive constant _C_ such that 

**==> picture [170 x 23] intentionally omitted <==**

Thus, as in the proof of Proposition 1 we estimate the first summand in the left-hand side of (52) 

**==> picture [170 x 39] intentionally omitted <==**

We combine this inequality with analogous estimates for the other three summands and obtain 

**==> picture [177 x 27] intentionally omitted <==**

Here _C_ 1, _C_ 2, and _C_ 3 are some positive constants. Similar estimates hold for all deriva- _d[k]_ tives _d[k] r[b]_[(] _[r]_[).] 

15 

Now we prove that _b_ is an eigenfunction of the Fourier transform. We use identity (36) and interchange contour integration in _z_ and Fourier transform in _x_ . Thus we obtain 

**==> picture [329 x 85] intentionally omitted <==**

We make the change of variables _w_ = _[−] z_[1][and][arrive][at] 

**==> picture [333 x 86] intentionally omitted <==**

Now we observe that the definitions (43)–(45) imply 

**==> picture [78 x 45] intentionally omitted <==**

Therefore, we arrive at 

**==> picture [268 x 85] intentionally omitted <==**

Now from (52) we see that 

**==> picture [83 x 12] intentionally omitted <==**

Now we regard the radial function _b_ as a function on R _≥_ 0. We check that _b_ has double roots at Λ8-points. 

**Proposition 6.** _For r > √_ 2 _function b_ ( _r_ ) _can be expressed as_ 

**==> picture [304 x 40] intentionally omitted <==**

16 

_Proof._ We denote the right hand side of (53) by _c_ ( _r_ ). First, we check that _c_ ( _r_ ) is well-defined. We have 

**==> picture [149 x 32] intentionally omitted <==**

Therefore, the integral (53) converges for _r > √_ 2. Then we rewrite it in the following way: 

**==> picture [375 x 39] intentionally omitted <==**

From the Fourier expansion (49) we know that _ψI_ ( _z_ ) = _e[−]_[2] _[πiz]_ + _O_ (1) as Im ( _z_ ) _→∞_ . By assumption _r_[2] _>_ 2, hence we can deform the path of integration and write 

**==> picture [360 x 85] intentionally omitted <==**

We have 

**==> picture [365 x 86] intentionally omitted <==**

Next, we check that the functions _ψI , ψT_ , and _ψS_ satisfy the following identity: 

**==> picture [244 x 12] intentionally omitted <==**

Indeed, from definitions (43)-(45) we get 

**==> picture [237 x 30] intentionally omitted <==**

Note that _ST_[2] _S_ belongs to Γ0(2). Thus, since _h ∈ M−_[!] 2[Γ][0][(2)][we][get] 

**==> picture [143 x 12] intentionally omitted <==**

Now we observe that _T_ and _STS_ ( _ST_ ) _[−]_[1] are also in Γ0(2). Therefore, 

**==> picture [241 x 12] intentionally omitted <==**

**==> picture [12 x 9] intentionally omitted <==**

Combining (56) and (57) we find 

**==> picture [313 x 103] intentionally omitted <==**

At the end of this section we find another integral representation of _b_ ( _r_ ) for _r ∈_ R _≥_ 0 and compute special values of _b_ . 

**Proposition 7.** _For r ≥_ 0 _we have_ 

**==> picture [409 x 40] intentionally omitted <==**

_The integral converges absolutely for all r ∈_ R _≥_ 0 _._ 

_Proof._ The proof is analogous to the proof of Proposition 3. First, suppose that _r > √_ 2. Then by Proposition 6 

**==> picture [190 x 38] intentionally omitted <==**

From (49) we obtain 

**==> picture [309 x 13] intentionally omitted <==**

For _r > √_ 2 we have 

**==> picture [315 x 38] intentionally omitted <==**

Therefore, the identity (38) holds for _r > √_ 2. On the other hand, from the definition (52) we see that _b_ ( _r_ ) is analytic in some neighborhood of [0 _, ∞_ ). The asymptotic expansion (59) implies that the right hand side of (58) is also analytic in some neighborhood of [0 _, ∞_ ). Hence, the identity (58) holds on the whole interval [0 _, ∞_ ). This finishes the proof of the proposition. 

We see from (58) that _b_ ( _r_ ) _∈ i_ R far all _r ∈_ R _≥_ 0. Another immediate corollary of this proposition is 

**Proposition 8.** _We have_ 

**==> picture [315 x 14] intentionally omitted <==**

18 

## **5 Proof of Theorem 3** 

Finally, we are ready to prove Theorem 3. 

**Theorem 4.** _The function_ 

**==> picture [143 x 23] intentionally omitted <==**

� _satisfies conditions_ (3) _–_ (5) _. Moreover, the values g_ ( _x_ ) _and g_ ( _x_ ) _do not vanish for all vectors x with ∥x∥_[2] _∈/_ 2Z _>_ 0 _._ 

_Proof._ First, we prove that (3) holds. By Propositions 2 and 6 we know that for _r > √_ 2 

**==> picture [306 x 38] intentionally omitted <==**

where 

**==> picture [146 x 24] intentionally omitted <==**

Our goal is to show that _A_ ( _t_ ) _<_ 0 for _t ∈_ (0 _, ∞_ ) _._ The function _A_ ( _t_ ) is plotted in Figure 1. 

**==> picture [417 x 202] intentionally omitted <==**

We observe that we can compute the values of _A_ ( _t_ ) for _t ∈_ (0 _, ∞_ ) with any given precision. Indeed, from identities (29) and (45) we obtain the following two presentations for _A_ ( _t_ ) 

**==> picture [273 x 49] intentionally omitted <==**

19 

For an integer _n ≥_ 0 let _A_[(] 0 _[n]_[)] and _A_[(] _∞[n]_[)][be][the][functions][such][that] 

**==> picture [304 x 35] intentionally omitted <==**

For each _n ≥_ 0 we can compute these functions from the Fourier expansions (34)–(32), (49), and (51). For example, from (32)–(34) and (49) we compute 

**==> picture [429 x 32] intentionally omitted <==**

From (32)–(34) and (51) we compute 

**==> picture [444 x 17] intentionally omitted <==**

Moreover, from the convergent asymptotic expansion for the Fourier coefficients of a weakly holomorphic modular form [3, Proposition 1.12] we find that the _n_ -th Fourier coefficient _cψI_ ( _n_ ) of _ψI_ satisfies 

**==> picture [283 x 15] intentionally omitted <==**

Similar inequalities hold for the Fourier coefficients of _ψS_ , _φ_ 0, _φ−_ 2, and _φ−_ 4: 

**==> picture [286 x 15] intentionally omitted <==**

**==> picture [286 x 15] intentionally omitted <==**

**==> picture [286 x 34] intentionally omitted <==**

Therefore, we can estimate the error terms in the asymptotic expansions (63) and (64) of _A_ ( _t_ ) 

**==> picture [265 x 67] intentionally omitted <==**

For an integer _m ≥_ 0 we set 

**==> picture [214 x 66] intentionally omitted <==**

20 

Using interval arithmetic we check that 

**==> picture [181 x 81] intentionally omitted <==**

Thus, we see that _A_ ( _t_ ) _<_ 0 for _t ∈_ (0 _, ∞_ ). Then identity (62) implies (3). Next, we prove (4). By Propositions 3 and 7 we know that for _r >_ 0 

where 

**==> picture [306 x 78] intentionally omitted <==**

This function can also be written as 

**==> picture [274 x 49] intentionally omitted <==**

Our aim is to prove that _B_ ( _t_ ) _>_ 0 for _t ∈_ (0 _, ∞_ ). A plot of _B_ ( _t_ ) is given in Figure 2. 

**==> picture [417 x 193] intentionally omitted <==**

**----- Start of picture text -----**<br>
Figure 2: Plot of the functions  B ( t ),  B 0 [(2)][(] [t] [) =] [368640] π [2] t [2] e [−][π/t] , and  B∞ [(1)][(] [t] [) =] [8640] π [t][−] [23328] π [2] [.]<br>4000<br>B � t �<br>� 2 �<br>B0 � t �<br>2000<br>B �� 1 �� t �<br>12 1 32 2 t<br>**----- End of picture text -----**<br>


For _n ≥_ 0 let _B_ 0[(] _[n]_[)] and _B∞_[(] _[n]_[)][be][the][functions][such][that] 

**==> picture [192 x 34] intentionally omitted <==**

21 

We find 

**==> picture [428 x 32] intentionally omitted <==**

and 

**==> picture [436 x 17] intentionally omitted <==**

The estimates (65)–(69) imply that 

and 

**==> picture [198 x 59] intentionally omitted <==**

Using interval arithmetic we verify that 

**==> picture [181 x 81] intentionally omitted <==**

Now identity (70) implies (4). 

Finally, the property (5) readily follows from Proposition 4 and Proposition 8. This finishes the proof of Theorems 4 and 3. 

## **Acknowledgments** 

I thank Andriy Bondarenko for sharing his ideas, for fruitful discussions, and for his support. Also I am grateful to Danilo Radchenko for his valuable ideas and his help with numerical computations. I am most grateful to J. Kramer, J. M. Sullivan, G. M. Ziegler , and anonymous referees for their valuable comments and suggestions on the manuscript. 

## **References** 

- [1] M. Abramowitz, I. Stegun, _Handbook of Mathematical Functions with Formulas, Graphs, and Mathematical Tables_ , Applied Mathematics Series 55 (10th ed.), New York, USA: United States Department of Commerce, National Bureau of Standards; Dover Publications, 1964. 

- [2] A. Bondarenko, D. Radchenko, M. Viazovska, _On optimal asymptotic bounds for spherical designs_ , Annals of Math. 178 (2)(2013), pp. 443–452. 

22 

- [3] J. Bruinier, _Borcherds products on O(2,l) and Chern classes of Heegner divisors_ , Springer Lecture Notes in Mathematics 1780 (2002). 

- [4] H. Cohn, N. Elkies, _New upper bounds on sphere packings I_ , Annals of Math. 157 (2003) pp. 689–714. 

- [5] H. Cohn, A. Kumar, _Universally optimal distribution of points on spheres_ , J. Amer. Math. Soc. 20 (1) (2007), pp. 99–148. 

- [6] J. H. Conway and N. J. A. Sloane, _What Are All the Best Sphere Packings in Low Dimensions?_ , Discrete Comput. Geom. (L´aszl´o Fejes T´oth Festschrift), 13 (1995), pp. 383–403. 

- [7] P. Delsarte, _Bounds for unrestricted codes, by linear programming_ , Philips Res. Rep. 27 (1972), pp. 272–289. 

- [8] P. Delsarte, J. M. Goethals, and J. J. Seidel, _Spherical codes and designs_ , Geom. Dedicata, 6 (1977), pp. 363–388. 

- [9] F. Diamond, J. Shurman, _A First Course in Modular Forms_ , Springer New York, 2005. 

- [10] L. Fejes T´oth, _Uber[¨] die dichteste Kugellagerung_ , Math. Z. 48 (1943), pp. 676– 684. 

- [11] T. Hales, _A proof of the Kepler conjecture_ , Annals of Math. 162 (3) (2005), pp. 1065–1185. 

- [12] D. Hejhal, _The Selberg trace formula for_ PSL(2 _,_ R), Vol. 2, Springer Lecture Notes in Mathematics 1001 (1983). 

- [13] G. A. Kabatiansky and V. I. Levenshtein, _Bounds for packings on a sphere and in space_ , Problems of Information Transmission 14 (1978), pp. 1–17. 

- [14] D. Mumford, _Tata Lectures on Theta I_ , Birkh¨auser, 1983. 

- [15] H. Petersson, _Ueber die Entwicklungskoeffizienten der automorphen Formen_ , Acta Mathematica, Bd. 58 (1932), pp. 169–215. 

- [16] F. Pfender, G. M. Ziegler, _Kissing numbers, sphere packings, and some unexpected proofs_ , Notices of the AMS 51 (8) (2004) pp. 873–883. 

- [17] H. Rademacher and H. S. Zuckerman, _On the Fourier coefficients of certain modular forms of positive dimension_ , Annals of Math. (2) 39 (1938), pp. 433–462. 

- [18] A. Thue, _Uber[¨] die dichteste Zusammenstellung von kongruenten Kreisen in einer Ebene_ , Norske Vid. Selsk. Skr. No.1 (1910), pp. 1–9. 

- [19] V. A. Yudin, _Lower bounds for spherical designs_ , Izv. Ross. Akad. Nauk Ser. Mat. 61 (1997), pp. 211–233. English transl., Izv. Math. 6 (1997), pp. 673–683. 

23 

- [20] D. Zagier, _Elliptic Modular Forms and Their Applications_ , In: The 1-2-3 of Modular Forms, (K. Ranestad, ed.) Norway, Springer Universitext, 2008. 

Berlin Mathematical School Str. des 17. Juni 136 10623 Berlin and Humboldt University of Berlin Rudower Chaussee 25 12489 Berlin _Email address: viazovska@gmail.com_ 

24 

