## **SOME EICHLER-SELBERG TRACE FORMULAS** 

## KEN ONO AND HASAN SAAD 

_In celebration of Ramanujan’s 135th birthday_ 

Abstract. The Eichler-Selberg trace formulas express the traces of Hecke operators on a spaces of cusp forms in terms of weighted sums of Hurwitz-Kronecker class numbers. For cusp forms on SL2(Z) _,_ Zagier proved these formulas by cleverly making use of the weight 3/2 nonholomorphic Eisenstein series he discovered in the 1970s. The holomorphic part of this form, its so-called _mock modular form_ , is the generating function for these class numbers. In this expository note we revisit Zagier’s method, and we show how to obtain such formulas for congruence subgroups, working out the details for Γ0(2) and Γ0(4) _._ The trace formulas fall out naturally from the computation of the Rankin-Cohen brackets of Zagier’s mock modular form with specific theta functions. 

## 1. Introduction and Statement of Results 

The celebrated Eichler-Selberg trace formula [7, 15] expresses the trace of the action of a Hecke operator on a fixed space of cusp forms in terms of weighted sums of Hurwitz-Kronecker class numbers. These formulas play many important roles in the theory of modular forms. These formulas play a central role in the study of the Shimura correspondence between spaces of half-integral weight and even integer weight cusp forms (for example, see [16]). Notably, Niwa employed these formulas in work [13] that established the first instances of isomorphisms between such spaces as Hecke modules. These formulas also have important implications for the arithmetic statistics of elliptic curves over finite fields. Indeed, Birch [3] and Kaplan and Petrow [10] used these formulas to determine the asymptotic properties of moments of “traces of Frobenius” for various families of elliptic curves. 

In unpublished notes, Zagier (see Chapter 6 of [18]) gave a new proof of the Eichler-Selberg trace formula for cusp forms on SL2(Z). His ingenious method made use of the weight 3/2 nonholomorphic Eisenstein series he discovered in the 1970s [19]. The key feature of this Eisenstein series is that its holomorphic part, its so-called mock modular form, is the generating function for Hurwitz-Kronecker class numbers. This proof does not seem to be well-known. Therefore, in view of the recent interest in the theory of mock modular forms and harmonic Maass forms (for example, see [4, 20, 21]), here we revisit Zagier’s work and we illustrate how to modify the proof to obtain the Eichler-Selberg trace formula for congruence subgroups. 

To make this precise, we first fix some notation. If _−D <_ 0 such that _−D ≡_ 0 _,_ 1 (mod 4) _,_ then denote by _O_ ( _−D_ ) the unique imaginary quadratic order with discriminant _−D._ Let 

> 2020 _Mathematics Subject Classification._ (Primary) 11F11; (Secondary) 11F37. _Key words and phrases._ Eichler-Selberg trace formula, Harmonic Maass forms, mock modular forms. K.O. thanks the Thomas Jefferson Fund and the NSF (DMS-2002265 and DMS-2055118) for their support. 

1 

KEN ONO AND HASAN SAAD 

2 

_h_ ( _D_ ) denote the order of the class group of _O_ ( _−D_ ) _,_ and let _ω_ ( _D_ ) denote half the number of roots of unity in _O_ ( _−D_ ) _._ In this notation, define[1] the discriminant _−D Hurwitz-Kronecker class number_ by 

**==> picture [297 x 36] intentionally omitted <==**

To conveniently state the Eichler-Selberg trace formulas, we require the _Chebyshev polynomials_ , that are defined by the recurrence relation 

**==> picture [220 x 31] intentionally omitted <==**

Finally, we define 

**==> picture [336 x 36] intentionally omitted <==**

and for positive integers _k_ and _N_ we define 

**==> picture [311 x 34] intentionally omitted <==**

We reprove these trace formulas (see [7, 8, 10, 11, 15]) for cusp forms on Γ0(2) and Γ0(4) for the Hecke operators _T_ ( _q_ ) _,_ where _q_ = _p[r]_ is a power of an odd prime. The purpose of this expository note is to illustrate how these formulas arise naturally from the Rankin-Cohen brackets of Zagier’s mock modular form with specific theta functions that are chosen to capture the corresponding level structures. 

**Theorem 1.1.** _If r is a positive integer, p is an odd prime, q_ = _p[r] , and k ≥_ 4 _is a positive even integer, then the following are true._ 

_(1) For cusp forms on_ SL2(Z) _, we have_ 

**==> picture [430 x 34] intentionally omitted <==**

_(2) For cusp forms on_ Γ0(2) _, we have_ 

**==> picture [362 x 74] intentionally omitted <==**

> 1We define _H ∗_ (0) := _−_ 121[and] _[h]_[(] _[D]_[)][=] _[H][∗]_[(] _[D]_[)][=][0][whenever] _[−][D]_[is][neither][zero][nor][a][negative] discriminant. 

SOME EICHLER-SELBERG TRACE FORMULAS 

3 

- (3) For cusp forms on Γ0(4) _,_ we have 

**==> picture [408 x 35] intentionally omitted <==**

Although Theorem 1.1 (1) is proved by Zagier [18], we include it in the theorem to juxtapose the formulas, which highlights the modifications that arise when introducing level structure. 

This note is organized as follows. In Section 2, we recall standard facts about holomorphic modular forms, harmonic Maass forms, and mock modular forms. We require Zagier’s weight 3/2 Eisenstein series, the Rankin-Cohen bracket operators, and the method of holomorphic projection. In Section 3, we recall some results from Petersson theory and the theory of newforms as adapted to this setting. Finally, in Section 4, we apply these tools to prove Theorem 1.1. 

## 2. Nuts and Bolts 

2.1. **Holomorphic Modular Forms.** If _k_ and _N_ are positive integers, then denote by _Mk_ (Γ0( _N_ )) the vector space of holomorphic modular forms of weight _k_ and level _N._ The cuspidal subspace of _Mk_ (Γ0( _N_ )) is denoted by _Sk_ (Γ0( _N_ )) _._ We write _Sk_[new] (Γ0( _N_ )) for the new subspace of weight _k_ and level _N._ We assume that the reader is familiar with the theory of newforms of Atkin and Lehner [1]. 

**==> picture [469 x 64] intentionally omitted <==**

In our setting, two matrices in GL[+] 2[(][Q][)][play][a][significant][role,][namely,][the][matrix] _[V]_[ (] _[d]_[)][:=] ( _[d]_ 0[0] 1[)][and][the][Fricke][involution] _[W][N]_[:=][(] _N_[0] _[−]_ 0[1][)] _[ .]_[The][action][of][these][matrices][send][cusp] forms to cusp forms of possibly higher level. More precisely, if _d_ is a positive integer and _f ∈Sk_ (Γ0( _N_ )) _,_ then _f |V_ ( _d_ ) _∈Sk_ (Γ0( _dN_ )) and _f |WN ∈Sk_ (Γ0( _N_ )) _._ Furthermore, if _f_ is a cusp form with Fourier series _f_ ( _τ_ ) =[�] _af_ ( _n_ ) _qτ[n][,]_[where] _[q][τ]_[=] _[ e]_[2] _[πiτ][,]_[then][we][write] _n≥_ 1 

**==> picture [307 x 28] intentionally omitted <==**

The vector space of cusp forms admits the structure of a finite-dimensional Hilbert space thanks to the Petersson inner product. To make this precise, if _f, g ∈Sk_ (Γ) for some subgroup Γ of SL2(Z) of finite index, then define[2] the Petersson inner product[3] of _f_ and _g_ by 

**==> picture [376 x 30] intentionally omitted <==**

> 2We drop the Γ when it is understood from context. 

> 3There are different normalizations of the Petersson inner product. 

4 KEN ONO AND HASAN SAAD 

2.2. **Zagier’s Weight**[3] 2 **[Eisenstein][Series.]**[We][require][the][generating][function] 

**==> picture [26 x 13] intentionally omitted <==**

**==> picture [306 x 33] intentionally omitted <==**

(note: _qτ_ := _e[πiτ]_ ) for the Hurwitz class numbers, the holomorphic part of the harmonic Maass form [4] _H_ ( _τ_ ) of weight 3 _/_ 2 constructed [19] by Zagier in the 1970s by the method of Eisenstein series. This holomorphic part is the so-called _mock modular form_ for _H_ ( _τ_ ) _._ 

We recall Zagier’s construction. To this end, we first recall notation from the theory of modular forms of half-integral weight. If _γ_ = ( _[a] c d[b]_[)] _[∈]_[Γ][0][(4)][and] _[τ][∈]_[H][:=] _{x_ + _iy ∈_ C _, y >_ 0 _} ,_ then the automorphy factor is defined by _j_ ( _γ, τ_ ) := _θ_ ( _γτ_ ) _/θ_ ( _τ_ ) _,_ where _γτ_ := _[aτ] cτ_ +[+] _d[b]_[and] 

**==> picture [25 x 12] intentionally omitted <==**

**==> picture [80 x 27] intentionally omitted <==**

We recall the metaplectic extension of GL[+] 2[(][Q][)][defined][as] 

**==> picture [470 x 64] intentionally omitted <==**

**==> picture [172 x 30] intentionally omitted <==**

Finally, if _N_ is a positive integer with 4 _|N_ , we define the Fricke involution 

**==> picture [158 x 30] intentionally omitted <==**

where _[√] ·_ is the principal branch of the square root, and if _f_ is an eigenform of _|WN ,_ we denote the eigenvalue by _λN_ ( _f_ ) _._ 

In this notation, if _s ∈_ C with _ℜ_ ( _s_ ) _>_[1] 4[and] _[τ][∈]_[H] _[,]_[then][define][the][Eisenstein][series] _E_ 3[by] 2 _[,s]_[(] _[τ]_[)] 

**==> picture [331 x 34] intentionally omitted <==**

where Γ _∞ ≤_ SL2(Z) is the stabilizer group of _i∞._ Finally, we define the Eisenstein series _F_ 3[by] 2 _[,s]_[(] _[τ]_[)] 

**==> picture [299 x 16] intentionally omitted <==**

Both _E_ 3[and] _[F]_[3][are][analytic][in] _[s,]_[and][they][have][analytic][continuations][to] _[s]_[=][0] _[,]_ 2 _[,s]_[(] _[τ]_[)] 2 _[,s]_[(] _[τ]_[)] which we denote by _E_ 3[and] _[F]_[3][respectively.] In this notation, Zagier proves the 2[(] _[τ]_[)] 2[(] _[τ]_[)] following theorem. 

> 4The dependence on _k_ is usually dropped from the notation if understood from context. 

SOME EICHLER-SELBERG TRACE FORMULAS 

5 

**Theorem 2.1.** [19] _The function_ 

**==> picture [316 x 34] intentionally omitted <==**

_where τ_ = _x_ + _iy ∈_ H _, is a weight_ 3 _/_ 2 _harmonic Maass form with manageable growth at the cusps of_ Γ0(4) _. In fact, we have_[5] 

**==> picture [222 x 25] intentionally omitted <==**

2.3. **Rankin-Cohen Brackets.** The expressions in Theorem 1.1 arise from the RankinCohen brackets operators of _H_ ( _τ_ ) with appropriate theta functions. To make this precise, let _f_ and _g_ be smooth functions defined on H and let _k, l ∈_ 21[N][and] _[m][∈]_[N][0] _[.]_[The] _[m]_[th] Rankin-Cohen bracket (of weight ( _k, l_ )) of _f_ and _g_ is 

**==> picture [408 x 33] intentionally omitted <==**

These operators preserve modularity. 

**Proposition 2.2** (Th. 7.1 of [5]) **.** _Let f and g be (not necessarily holomorphic) modular forms of weights k and l, respectively on a subgroup_ Γ _of_ Mp2(Q) _. Then the following are true._ 

_(1) We have that_ [ _f, g_ ] _m is modular of weight k_ + _l_ + 2 _m on_ Γ _._ 

_(2) If γ_ ˜ _∈_ Mp2(Q) _, then under the usual modular slash operator we have_ 

**==> picture [166 x 13] intentionally omitted <==**

In this notation, the weighted class number sums in Theorem 1.1 appear as the coefficients of [ _H_ ( _τ_ ) _, θ_ ( _τ_ )] _k−_ 2 and [ _H_ ( _τ_ ) _, θ_ (4 _τ_ )] _k−_ 2 after a straightforward calculation. 2 2 

**Lemma 2.3.** _If m and t are positive integers, then_ 

**==> picture [160 x 27] intentionally omitted <==**

_where_ 

**==> picture [448 x 101] intentionally omitted <==**

_Sketch of the proof._ By definition, the Fourier coefficient _cm_ ( _n_ ) is given by 

Reorganizing the sum, the claim clearly reduces to showing that 

**==> picture [260 x 36] intentionally omitted <==**

5 This explicit form is computed in [9]. A different normalization of _E_ 32[(] _[τ]_[)][and] _[F]_[3] 2[(] _[τ]_[)][is][used.] 

6 

## KEN ONO AND HASAN SAAD 

is the coefficient of _x_[2] _[l]_ in _U_ 2 _m_ ( _x_ ) _._ The sum on the right-hand side can be rewritten in terms of 

**==> picture [136 x 29] intentionally omitted <==**

A famous identity of Gauss (see (1.3) of [2]), combined with induction in _m_ , completes the proof. □ 

2.4. **Holomorphic projection.** To relate the sums in Lemma 2.3 to traces of Hecke operators, we must first relate them to coefficients of a cusp form. To this end, we make use of the method of holomorphic projection, which maps harmonic Maass forms to holomorphic modular forms. 

To make this precise, suppose _f_ : H _→_ C is a (not necessarily holomorphic) modular form of weight _k >_ 2 on Γ0( _N_ ) with Fourier expansion 

**==> picture [112 x 26] intentionally omitted <==**

Furthermore, suppose that _f_ ( _τ_ ) has moderate growth at cusps, with _cf_ (0 _, y_ ) = _c_ 0 + _O_ ( _y[−][ε]_ ) for some _ε >_ 0 _._ Then, the _holomorphic projection_ of _f_ ( _τ_ ) is defined by 

**==> picture [150 x 27] intentionally omitted <==**

where 

**==> picture [344 x 31] intentionally omitted <==**

for _n ≥_ 1 _._ The following proposition explains the importance of the holomorphic projection operator. 

**Proposition 2.4.** [Section 10.1 of [4]] _Assuming the hypothesis above, the following are true. (1) We have that π_ hol( _f_ ) _∈Mk_ (Γ0( _N_ )) _. (2) If g ∈Sk_ (Γ0( _N_ )) _, then we have ⟨f, g⟩_ = _⟨π_ hol( _f_ ) _, g⟩, whenever the left-hand side converges._ 

The following theorem of Mertens [12] describes the holomorphic projection of the RankinCohen brackets of _H_ ( _τ_ ) with certain weight 1/2 univariate theta functions. 

**Theorem 2.5.** [Th. V.2.1 of [12]] _If m and t are positive integers, then we have_ 

_where_ 

**==> picture [340 x 106] intentionally omitted <==**

SOME EICHLER-SELBERG TRACE FORMULAS 

7 

## 3. Petersson Inner Products and _L_ -functions 

To obtain Theorem 1.1, we partially decompose the holomorphic cusp forms _π_ hol ([ _H_ ( _τ_ ) _, θ_ ( _τ_ )] _m_ ) and _π_ hol ([ _H_ ( _τ_ ) _, θ_ (4 _τ_ )] _m_ ) in terms of newforms. To this end, we take the Petersson inner product of these cusp forms with newforms. To compute these inner products, we make use of the Hecke relations between Fourier coefficients of a given newform. Namely, we use unfolding theorems due to Rankin and Selberg (see Section 11.12 of [6]). The following theorem of Rankin [14] relates the Petersson inner product of two cusp forms to their respective Fourier coefficients. 

**Theorem 3.1.** _If f_ ( _τ_ ) =[�] _af_ ( _n_ ) _qτ[n][and][g]_[(] _[τ]_[) =][�] _ag_ ( _n_ ) _qτ[n][are][cusp][forms][of][weight][k][on] n≥_ 1 _n≥_ 1 _a congruence subgroup_ Γ _, then we have_ 

**==> picture [212 x 33] intentionally omitted <==**

We study the inner product of cusp forms with the forms [ _H_ ( _τ_ ) _, θ_ ( _τ_ )] _m_ and [ _H_ ( _τ_ ) _, θ_ (4 _τ_ )] _m._ Since _H_ ( _τ_ ) is defined in terms of Eisenstein series, we obtain the following proposition. 

**Proposition 3.2.** _If m is a positive integer and_ 

**==> picture [182 x 61] intentionally omitted <==**

_then we have_ 

**==> picture [264 x 35] intentionally omitted <==**

_Sketch of Proof._ Formally, we have that 

**==> picture [312 x 64] intentionally omitted <==**

Since _g_ is modular of weight[1] 2[on][Γ][0][(4)] _[,]_[Proposition][2.2][gives][us][that] 

**==> picture [250 x 29] intentionally omitted <==**

A simple computation gives 

**==> picture [471 x 36] intentionally omitted <==**

8 KEN ONO AND HASAN SAAD 

By the definition of the Petersson inner product and the modularity of _f,_ we have 

**==> picture [474 x 78] intentionally omitted <==**

To obtain the trace formulas for Γ0(2) and Γ0(4) _,_ we require Rankin-Cohen brackets of _H_ ( _τ_ ) with _θ_ (4 _τ_ ) _._ Since _θ_ (4 _τ_ ) is a modular form on Γ0(16) _,_ we require an analogue of Proposition 3.2 when _f_ and _g_ are of level dividing 16 _._ Since _E_ 3 2[(] _[τ]_[) is the Eisenstein series of weight] 3[Γ][0][(4)] _[,]_[the][above][proposition][doesn’t][hold.][However,][we][have][the][following][similar] 2[for] result. 

**Proposition 3.3.** _If m is a positive integer and_ 

**==> picture [172 x 72] intentionally omitted <==**

_then we have_ 

**==> picture [481 x 95] intentionally omitted <==**

_Sketch of Proof._ If _s ∈_ C with _ℜ_ ( _s_ ) _>_[1] 4[and] _[τ][∈]_[H] _[,]_[then][define] 

(3.1) 

**==> picture [200 x 34] intentionally omitted <==**

where _j_ ( _γ, τ_ ) is as in Section 2.2. It is then clear that 

**==> picture [311 x 43] intentionally omitted <==**

The proof follows exactly as in Proposition 3.2. 

_Remark._ If _G_ 3[3] 2[(] _[τ]_[) denotes the analytic continuation of] _[ G]_ 2 _[,s]_[(] _[τ]_[) to] _[ s]_[ = 0] _[,]_[ then Proposition 3.2] holds with _G_ 3[Γ][0][(16)][in][place][of] _[E]_[3][Γ][0][(4)] _[.]_ 2[and] 2[and] 

To compute inner products of the form _⟨_ [ _F_ 3 _/_ 2 _, g_ ] _m, f ⟩_ using Propositions 3.2 and 3.3, we consider the action of the Fricke involution on Eisenstein series of half-integral weight and theta functions. 

SOME EICHLER-SELBERG TRACE FORMULAS 

9 

**Lemma 3.4.** _The following are true. (1) We have_ 

**==> picture [342 x 29] intentionally omitted <==**

**==> picture [381 x 16] intentionally omitted <==**

**==> picture [240 x 19] intentionally omitted <==**

_Proof._ The proof of (1) is trivial. On the other hand, note that _G_ 3[=] _[E]_[3][and] 2 _[,s]_[(] _[τ]_[)] 2 _[,s]_[(4] _[τ]_[)] _[,]_ therefore, by analytic continuation, _G_ 3[3] 2[(] _[τ]_[) =] _[ E]_ 2[(4] _[τ]_[)] _[.]_[ The proof of (2) reduces to an elemen-] tary computation. □ 

## 4. Proof of Theorem 1.1 

The main tool for proving Theorem 1.1 is the next theorem that gives the Hecke traces in terms of the coefficients of specific holomorphic projections of _H_ ( _τ_ ) with theta functions. 

**Theorem 4.1.** _If p ≥_ 3 _is a prime,m ∈_ N _and k_ = 2 _m_ + 2 _, then the following are true. (1) If π_ hol([ _H_ ( _τ_ ) _, θ_ ( _τ_ )] _m_ ) =[�] _am_ ( _n_ ) _qτ[n][,][and][q]_[=] _[ p][r][,][then] n≥_ 1 

**==> picture [326 x 96] intentionally omitted <==**

**==> picture [391 x 59] intentionally omitted <==**

4.1. **The proof of Theorem 4.1.** We require the following convenient expression for the Petersson norm of newforms _f_ . 

**Lemma 4.2.** _If f_ ( _τ_ ) =[�] _af_ ( _n_ ) _qτ[n][is][a][normalized][newform][of][weight][k][and][level][N,][then] n≥_ 1 _we have_ 

**==> picture [242 x 35] intentionally omitted <==**

_Sketch of Proof._ It is well known (see Corollary 11.12.3 of [5]) that[�] _|afn_ ( _n[s]_ ) _|_[2] converges for _n≥_ 1 _ℜ_ ( _s_ ) _> k_ and has a simple pole at _s_ = _k,_ with residue _π_[3] _[·]_ ([(] _k_[4] _−[π]_ 1)![)] _[k][⟨][f, f][⟩][.]_[Since] _[f]_[is][a][newform] 

KEN ONO AND HASAN SAAD 

10 

on Γ0( _N_ ) with trivial nebentypus, _a_ ( _n_ ) is real for all _n_ and we have (see p. 80 of [17]) that 

**==> picture [469 x 72] intentionally omitted <==**

To prove Theorem 4.1, we now compute _π_ hol ([ _H_ ( _τ_ ) _, θ_ ( _τ_ )] _m_ ) and _π_ hol ([ _H_ ( _τ_ ) _, θ_ (4 _τ_ )] _m_ ) with newforms and their images under _V_ ( _d_ ) operator. This depends on the level of the newform. The first lemma concerns the level 4 _._ 

**Lemma 4.3.** _If f_ ( _τ_ ) _∈S_ 2 _[new] m_ +2[(Γ][0][(4))] _[is][a][normalized][newform,][then][the][following][are][true.] (1) We have that_ 

**==> picture [216 x 28] intentionally omitted <==**

- _(2) We have that_ 

**==> picture [220 x 29] intentionally omitted <==**

- _(3) We have that_ 

**==> picture [176 x 13] intentionally omitted <==**

- _(4) We have that_ 

**==> picture [240 x 29] intentionally omitted <==**

_Proof._ For brevity, we only prove (1). By Proposition 2.4, we have 

**==> picture [162 x 13] intentionally omitted <==**

We write _H_ in terms of Eisenstein series to obtain 

**==> picture [308 x 25] intentionally omitted <==**

Since _W_ 4[2][acts][trivially][on] _[M][k]_[(Γ][0][(4))][when] _[k]_[is][an][even][integer,][Proposition][2.2][(2)][shows] that 

**==> picture [274 x 62] intentionally omitted <==**

Using Lemma 3.4, we have that 

Since _f_ is a newform of level 4 _, f |W_ 4 = _−f_ (see Theorem 7 of [1]). Therefore, we have 

**==> picture [190 x 25] intentionally omitted <==**

Proposition 3.2 then gives 

**==> picture [310 x 34] intentionally omitted <==**

SOME EICHLER-SELBERG TRACE FORMULAS 

11 

We apply Lemma 4.2 to obtain 

**==> picture [354 x 30] intentionally omitted <==**

2[1] _m_[)] _m_[)] Since[(] 2 _[m] m_[+] +1[=][(] 4[2] _[m][m][,]_[the][claim][follows.] The proofs of (2),(3), and (4) are similar, where Proposition 3.3 takes the place of Proposition 3.2. Furthermore, the Fourier coefficients at the cusps given in Proposition 3.3 are the same as the Fourier coefficients at _i∞,_ since the matrices in _S_ are in Γ0(4) _,_ and _f_ is modular on Γ0(4) _._ □ 

If the level is 2 _,_ we have the following lemma. 

**Lemma 4.4.** _If f_ ( _τ_ ) _∈S_ 2 _[new] m_ +2[(Γ][0][(2))] _[is][a][normalized][newform,][then][the][following][are][true.] (1) We have that_ 

**==> picture [184 x 29] intentionally omitted <==**

## _(2) We have that_ 

**==> picture [138 x 13] intentionally omitted <==**

- _(3) We have that_ 

**==> picture [220 x 29] intentionally omitted <==**

- _(4) We have that_ 

_⟨π_ hol([ _H_ ( _τ_ ) _, θ_ (4 _τ_ )] _m_ ) _, f |V_ (2) _⟩_ = _⟨π_ hol([ _H_ ( _τ_ ) _, θ_ (4 _τ_ )] _m_ ) _, f |V_ (4) _⟩_ = 0 _._ 

_(5) We have that_ 

**==> picture [270 x 29] intentionally omitted <==**

_Proof._ The proof is analogous to the proof of Lemma 4.3. Case (5) is more involved when computing the Fourier coefficients of _f |V_ (8) at cusps. We note that 

**==> picture [318 x 96] intentionally omitted <==**

Similarly, we have that 

**==> picture [330 x 62] intentionally omitted <==**

KEN ONO AND HASAN SAAD 

12 

and 

**==> picture [369 x 49] intentionally omitted <==**

For newforms on SL2(Z) (i.e. level 1), we have the following lemma. 

**Lemma 4.5.** _If f_ ( _τ_ ) _∈S_ 2 _m_ +2(SL2(Z)) _is a normalized newform, then the following are true. (1) We have that_ 

**==> picture [184 x 29] intentionally omitted <==**

- _(2) We have that_ 

**==> picture [250 x 29] intentionally omitted <==**

- _(3) We have that_ 

**==> picture [212 x 29] intentionally omitted <==**

- _(4) If l ∈{_ 0 _,_ 2 _,_ 4 _}, then_ 

**==> picture [252 x 28] intentionally omitted <==**

- _(5) If l ∈{_ 1 _,_ 3 _}, then_ 

**==> picture [280 x 29] intentionally omitted <==**

_Proof._ The proof is similar to Lemmas 4.3 and 4.4 with the following modification. 

**==> picture [411 x 128] intentionally omitted <==**

Since _f_ and _f |V_ ( _d_ ) are not always orthogonal when _d >_ 1 _,_ we compute _⟨f, f |V_ ( _d_ ) _⟩_ in terms of _⟨f, f ⟩._ This depends on the level of _f._ If _f_ is of level 4 _,_ we have the following lemma. 

**Lemma 4.6.** _If f_ ( _τ_ ) _∈Sk[new]_ (Γ0(4)) _is a normalized newform and l ≥_ 1 _, then ⟨f, f |V_ (2 _[l]_ ) _⟩_ = 0 _._ 

SOME EICHLER-SELBERG TRACE FORMULAS 

13 

_Proof._ Theorem 3.1 implies that 

**==> picture [278 x 79] intentionally omitted <==**

It is well-known (see Proposition 13.3.14 (a) of [6]) that the coefficients with even index of a normalized newform of level 4 vanish, proving the claim. □ 

If _f_ is of level 2 _,_ we have the following lemma whose proof is analogous to that of Lemma 4.6. 

**Lemma 4.7.** _If f_ ( _τ_ ) =[�] _af_ ( _n_ ) _qτ[n][∈S] k[new]_ (Γ0(2)) _is a normalized newform and l ≥_ 0 _, then n≥_ 1 

**==> picture [170 x 32] intentionally omitted <==**

For newforms on SL2(Z) _,_ we have the following lemma. 

**Lemma 4.8.** _If f_ ( _τ_ ) _∈Sk_ (SL2(Z)) _is a normalized newform, then the following are true. (1) We have that_ 

_(2) We have that_ 

_(3) We have that_ 

_(4) We have that_ 

**==> picture [284 x 175] intentionally omitted <==**

_Proof._ The same argument in the proofs of Lemmas 4.6 and 4.7 gives us that 

**==> picture [160 x 16] intentionally omitted <==**

for all _l ≥_ 0 _._ Since _f_ is of level 1 _,_ the relation between _a_ (2 _[l] n_ ) and _a_ ( _n_ ) is more involved. Therefore, we must determine the Hecke operator _T_ (2 _[l]_ ) in terms of _U_ and _V_ operators. We make this precise for (1), and leave the remaining cases to the reader. 

Hecke’s recurrence relations (see Corollary 10.4.4 of [6]) imply that _T_ (2) _f_ = _f |U_ (2) + _k_ 2 2 _[−]_[1] _f |V_ (2) _._ On the other hand, since _f_ is a normalized eigenform of _T_ (2) _,_ we have that _T_ (2) _f_ = _af_ (2) _f._ Combining these two equations together, we have that 

**==> picture [160 x 17] intentionally omitted <==**

14 KEN ONO AND HASAN SAAD 

Taking the inner product with _f_ on both sides, we find that 

**==> picture [353 x 55] intentionally omitted <==**

This completes the proof of (1). 

Lemmas 4.3-4.8 combine to prove Theorem 4.1. 

_Proof of Theorem 4.1._ We prove (1) and (2). By Lemmas 4.3-4.8, some linear algebra gives 

**==> picture [462 x 64] intentionally omitted <==**

where _f, g_ and _h_ run over newforms of levels 4 _,_ 2 and 1 respectively. Comparing the coefficients of _qτ[q]_[on][both][sides][of][4.1][gives][(1).] 

To prove (2), we write _f_ ( _τ_ ) =[�] _af_ ( _n_ ) _qτ[n][, g]_[(] _[τ]_[)][=][�] _ag_ ( _n_ ) _qτ[n]_[and] _[h]_[(] _[τ]_[)][=][�] _ah_ ( _n_ ) _qτ[n][.] n≥_ 1 _n≥_ 1 _n≥_ 1 

Using (4.1), we have that 

**==> picture [402 x 70] intentionally omitted <==**

Since _f_ denotes a newform of level 4 _,_ then _af_ (4 _q_ ) = 0 _._ Furthermore, since _g_ denotes a newform of level 2 and weight 2 _m_ + 2 _,_ we have that _λ_ 2( _g_ ) = _−_ 2 _[−][m] ag_ (2) _._ (for example, see Proposition 13.3.14 (b) of [6]). Furthermore, _ag_ (2 _n_ ) = _ag_ (2) _ag_ ( _n_ ) _._ This implies that _ag_ (4 _q_ )+ _λ_ 2( _g_ ) _·_ 2 _[m] ag_ (2 _q_ ) = 0 _._ Finally, the Hecke relations give that _ah_ (2) _ah_ (2 _q_ ) = _ah_ (4 _q_ )+2[2] _[m]_[+1] _ah_ ( _q_ ) _,_ and so we have 

**==> picture [254 x 15] intentionally omitted <==**

Combining this with (4.2) gives (2). 

**==> picture [11 x 9] intentionally omitted <==**

4.2. **Proof of Theorem 1.1.** For brevity, we prove (2), leaving the proofs of (1) and (3) to the reader. Thanks to Theorem 4.1, we have 

and 

**==> picture [312 x 75] intentionally omitted <==**

Using Lemma 2.3 and Theorem 2.5, after some simplifcation we find that 

**==> picture [318 x 33] intentionally omitted <==**

SOME EICHLER-SELBERG TRACE FORMULAS 

15 

and 

**==> picture [456 x 33] intentionally omitted <==**

Taking an appropriate linear combination, we then have 

**==> picture [474 x 33] intentionally omitted <==**

Since the summands are nonzero only if _s_[2] _< q_ or _s_[2] = _q_ and _q_ is a square, (2) follows from the fact that _H[⋆]_ (0) = _−_ 12[1][and] _[U]_[2] _[m]_[(1) = 2] _[m]_[ + 1] _[.]_[This][proves][(2).] 

## References 

- [1] A. O. L. Atkin and J. Lehner, _Hecke operators on_ Γ0( _m_ ), Math. Ann. **185** (1970), 134-160. 

- [2] W. Bailey, _Generalized hypergeometric series_ , Cambridge Tracts in Mathematics and Mathematical Physics **32** , Cambridge Univ. Press, Cambridge, 1935. 

- [3] B. J. Birch, _How the number of points of an elliptic curve over a fixed prime field varies_ , J. London Math. Soc. **43** (1968), 57-60. 

- [4] K. Bringmann, A. Folsom, K. Ono, and L. Rolen, _Harmonic Maass forms and mock modular forms: Theory and applications_ , Amer. Math. Soc. Colloq. **64** , Amer. Math. Soc., Providence, 2017. 

- [5] H. Cohen, _Sums involving the values at negative integers of L-functions of quadratic characters_ , Math. Ann., **217** (1975), 271–285. 

- [6] H. Cohen and F. Str¨omberg, _Modular forms: A classical approach_ , Graduate Studies in Mathematics, Vol **179** , Amer. Math. Soc., Providence, 2017. 

- [7] M. Eichler, _On the class of imaginary quadratic fields and the sums of divisors of natural numbers_ , J. Indian Math. Soc. (N.S.) **19** (1955), 153-180. 

- [8] H. Hijikata, _Explicit formula of the traces of Hecke operators for_ Γ0( _N_ ), J. Math. Soc. Japan **26** (1974), 56-82. 

- [9] F. Hirzebruch and D. Zagier, _Intersection numbers of curves on Hilbert modular surfaces and modular forms of Nebentypus,_ Invent. Math. **36** (1976), 57-113. 

- [10] N. Kaplan and I. Petrow, _Elliptic curves over a finite field and the trace formula_ , Proc. Lond. Math. Soc. (3) **115** (2017), no. 6, 1317-1372. 

- [11] A. Knightly and C. Li, _Traces of Hecke operators_ , Math. Surveys **133** , Amer. Math. Soc., Providence, 2006. 

- [12] M. Mertens, _Mock modular forms and class numbers of quadratic forms_ , Thesis (Ph.D.)-University of Cologne, 2014, 1–86. 

- [13] S. Niwa, _On Shimura’s trace formula_ , Nagoya Math. J. **66** (1977), 183-202. 

- [14] R. A. Rankin, _Contributions to the theory of Ramanujan’s function τ_ ( _n_ ) _and similar arithmetical functions. I. The zeros of the function_[�] _[∞] n_ =1 _[τ]_[(] _[n]_[)] _[/n][s][on][the][line][ℜ][s]_[=][13] _[/]_[2] _[.][II.][The][order][of][the][Fourier] coefficients of integral modular forms_ , Proc. Cambridge Philos. Soc. **35** (1939), 351-372. 

- [15] A. Selberg, _Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces with applications to Dirichlet series_ , J. Indian Math. Soc. (N.S.) **20** (1956), 47-87. 

- [16] G. Shimura, _On the trace formula for Hecke operators_ , Acta Math. **132** (1974), 245-281. 

- [17] G. Shimura, _On the holomorphy of certain Dirichlet series_ , Proc. London Math. Soc. (3) **31** (1975), no.1, 79-98. 

- [18] D. Zagier, _Modular Forms of One Variable_ , 

   - ( `http://people.mpim-bonn.mpg.de/zagier/files/tex/UtrechtLectures/UtBook.pdf` ). 

- [19] D. Zagier, _Nombres de classes et formes modulaires de poids 3/2_ , C. R. Acad. Sci. Paris S´er. A-B **281** (1975), A883-A886. 

16 KEN ONO AND HASAN SAAD 

- [20] D. Zagier, _Ramanujan’s mock theta functions and their applications (after Zwegers and OnoBringmann)_ , Ast´erisque (2009), no. 326, Exp. No. 986, vii–viii, 143–164 (2010), S´eminaire Bourbaki. Vol. 2007/2008. MR 2605321 (2011h:11049) 

- [21] S. Zwegers, _Mock Theta Functions_ , Ph.D. thesis, Utrecht University, 2002. arXiv:0807.4834. 

Department of Mathematics, University of Virginia, Charlottesville, VA 22904 _Email address_ : `ken.ono691@virginia.edu` _Email address_ : `hs7gy@virginia.edu` 

