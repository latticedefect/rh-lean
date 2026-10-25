# **ZETA ZEROS AND PROLATE WAVE OPERATORS** 

SEMILOCAL ADELIC OPERATORS 

Alain Connes, Caterina Consani and Henri Moscovici 

**Abstract. —** We integrate in the framework of the semilocal trace formula two recent discoveries on the spectral realization of the zeros of the Riemann zeta function by introducing a semilocal analogue of the prolate wave operator. The latter plays a key role both in the spectral realization of the low lying zeros of zeta–using the positive part of its spectrum–and of their ultraviolet behavior–using the Sonin space which corresponds to the negative part of the spectrum. In the archimedean case the prolate operator is the sum of the square of the scaling operator with the grading of orthogonal polynomials, and we show that this formulation extends to the semilocal case. We prove the stability of the semilocal Sonin space under the increase of the finite set of places which govern the semilocal framework and describe their relation with Hilbert spaces of entire functions. Finally, we relate the prolate operator to the metaplectic representation of the double cover of SL(2, R) with the goal of obtaining (in a forthcoming paper) a second candidate for the semilocal prolate operator. 

## **Contents** 

|1. Introduction. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|2|
|---|---|
|2. Cyclic pairs and associated prolate operators. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|6|
|3. Hardy-Titchmarsh transform: archimedean place. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|9|
|4. Semilocal case. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|16|
|5. Metaplectic representation in the Jacobi picture. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|24|
|References. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .|29|



> **2020 Mathematics Subject Classification. —** 11M06, 11M55, 22E46, 33D45, 34B20. 

> **Key words and phrases. —** Riemann zeta, semilocal trace formula, Sonin space, prolate operator, orthogonal polynomials, metaplectic representation, Jacobi matrix, infrared, ultraviolet. 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**2** 

## **1. Introduction** 

The difficulty of solving the Riemann Hypothesis (RH) is often primarily attributed to the infinite number of terms within the Euler product. 

**==> picture [288 x 25] intentionally omitted <==**

However, contrary to this widespread belief, there exists a property P (n), involving only the Euler factors for primes smaller than n, and whose validity for all n is equivalent to RH. This is derived from Weil’s positivity criterion which involves the quadratic form Qn defined using the RiemannWeil explicit formulas applied to test functions with support in the compact symmetric interval [ n[1][, n][]][.] Furthermore, the semilocal trace formula of [7] gives, for each n, a Hilbert space theoretic framework in which the Weil quadratic form Qn becomes the trace of a simple operator theoretic expression, thus offering a natural ground of exploration in order to attack RH. The present paper furthers the development of the operator-theoretic approach to RH by providing a unified framework that incorporates two recent discoveries related to the spectral realization of the zeros of the Riemann zeta function. 

On the one hand, the results of [9,10] show that the semilocal trace formula of [7] gives a conceptual explanation of Weil’s positivity for the archimedean place, the source of it being the Hilbert space representation of the scaling group. Moreover, in the same vein [11] shows that one can access to the infrared (low lying) part of the zeros of the Riemann zeta function using the scaling operator with periodic boundary conditions, restricted to the orthogonal of the radical of the Weil quadratic form. On the other hand the unusual ultraviolet behavior of the zeros of the Riemann zeta function found an unexpected spectral incarnation in [12] in terms of the negative eigenvalues of the classical prolate wave operator extended to the whole real line. 

In this paper we blend together these developments and go beyond the single archimedean place, using the semilocal framework of [7] which provides a canonical Hilbert space-operator theoretic stage in which the main players continue to make sense, and both the explicit formula and the radical of the Weil quadratic form have a conceptual meaning. 

The role of the prolate operator is crucial in both (infrared and ultraviolet) observed agreements with zeros of zeta. Its significance in [11] arises because the radical of the Weil quadratic form is given by the range of the map E defined on the Schwartz space S(R)[ev] 0[by the formula][ E][(][f][)(][u][) :=][ u][1][/][2][ �][f][(][nu][)][.] When applied to eigenfunctions ϕn of the prolate operator for positive eigenvalues, one generates extremely small eigenvalues of the Weil quadratic form restricted to functions with fixed compact support. The corresponding eigenfunctions ψn of the Weil quadratic form are reconstructed in [11] by Gram-Schmidt orthogonalization of E(ϕn). The semilocal form of the map E agrees with the canonical identification of the semilocal functions with functions on idele classes. The conceptual meaning of the map E will become clear in the semilocal formalism. The eigenfunctions ψn were used in [11] to condition the scaling operator with periodic boundary conditions. With this process we generated the low-lying zeros of the zeta function, while the ultraviolet behavior of the zeros remained out of reach. Thus the fact that the expected UV behavior is realized by the negative spectrum of the prolate operator suggests the tantalizing program of finding the semilocal analogue of the prolate operator. We expect that the use of such operator-theoretic tools in the semilocal case opens a way to handle Weil’s positivity as in [10]. In fact, the operator theoretic aspect of the present paper provides a more precise strategy for addressing the semilocal Weil positivity by comparing 

ZETA AND WAVE OPERATORS 

**3** 

the trace functional associated to the operator- which is automatically positive for a selfadjoint operator- with the Weil functional. The conditioning, by the radical of the Weil quadratic form, that worked for the scaling operator in the infrared case will be implemented automatically by the orthogonality of the positive and the negative part of the spectrum of the semilocal prolate operator, whose corresponding negative eigenspace[(1)] was identified in [12] to the Sonin space. 

Our approach involves reinterpreting the prolate operator to propose a candidate for its semilocal counterpart. This is done by placing at the forefront the scaling operator, whose semilocal version is well established in [7], as well as the Sonin space. 

The scaling operator S is the selfadjoint generator of the group of dilations in the Hilbert space L[2] (R)[ev] of square integrable even functions on the real line. The prolate operator admits a simple expression in terms of the operator S and the vector given by the function ξ(x) := e[−][πx][2] . This vector belongs to the domain of S[n] for any n, and the span of the S[n] ξ is L[2] (R)[ev] . We let N be the grading associated to the filtration coming from the linear span of polynomials p(S)ξ, with deg P ≤ n. Ignoring the delicate domain definition needed to obtain a selfadjoint operator, the prolate operator Wλ is given by the formal expression 

**==> picture [314 x 23] intentionally omitted <==**

Formula (2) is meaningful for any cyclic pair (D, ξ) given by a selfadjoint operator D acting in a Hilbert space H and a unit vector ξ ∈∩n∈NDomD[n] which is cyclic (i.e. such that the vectors p(D)ξ with p a polynomial, are dense in H). For any cyclic pair (D, ξ), the spectral theorem provides a canonical form (or diagonalization) in which D is represented as the multiplication by the variable s ∈ R in the Hilbert space H = L[2] (R, dµ) where dµ is the spectral measure defined by � f (s)dµ(s) := ⟨f (D)ξ|ξ⟩, and the cyclic vector ξ is the constant function 1. The theory of orthogonal polynomials for the measure dµ then provides the representation of D as a Jacobi matrix and of the grading operator N as a diagonal matrix. We recall these basic facts in section 2. It turns out that one can naturally associate to a cyclic pair a spectral triple (A, H, D) where H and D are unchanged while the algebra A := c0(N) acts via the grading operator N associated to the orthogonal polynomials of the spectral measure. The role of the spectral triple (A, H, D) is to understand algebraically the prolate operator as a perturbation of the operator −D[2] by the addition of an element of the algebra A. The spectral triple (A, H, D) of a cyclic pair is even (in the sense that it admits a Z/2Z-grading commuting with the algebra and anticommuting with D) if and only if the spectral measure dµ is even, i.e. invariant under s �→−s. Moreover such a Z/2Z-grading γ is unique if it exists. In the even case one obtains a Jacobi matrix representation for the prolate operator (proposition 2.4). 

In section 3 we describe in Theorem 3.1 the canonical form of the even cyclic pair associated to the scaling operator D = S and the cyclic vector ξ∞(x) = 2[1][/][4] e[−][πx][2] . The grading is given by the Fourier transform FeR acting in L[2] (R)[ev] . The isomorphism with the canonical form is given by the unitary 

**==> picture [318 x 14] intentionally omitted <==**

1. up to a finite dimensional possible discrepancy 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**4** 

which is the composition of the unitary transformation U : L[2] (R)[ev] → L[2] (R) 

**==> picture [152 x 26] intentionally omitted <==**

with the multiplication operator M(f )(s) := U(ξ∞)[−][1] (s)f (s) which is a unitary isomorphism M : L[2] (R) → L[2] (R, dm) for the probability measure dm(s) := (2π)[−][3] 2 |Γ([1] 4[+][is] 2[)][|][2][ds][on][R][.][The] unitary isomorphism V of (3) is the Hardy-Titchmarsh transform which, modulo normalizations, appears already in the paper [14, Theorem 1, p. 201]. Their original motivation was to construct self-reciprocal functions by conjugating the Fourier transform with the symmetry s �→−s. This puts in evidence the role of the evenness, i.e. the Z/2Z-grading, of the cyclic pair. The unitary isomorphism V transforms the Hermite functions into the orthogonal polynomials Pn for the measure dm and the scaling operator S into the multiplication by s. Moreover the prolate wave operator 

**==> picture [353 x 14] intentionally omitted <==**

becomes a special case of (2) and, in fact, of a general construction for orthogonal polynomials. More precisely, with N the grading operator N (Pn) := n Pn in L[2] (R, dm), one obtains 

**==> picture [332 x 23] intentionally omitted <==**

where s[2] is the operator of multiplication by the square of the variable in L[2] (R, dm). The right hand side of (5) is meaningful in the general context of orthogonal polynomials. We compute in section 3.4 the hermitian Jacobi matrix of the scaling operator S in the basis of orthogonal polynomials. Its diagonal elements are 0, while the non-zero matrix elements above the diagonal are Sn,n+1 = i�(n + 1/2)(n + 1). In section 3.5 we describe the two hermitian Jacobi matrices J± associated to the operators S[2] restricted to the eigenspaces of FeR for the eigenvalues ±1. Similarly we obtain the Jacobi matrices of the prolate operator Wλ. In section 3.6 we show that the zeros of the zeta function appear from the action of the scaling operator on the quotient by the range of the map E applied to the positive eigenspace of Wλ when λ →∞. 

Section 4 is devoted to the extension of the Hardy-Titchmarsh transform in the semilocal situation involving a finite set S of places of Q containing the archimedean one, and the analysis of the semilocal Sonin space. The semilocal version of Theorem 3.1 involves a new measure which, up to normalization, is given by the square of the absolute value of the restriction to the critical line of the product of local factors for the places in S. 

To state this result we need the following notation (see section 4.1). The ring of semilocal adeles is the product AS =[�] S[Q][v][,][the][semilocal][adele][class][space][is][the][quotient][X][S][:=][ A][S][/][Γ][,][where] 

**==> picture [338 x 26] intentionally omitted <==**

The semilocal idele class group CS := GL1(AS)/Γ acts on XS by multiplication and this action restricts to its maximal compact subgroup KS. One has a canonical isomorphism wS of the Hilbert space L[2] (XS )[K][S] with L[2] (R[∗] +[, d][∗][u][)][,][see][(42).][With][F][µ][:][L][2][(][R][∗] +[, d][∗][u][)][→][L][2][(][R][)][being][the][Fourier] transform for the multiplicative group R[∗] +[see][(17),][we][obtain][the][unitary][U][S][:=][F][µ][◦][w][S][.][Finally] 

ZETA AND WAVE OPERATORS 

**5** 

we let MS : L[2] (R) → L[2] (R, dmS) be the unitary given by 

**==> picture [409 x 36] intentionally omitted <==**

where the Lv are the local Euler factors. We then derive the following result 

**Theorem 1. —** (Proposition 4.1 and Proposition 4.2) Let S be a finite set of places with ∞∈ S, let RS be the maximal compact subring of[�] p∈S\{∞}[Q][p][,][and][f][∈][L][2][(][R][)][ev][.][Then][let][η][S][(][f][)][be][the] class of the function 1RS ⊗ f in L[2] (XS )[K][S] . 

- (i) One has 

**==> picture [363 x 32] intentionally omitted <==**

- (ii) Let the Fourier transform for Qp be normalized so that the function 1Zp is its own Fourier transform and let FS, acting in L[2] (XS), be induced by the tensor product of the local Fourier transforms. One has 

**==> picture [90 x 12] intentionally omitted <==**

- (iii) The unitary transformation VS := MS ◦ US : L[2] (XS )[K][S] → L[2] (R, dmS) gives the canonical form of the cyclic pair (D, ξ) where D := S and ξ = ξS := ηS(ξ∞). 

- (iv) The cyclic pair (S, ξS) is even and the Z/2Z grading is given by the Fourier transform FS which becomes the symmetry s �→−s under the unitary transformation VS. 

The computation of the coefficients of the hermitian Jacobi matrix of the cyclic pair for a general S as above is deferred to a forthcoming paper. In order to analyse the semilocal Sonin spaces we introduce the dual Hardy-Titchmarsh transform in section 4.4. In the case of the single archimedan place this transform was introduced by J-F. Burnol in connection with the work of L. de Branges. The main result of this section is the construction of a hilbertian[(2)] isomorphism θS : L[2] (R)[ev] → L[2] (XS)[K][S] which connects together the semilocal Sonin spaces: 

**Theorem 2. —** Let S be a finite set of places with ∞∈ S and λ > 0. Then the map θS induces a hilbertian isomorphism of the Sonin spaces θS : Sλ(R, e∞) → Sλ(XS , α) where α is the normalized character. 

This result suggests that the obtained invariantly defined Sonin space should, when suitably equiped with a prolate type operator, play the role of the sought for Weil cohomology. In fact we observed in [12] that, in the case of the single archimedean place, the Sonin space corresponds (up to a finite dimensional possible discrepancy) to the negative part of the spectrum of the prolate operator and this gives another constraint in the search of the semilocal analogue of the prolate operator. Moreover the results of [13] suggest a strong relation between orthogonal polynomials-which play a key role in the semilocal case- and reproducing kernels commuting with differential operators. Another conceptual point of view on the prolate operator is obtained in section 5. We show that the prolate operator admits (still at the formal algebraic level) a description as an element of the enveloping algebra of the Lie algebra of SL2(R) through the metaplectic representation of the 

2. We use the term “hilbertian" to denote the underlying topological vector space structure of a Hilbert space 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**6** 

double cover of SL2(R). We compare this description of the prolate operator with Theorem 3.1 in section 5.2. We show that the generators of the metaplectic representation make sense in the context of cyclic pairs i.e. equivalently of orthogonal polynomials. We prove (Theorem 5.2) that the discrepency coefficients dn vanish precisely in the situation of Theorem 3.1 and their vanishing determines uniquely the cyclic pair (S, ξ∞), the associated moments and the representation. In a forthcoming paper we shall develop the role of the Weil representation [20] of the metaplectic cover of the algebraic group SL2(AS) in the semilocal context, thereby introducing a second potential candidate for the semilocal prolate operator. 

## **2. Cyclic pairs and associated prolate operators** 

In this section we give a general construction starting from a pair (D, ξ) of a selfadjoint operator D acting in a Hilbert space H and a unit vector ξ ∈∩n∈N Dom D[n] . We assume that H is infinite dimensional and that ξ is a cyclic vector, i.e. that the linear span of the vectors D[j] ξ for j ∈ N is dense in H. Given such a pair we let En ⊂ H be the linear span of the vectors D[j] ξ for j ≤ n. They are finite dimensional subspaces of H and dim En = n + 1, since the vectors D[j] ξ are linearly independent. One has by construction D(En) ⊂ En+1 and the general situation is described as follows by the spectral theorem. 

**Theorem 2.1. —** Let (D, ξ) be a cyclic pair as above. 

- (i) There exists a probability measure µ on R and a unitary isomorphism U : H → L[2] (R, dµ) which transforms D in the operator of multiplication by the variable s ∈ R and the vector ξ in the constant function equal to 1. 

- (ii) Under the isomorphism U the subspace En becomes the space of polynomials of degree ≤ n. 

- (iii) The spectral measure � f (s)dµ(s) := ⟨f (D)ξ|ξ⟩ is a complete invariant of the cyclic pair. 

Theorem 2.1 gives the canonical form of a cyclic pair (D, ξ). One can then apply the general theory of orthogonal polynomials and obtain an orthonormal basis (ξj) where ξ0 = ξ and En is the span of the ξj for j ≤ n. One then considers the number operator N which is diagonal in the orthonormal basis (ξj) and such that Nξj := jξj. 

**Definition 2.2. —** Let (D, ξ) be a cyclic pair. The formal prolate operator ω(D, ξ, λ) is the operator 

**==> picture [124 x 13] intentionally omitted <==**

This definition is formal inasmuch as it does not give precisely the domain of the operator. We shall see in section 3 that the standard prolate differential operator Wλ is a special case of definition 2.2. It is clear in that case that the obtained formal operator is symmetric and finding the relevant selfadjoint extension is delicate. 

**Definition 2.3. —** Let (D, ξ) be a cyclic pair. A Z/2-grading γ is a unitary of square 1, γ[2] = 1, γ = γ[∗] such that γD = −Dγ and γξ = ξ. A cyclic pair is even if it admits a Z/2-grading. 

**Proposition 2.1. —** A cyclic pair is even iff the spectral measure µ of Theorem 2.1 is invariant under s �→−s. The Z/2-grading is unique (if it exists) and is equal to γ = exp(iπN ). 

ZETA AND WAVE OPERATORS 

**7** 

Proof. — Assume that the measure µ of Theorem 2.1 is invariant under s �→−s. Let γ(f )(s) := f (−s) for all f ∈ L[2] (R, dµ). One has γ[2] = 1 and γ is unitary by invariance of the measure. By construction γ anticommutes with the multiplication by s and one has γξ = ξ where ξ(s) = 1, ∀s. Using the unitary isomorphism U : H → L[2] (R, dµ) of Theorem 2.1 one obtains a Z/2-grading for (D, ξ). Conversely let γ be a Z/2-grading for (D, ξ). Then the spectral measure is invariant under s �→−s, since one has 

**==> picture [366 x 25] intentionally omitted <==**

Let us show the uniqueness of the Z/2-grading. Let γ[′] be another Z/2-grading. Then the product u = γγ[′] commutes with D and fulfills uξ = ξ. Thus one has uD[j] ξ = D[j] ξ for all j ∈ N and since ξ is cyclic one obtains u = 1 and hence γ[′] = γ. Let us show that γ = exp(iπN ). One has γD[j] ξ = (−1)[j] D[j] ξ. This shows that the subspaces En (span of the D[j] ξ for j ≤ n) are globally invariant under γ and that they decompose as the eigenspaces En[±][generated][respectively][by][the] D[j] ξ for j ≤ n, j even and j odd. The Gram–Schmidt orthonormalization process thus takes place independently in En[±][yielding][the][orthonormal][basis][ξ][j][where][ξ][j][∈][E] n[±][according][to][the][parity][of][j][.] It follows that γ = exp(iπN ). 

**2.1. Spectral triple of a cyclic pair. —** Let (D, ξ) be an even cyclic pair and γ the Z/2grading. proposition 2.1 suggests to consider the even spectral triple (A, H, D) where the C[∗] -algebra A := c0(N) of sequences vanishing at ∞ acts as follows in the Hilbert space H of the cyclic pair: 

**==> picture [316 x 12] intentionally omitted <==**

**Proposition 2.2. —** Let (D, ξ) be a cyclic pair, and A := c0(N) act in H by (8). Then (A, H, D) is a spectral triple and the commutators [D, f ] make sense and are bounded for any f ∈ cc(N) ⊂ c0(N). 

Proof. — Let f ∈ cc(N), it is by construction a finite linear combination of the delta functions δj(k) := 0 for k = j and δj(j) = 1. The action (8) of δj in H is the rank one operator |ξj⟩⟨ξj|, and its commutator with D makes sense since ξj ∈ DomD and it is equal to the bounded operator |Dξj⟩⟨ξj| −|ξj⟩⟨Dξj|. Thus the commutators [D, f ] are finite rank operators for any f ∈ cc(N) ⊂ c0(N). 

One has Dξj ∈ Ej+1 for all j and ⟨Dξn|ξk⟩ = 0 for k < n − 1 using D = D[∗] . Thus one has 

**==> picture [322 x 12] intentionally omitted <==**

where one can fix by induction the phase of the orthonormal vectors ξn in such a way that the non-zero scalars an := ⟨Dξn|ξn+1⟩ are positive. Let f ∈ cc(N), one has f =[�] f (j)δj and 

**==> picture [468 x 96] intentionally omitted <==**

⟨ξk+1|T (j)ξk⟩ = ⟨ξk+1|ξj+1⟩⟨ξj|ξk⟩−⟨ξk+1|ξj⟩⟨ξj+1|ξk⟩ = δ(j − k) 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**8** 

so that 

**==> picture [136 x 21] intentionally omitted <==**

and one obtains the inequalities 

**==> picture [244 x 16] intentionally omitted <==**

which gives 

**==> picture [440 x 18] intentionally omitted <==**

and 

**==> picture [393 x 13] intentionally omitted <==**

We now compute the spectral distance function on N associated to the spectral triple (A, H, D). 

**Proposition 2.3. —** Let φ(n) :=[�] 0≤j≤n[a][−] j[1] ∈ R+. The spectral distance function of the spectral triple (A, H, D) of proposition 2.2 is equivalent to the distance d(n, m) := |φ(n) − φ(m)|, more precisely 

**==> picture [369 x 23] intentionally omitted <==**

Proof. — By construction one has aj > 0 so that the map φ is strictly increasing and d(n, m) := |φ(n) − φ(m)| defines a distance function on N. The distance d(n, m) is given by 

**==> picture [292 x 13] intentionally omitted <==**

and thus (11) follows from (10). 

**2.2. Jacobi matrix of the prolate operator of a cyclic pair. —** At the formal level, i.e. ignoring the issue of selfadjointness of D, an even cyclic pair is determined by the sequence (an) which gives the Jacobi matrix of the operator D in the basis (ξn) by (9) while no longer assuming that the an are real. 

**==> picture [180 x 80] intentionally omitted <==**

One can then determine a Jacobi matrix representation for the formal prolate operator of Definition 2.2. This operator commutes with the grading γ and thus is the direct sum of its restriction to the eigenspaces H[±] := {ξ ∈ H | γξ = ±ξ}. These subspaces are generated by the vectors ξn where the parity of n is fixed. Indeed the square of the matrix of D is of the form (for n = 5) 

**==> picture [344 x 79] intentionally omitted <==**

ZETA AND WAVE OPERATORS 

**9** 

and its restrictions to H[±] are Jacobi matrices of the general form 

**==> picture [456 x 53] intentionally omitted <==**

We now give the matrix description of the formal prolate operator of Definition 2.2. 

**Proposition 2.4. —** The formal prolate operator of Definition 2.2 restricted to H[±] is represented by the Jacobi matrices J[±] whose matrix coefficients are 0 except those given by 

**==> picture [401 x 16] intentionally omitted <==**

**==> picture [420 x 16] intentionally omitted <==**

Proof. — This follows from Definition 2.2 and the computation of the matrix for the restriction of D[2] to H[±] . 

## **3. Hardy-Titchmarsh transform: archimedean place** 

This section contains a detailed proof of the following theorem. 

**Theorem 3.1. —** Let hn be the normalized Hermite functions. 

- (i) One has U(h0) = 2[−][3] 4 π[−] 2[1] L∞([1] 2[−][is][)][where][L][∞][(][z][) :=][ π][−][z/][2][Γ(][z/][2)][is][the][Euler][factor][at][the] archimedean place. 

- (ii) The functions U(h2n) are of the form U(h2n)(s) = (−1)[n] Pn(s)U(h0)(s) where the Pn(s) are polynomials of the same parity as n and which are orthogonal (and normalized) for the probability measure dm(s) := (2π)[−][3] 2 |Γ([1] 4[+][is] 2[)][|][2][ds][on][R][.] 

- (iii) The map M : L[2] (R) → L[2] (R, dm), M(f )(s) := U(h0)[−][1] (s)f (s) is a unitary isomorphism. 

- (iv) The unitary isomorphism M ◦ U : L[2] (R)[ev] → L[2] (R, dm) transforms the Hermite functions h2n into the orthogonal polynomials (−1)[n] Pn and the operator S into the multiplication by s. 

- (v) Let N be the grading operator N (Pn) := n Pn in L[2] (R, dm). One has 

**==> picture [362 x 23] intentionally omitted <==**

where s[2] is the operator of multiplication by the square of the variable in L[2] (R, dm). 

By construction the Hermite functions hn are themselves of the form hn(x) = Hn(x)h0(x) where the Hn are orthogonal (and normalized) polynomials. Since the Fourier transform Fµ does not preserve the product of functions nor their polynomial nature, Theorem 3.1 is by no means a consequence of the construction of the Hermite functions. The operator U ◦ S ◦ U[∗] is the multiplication by s while the Hermite operator gives the grading. The main result is that, due to the functional equation Γ(x + 1) = xΓ(x) of the Γ-function one has natural orthogonal polynomials governing the functions U(h2n) where the hn are the normalized Hermite functions. 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**10** 

## **3.1. Notation. —** 

**3.1.1.** FeR : L[2] (R)[ev] → L[2] (R)[ev] . — The Fourier transform FeR : L[2] (R) → L[2] (R) 

**==> picture [322 x 25] intentionally omitted <==**

restricts to the subspace L[2] (R)[ev] ⊂ L[2] (R) of even functions. 

**3.1.2.** w∞ : L[2] (R)[ev] → L[2] (R[∗] +[, d][∗][u][)][.][—][The][Haar][measure][of][the][multiplicative][group][R][∗] +[of] positive real numbers is d[∗] u := du/u. The map w∞ is defined by 

**==> picture [318 x 15] intentionally omitted <==**

**3.1.3.** Fµ : L[2] (R[∗] +[, d][∗][u][)][ →][L][2][(][R][)][.][—][The][Fourier][transform][for][the][multiplicative][group][R][∗] +[is] 

**==> picture [308 x 26] intentionally omitted <==**

**==> picture [470 x 47] intentionally omitted <==**

**3.2. Canonical form of the scaling operator. —** We let H := x∂x and S := −i(H +[1] 2[)][acting] in the Hilbert space L[2] (R)[ev] as unbounded operators. By construction S is the selfadjoint generator of the scaling unitary transformations 

**==> picture [234 x 14] intentionally omitted <==**

We let ξ∞ = h0 ∈ L[2] (R)[ev] be the vector of norm 1 given by 

**==> picture [160 x 15] intentionally omitted <==**

One has 

**==> picture [386 x 60] intentionally omitted <==**

We define the unitary transformation 

where the measure dm is |U(h0)|[2] ds 

**Proposition 3.1. —** (i) The unitary transformation V := M ◦ U : L[2] (R)[ev] → L[2] (R, dm) gives the canonical form of the cyclic pair (S, ξ∞)) where S := −i(H +[1] 2[)][and][ξ][∞][=][ h][0][.] 

(ii) The cyclic pair (S, ξ∞) is even and the (unique) grading γ is equal to the Fourier transform FeR : L[2] (R)[ev] → L[2] (R)[ev] . 

Proof. — (i) The conjugate of S by U is the multiplication by the variable s since 

**==> picture [360 x 26] intentionally omitted <==**

This remains true when conjugating by V, while by construction V(ξ∞) is the constant function V(ξ∞)(s) = 1. 

ZETA AND WAVE OPERATORS 

**11** 

(ii) The vector ξ∞ = h0 is invariant under FeR and this transformation is unitary of square 1 and anticommutes with S, thus the result follows from proposition 2.1. 

**3.3. Number operator** N **. —** We relate the number operator N of the cyclic pair (S, ξ∞) with the Hermite differential operator H = −∂[2] + (2πq)[2] . 

**Proposition 3.2. —** (i) The number operator N of the cyclic pair (S, ξ∞) is given by 

**==> picture [321 x 23] intentionally omitted <==**

(ii) The eigenfunctions of N are the even Hermite functions h2n ∈ L[2] (R)[ev] where 

**==> picture [368 x 33] intentionally omitted <==**

Proof. — The Hermite functions (21) are eigenfunctions for the operator H and give the orthonormal basis of eigenfunctions for the restriction of H to L[2] (R)[ev] and the eigenvalues are 2π(4n + 1). The subspace En ⊂ L[2] (R)[ev] linear span of the vectors S[j] ξ∞ for j ≤ n is formed of the even functions e[−][πx][2] P (x) where P (x) is an even polynomial of degree ≤ 2n. It coincides with the linear span of the functions h2j , 0 ≤ j ≤ n. Thus one obtains (i) and (ii). 

As a corollary we get equation (14) of Theorem 3.1. 

**Corollary 3.2. —** 

**==> picture [362 x 23] intentionally omitted <==**

Proof. — One has by (4) 

**==> picture [309 x 28] intentionally omitted <==**

which gives (22) using (20) since V ◦ S ◦ V[∗] is given by multiplication by s by proposition 3.1. 

**3.4. Jacobi matrix for** S **. —** This section should be compared, for the formulas of the tridiagonal matrix, with [16, Section 8] (formulas based on Hermite series). We let 

**==> picture [360 x 34] intentionally omitted <==**

**Proposition 3.3. —** (i) The polynomials Pm are orthonormal polynomials with respect to the probability measure (2π)[−][3][/][2] |Γ � 14[−][i][x] 2 � |[2] dx on the line. 

- (ii) The matrix acting on column vectors[(3)] of the operator of multiplication by x in the basis of the Pm is the hermitian Jacobi matrix with 0 on the diagonal and αn = 2[i] �(2n + 1)(2n + 2) in the upper diagonal. 

> 3. The matrix with entries ⟨xPn, Pm⟩ is the transposed matrix 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**12** 

Proof. — (i) The transform V(h2m) by the unitary V := M ◦ U : L[2] (R)[ev] → L[2] (R, dm) is given by the polynomial (−1)[m] Pm as one gets using the equality 

**==> picture [366 x 27] intentionally omitted <==**

and the functional equation for Γ(z). The polynomial P0 = 1 gives the normalization. The orthonormality then follows from unitarity of V. (ii) Using Fµ ◦ w the operator H +[1] 2[corresponds][to][the][multiplication][by][ix][,][thus][it][is][enough][to] determine the coefficient of x[2][n][+2] e[−][πx][2] in (H + 2[1][)][h][2][n][.][The][term][of][highest][degree][in][h][2][n][is] 

**==> picture [119 x 16] intentionally omitted <==**

When applying the operator H = x∂x to e[−][πx][2] x[k] one gets 

**==> picture [172 x 16] intentionally omitted <==**

Thus the coefficient of x[2][n][+2] e[−][πx][2] in (H + 2[1][)][h][2][n][is][(][−][2][π][) 2][2][n][+][ 1] 4 (2n)![−] 2[1] π[n] while in h2n+2 it is 2[2][n][+2+][ 1] 4 (2n + 2)![−][1] 2 π[n][+1] . Thus for this highest term one has (H +[1] 2[)][h][2][n][∼][c][n][h][2][n][+2][for] 

**==> picture [392 x 23] intentionally omitted <==**

which gives, using the orthonormal property of the hn, the equality 

**==> picture [345 x 23] intentionally omitted <==**

To check the signs one takes the simplest case, one has 

**==> picture [296 x 28] intentionally omitted <==**

so that (H + 2[1][)][h][0][=][−] √[1] 2[h][2][.][For][m][=][1][one][has][P][1][(][x][)][=][i] √2 x. Thus xP0 = − √[i] 2[P][1][.][From][(25)] we thus obtain that the matrix of the multiplication by x, acting on column vectors is of the form 

**==> picture [257 x 114] intentionally omitted <==**

i.e. that one has for all n 

**==> picture [373 x 23] intentionally omitted <==**

so that the component of xPn on Pn+1 is − 2[i] �(2n + 1)(2n + 2). 

ZETA AND WAVE OPERATORS 

**13** 

We show in proposition 3.4 below that for the cyclic pair corresponding to the archimedean place, the spectral distance is equivalent to the metric induced on N[∗] ⊂ R[∗] +[by][the][invariant][metric][of][the] Lie group R[∗] +[.] 

**Proposition 3.4. —** The spectral metric for the cyclic pair (S, ξ∞) of proposition 3.1 is equivalent to the metric induced on N[∗] ⊂ R[∗] +[by][the][invariant][metric][of][the][Lie][group][R][∗] +[.] 

Proof. — The sequence (an) of (9), obtained after a change of phase in the orthonormal basis, is given by an = �(n +[1] 2[)(][n][ + 1)][.][For][n >][ 0][one][has] 

**==> picture [138 x 24] intentionally omitted <==**

which shows that the metric induced on N[∗] ⊂ R[∗] +[by][the][invariant][metric][of][the][Lie][group][R][∗] +[is] equivalent to the metric d(n, m) := |φ(n) − φ(m)| of proposition 2.3. In turns this latter metric is equivalent to the spectral metric by proposition 2.3. 

**3.5. Jacobi matrix of the prolate operator. —** We now determine the two Jacobi matrices given by the restrictions Wλ[±][of][the][prolate][operator][(2)][to][the][even][and][odd][subspaces][H][±][as][in] proposition 2.4. In fact one could compute directly these Jacobi matrices in the basis of Hermite functions and compare with [16, Section 8] (formulas based on Hermite series). The Jacobi matrix Wλ[+][is][of][the][following][form] 

**==> picture [336 x 94] intentionally omitted <==**

For a Jacobi matrix J, we use the notation an, n ≥ 0 for the coefficients Jn,n+1 = Jn+1,n, and bn, n ≥ 0 for the diagonal, i.e. bn = Jn,n. 

**Proposition 3.5. —** The coefficients of the Jacobi matrix of the prolate operator Wλ[+][are][given][by] 

**==> picture [445 x 23] intentionally omitted <==**

In the odd case, i.e. for Wλ[−][,][they][are] 

**==> picture [451 x 24] intentionally omitted <==**

Proof. — This follows from (22) combined with proposition 2.4 applied to the coefficients αn = 2i �(2n + 1)(2n + 2) determined in proposition 3.3. 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**14** 

**3.6. Link with the map** E **and zeta. —** In [11] we exhibited minuscule eigenvalues of the quadratic form associated to the Weil explicit formulas restricted to test functions supported in a fixed compact interval. The corresponding eigenfunctions were constructed using the image through the map E of the positive spectrum of the prolate operator Wλ. We used these functions to condition the canonical spectral triple of the circle in such a way that they belong to the kernel of the perturbed Dirac operator and obtained the low lying zeros of the Riemann zeta function. For λ →∞ the eigenfunctions for positive eigenvalues of Wλ are approximated by the eigenfunctions of the operator H = −∂[2] + (2πq)[2] . The latter eigenfunctions are the Hermite functions {h2n}. 

Following [8, Proposition 2.24] we now explain in which sense the conditioning of the scaling operator by E({h2n}), performed by taking a quotient (in place of an orthogonal complement as above) relates to the zeros of zeta. 

Let S(R)[ev] 0[be][the][subspace][of][the][even][part][of][the][Schwartz][space][S][(][R][)][obtained][by][imposing][the] two conditions f (0) = f[�] (0) = 0. We describe simple linear combinations of the functions h2m which belong to S(R)[ev] 0[and][then][compute][their][image][under][the][map][F][µ][ ◦][E][,][where] 

**==> picture [176 x 25] intentionally omitted <==**

The Fourier transform FeR(h2m) is (−1)[m] h2m and thus the two conditions f (0) = f[�] (0) = 0 are fulfilled by the two families of functions 

**==> picture [470 x 95] intentionally omitted <==**

1 In the odd case one has h2(x)/h2(0) = e[−][πx][2][ �] 4πx[2] − 1�. The coefficient of πx[2] e[−][πx][2] ((4ℓ + 2)!) 2 in h4ℓ+2 −[h][4] h[ℓ] 2[+2] (0)[(0)][h][2][is] 

**==> picture [439 x 79] intentionally omitted <==**

thus one has 

We now relate the Fourier transform Fµ(w∞(ψℓ[±][))][to][the][polynomials][(23).] 

**Lemma 3.3. —** (i) The Fourier transform Fµ(w∞(ψℓ[±][))][is][equal][to][the][product][of][the] archimedean local factor π[−][z] 2 Γ � z2 � at z =[1] 2[−][is][,][by][the][following][polynomials] 

**==> picture [383 x 34] intentionally omitted <==**

ZETA AND WAVE OPERATORS 

**15** 

which is even, divisible by 4[1][+][ s][2][,][and][with][real][coefficients][and] 

**==> picture [371 x 73] intentionally omitted <==**

which is odd, divisible by[1] 4[+][ s][2][,][and][with][purely][imaginary][coefficients.] (ii) One has 

**==> picture [418 x 27] intentionally omitted <==**

Proof. — (i) The formulas (32) and (33) follow directly from (30) and (31) together with (24). The divisibility by[1] 4[+][ s][2][follows][from][the][equality] 

**==> picture [268 x 26] intentionally omitted <==**

It follows from (30) and (31) that Pℓ[±][(][i/][2)][=][0][and][the][parity][of][the][polynomial][P] ℓ[ ±] then shows that it is divisible by[1] 4[+][ s][2][.] (ii) This follows since (34) uniquely specifies the required correction of the rescaled polynomials Pm to make them divisible by[1] 4[+][ s][2][without][altering][their][parity.] 

The Riemann-Landau Ξ function 

**==> picture [347 x 24] intentionally omitted <==**

is entire, of Hadamard order one, even and real-valued for real s, and one has 

**==> picture [293 x 29] intentionally omitted <==**

where[1][runs][through][the][zeros][of][zeta][with][positive][imaginary][part.] 2[+][ iα] Let then P[±][R][±][The next proposition shows that] ℓ[(][s][) =][ −][1] 2[(] 4[1][+][s][2][)][R] ℓ[±][(][s][)][ define the polynomials] ℓ[(][s][)][.] these polynomials give the factorization of Fµ(E(ψℓ[±][))][as][a][multiple][of][the][Ξ][function,][and][that][all] polynomial multiples of Ξ are obtained in this way. We let H≤1 be the Hadamard topological ring of entire functions of order ≤ 1. 

**Proposition 3.6. —** (i) One has the equality 

**==> picture [132 x 15] intentionally omitted <==**

> (ii) The spectrum of the operator of multiplication by s in the quotient of H≤1 by the closure of the subspace spanned by the Fµ(E(ψℓ[±][))][is][the][set][of][s][∈][C][such][that][1] 2[+][ is][is][a][non-trivial] zero of zeta. 

Proof. — This follows from Lemma 3.3, as in [8, Proposition 2.24]. 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**16** 

## **4. Semilocal case** 

**4.1. Notations. —** Let S be a finite set of places, ∞∈ S, and AS the locally compact ring 

**==> picture [268 x 25] intentionally omitted <==**

This ring contains Q as a subring using the diagonal embedding. Let QS denote the subring of Q given by rational numbers whose denominator only involves primes p ∈ S. In other words, 

**==> picture [315 x 12] intentionally omitted <==**

The group Γ := Q[∗] S[of][invertible][elements][of][the][ring][Q][S][is][of][the][form] 

**==> picture [369 x 13] intentionally omitted <==**

The semilocal adèle class space XS is by definition the quotient 

**==> picture [267 x 12] intentionally omitted <==**

and we let πS : AS → XS be the canonical projection. The module extends to a multiplicative map | • |S from the ring AS =[�] v∈S[Q][v][to][R][+] 

**==> picture [298 x 16] intentionally omitted <==**

and by construction this map passes to the quotient XS = AS/Γ. The groups 

**==> picture [342 x 26] intentionally omitted <==**

act naturally by multiplication on the quotient XS and the orbit of 1 ∈ AS gives an embedding CS → XS. The complement of CS in XS is of measure zero for the product of the Haar measures of the additive groups of the local fields (which is preserved by the action of the countable group Γ). Using the Radon-Nikodym derivative of the Haar measures of the multiplicative groups with respect to the Haar measure of the additive groups, one obtains a unitary identification 

**==> picture [292 x 13] intentionally omitted <==**

(see [8] Proposition 2.30). We also recall (see [8, Eqs. (2.223) and (2.239)] that CS is a modulated locally compact group with module 

**==> picture [345 x 26] intentionally omitted <==**

which is (non-canonically) isomorphic to R[∗] +[×][ K][S][,][where][K][S][is][the][kernel][of][Mod][S][.] 

**4.2. Semilocal Hardy-Titchmarsh transform. —** We extend the formulas (18) and (19) to the semilocal case. We use the notation of section 4.1. 

Let S be a finite set of places, ∞∈ S, let RS be the maximal compact subring of[�] p=∞[Q][p][.][For] f ∈ L[2] (R)[ev] let ηS(f ) be the class of the function 1RS ⊗ f in L[2] (XS). More precisely one has, ignoring the summation over ±1 since f is even, and letting Γ+ := Γ ∩ Q+, 

**==> picture [332 x 26] intentionally omitted <==**

ZETA AND WAVE OPERATORS 

**17** 

The restriction of ηS(f ) to the fundamental domain F = RS[∗][×][ R][∗] +[of][the][action][of][Γ][on][ GL][1][(][A][S][) =] �p∈S[GL][1][(][Q][p][)][is][R] S[∗][-invariant][and,][since][1][R] S[⊗][f][vanishes][on][γ][(1][ ×][ u][)][unless][γ][∈][Z][.][One][has] 

**==> picture [136 x 27] intentionally omitted <==**

It follows that 

**==> picture [297 x 12] intentionally omitted <==**

where 

**==> picture [306 x 27] intentionally omitted <==**

**Proposition 4.1. —** Let f ∈ L[2] (R)[ev] . Then with Lp(z) = (1 − p[−][z] )[−][1] for z ∈ C, (i) One has 

**==> picture [357 x 31] intentionally omitted <==**

(ii) Let λ > 0. One has ηS(Pλ) ⊂ Pλ[S][where][P] λ[ S][is][the][subspace][of][L][2][(][X][S][)][K][S][of][functions][with] support in {x | |x| ≤ λ}. 

(iii) Let the Fourier transform for Qp be normalized so that the function 1Zp is its own Fourier transform and let FS, acting in L[2] (XS), be induced by the tensor product of the local Fourier transforms. One has 

**==> picture [90 x 11] intentionally omitted <==**

(iv) One has ηS(P[�] λ) ⊂ P[�] λ[S][where] P[�] λ and P[�] λ[S][are][the][images][of][P][λ][, P] λ[ S][by][the][Fourier][transform.] 

Proof. — (i) For simplicity we consider the case of S = {p, ∞}. Then one has 

**==> picture [180 x 23] intentionally omitted <==**

Indeed, one has 

**==> picture [478 x 66] intentionally omitted <==**

(ii) The module |x| is equal to 1 on principal ideles and hence on elements γ ∈ Γ = {±[�] p[n] v[v] | nv ∈ Z}. Thus |x| makes sense on XS = ([�] Qv) /Γ and so does Pλ[S][.][Let][f][∈][P][λ][and][η][S][(][f][)][be][the][class] of the function 1RS ⊗ f in L[2] (XS ). Let x = (y, u) ∈ RS × R with |x| > λ. One has 

**==> picture [212 x 12] intentionally omitted <==**

(iii) This follows since 1RS is its own Fourier transform. 

(iv) Follows from (ii) and (iii). 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**18** 

We let US := Fµ ◦ wS and MS : L[2] (R) → L[2] (R, dmS) the unitary given by 

**==> picture [407 x 36] intentionally omitted <==**

We let KS be the kernel of the module CS → R[∗] +[and][denote][by][S][the][generator][of][the][scaling] action of GL1(R)+ ⊂ GL1(AS) =[�] p∈S[GL][1][(][Q][p][)][on][L][2][(][X][S][)][K][S][.] 

**Proposition 4.2. —** (i) The unitary transformation VS := MS ◦US : L[2] (XS )[K][S] → L[2] (R, dmS) gives the canonical form of the cyclic pair (D, ξ) where D := S and ξ = ξS := ηS(ξ∞). 

(ii) The cyclic pair (S, ξS) is even and the grading is given by the Fourier transform FS which becomes the symmetry s �→−s under the unitary transformation VS. 

Proof. — (i) The unitary US : L[2] (XS)[K][S] → L[2] (R) is an isomorphism and transforms the operator S into the multiplication by the variable s as in the proof of proposition 3.1. By (47) applied to ξ∞ one has 

**==> picture [406 x 31] intentionally omitted <==**

**==> picture [160 x 12] intentionally omitted <==**

Thus VS : L[2] (XS )[K][S] → L[2] (R, dmS) is an isomorphism which transforms the operator S into the multiplication by the variable s and the vector ξS into the constant function 1. (ii) One checks directly that the Fourier transform FS anticommutes with S. It fixes the vector ξ by proposition 4.1. The uniqueness of the grading shows that the Fourier transform FS becomes the symmetry s �→−s under the unitary transformation VS. 

We let ιS : L[2] (R, dm) → L[2] (R, dmS ) be the identity map ιS(f )(s) := f (s), ∀s ∈ R. 

**Proposition 4.3. —** (i) The map ιS is bounded with bounded inverse. 

(ii) One has the following commutative diagram: 

**==> picture [304 x 58] intentionally omitted <==**

Proof. — (i) This follows since the function[�] p∈S\{∞}[L][p][(] 2[1][−][is][)][is][bounded][with][bounded][inverse,] so that the Radon-Nikodym derivatives dm/dmS and dmS/dm are both bounded. (ii) This follows from (47). 

**4.3. Semilocal Hermite operator. —** Let S be a finite collection of places (including the archimedean one) and (S, ξS) the cyclic pair of proposition 4.2. As in section 2, the associated Hermite operator NS is defined as the grading operator associated with the filtration (En) of the Hilbert space L[2] (XS )[K][S] by the subspaces generated by the iterates S[j] ξ, 0 ≤ j ≤ n 

**Theorem 4.1. —** 1. For S = {∞} the semilocal Hermite operator NS is the restriction of the harmonic oscillator to L[2] (R)[ev] . 

ZETA AND WAVE OPERATORS 

**19** 

2. The eigenfunctions of the semilocal Hermite operator NS are elements of L[2] (XS)[K][S] of the form ηS(Pn[S][(][x][)][e][−][πx][2][)][,][where][P] n[ S][are][polynomials][obtained][by][orthonormalization][and][induc-] tion. 

3. The matrix of S in the above orthonormal basis of L[2] (XS)[K][S] , is a Jacobi hermitian matrix. 

Proof. — 1. See proposition 3.2. 2. One has ξS = 2[1][/][4] ηS(e[−][πx][2] ) and the operator S = −i(H + 2[1][)][acts][as][scaling][on][the][archimedean] variable. The subspaces En[S][⊂][L][2][(][X][S][)][K][S][are][obtained][by][iteration][of][the][operator][S][applied][to][the] function ηS(e[−][πx][2] ) and the scaling operator commutes with ηS. Thus En[S][is][the][image][by][η][S][of][the] space of products P (x)e[−][πx][2] where P is an even polynomial of degree ≤ 2n. Since ηS is not unitary the orthogonalisation process delivers polynomials Pn[S][which][depend][upon][S][.] 3. Follows from (9), i.e. the general theory of orthogonal polynomials. 

Thus we have reached a candidate for the analogue of the Hermite operator in the semilocal case and also for the prolate operator as in Definition 2.2: 

**==> picture [128 x 23] intentionally omitted <==**

- **Remark 4.2. —** (i) Due to the non-unitary nature of ηS one has NS ◦ ηS = ηS ◦ N∞ unless S = {∞} but the filtrations associated to the subspaces N ≤ n correspond to each other by the map ηS as shown in Theorem 4.1 (ii). 

- (ii) Let | • |S : XS = AS/Γ → R+ be the module as in (40). Another guess for the semilocal analogue of the Hermite operator is to express the latter when S = {∞} in terms of a sum of the multiplication by |x|[2] S[and][its][conjugate][under][the][Fourier][transform.] 

- (iii) Note that unless S = {∞} one has 

**==> picture [294 x 13] intentionally omitted <==**

Indeed, taking S = {p, ∞} for simplicity, one has for f an even function 

**==> picture [222 x 25] intentionally omitted <==**

the image of the l.h.s. of (50) under the map wS is the function u[2] Ep(f )(u), while the image of the r.h.s. of (50) under the map wS is Ep(| • |[2] f ) which evaluated at u gives the different expression 

**==> picture [98 x 25] intentionally omitted <==**

**4.4. The dual Hardy-Titchmarsh transform. —** We let as above S be a finite set of places containing ∞, and US := Fµ ◦ wS. We let 

**==> picture [293 x 30] intentionally omitted <==**

**20** ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

ds ds and consider the Hilbert space L[2][�] R, |ES(s)|[2] �. We let βS : L[2] (R) → L[2][�] R, |ES((s)|[2] � be the unitary given by 

**==> picture [320 x 34] intentionally omitted <==**

**Definition 4.3. —** The dual Hardy-Titchmarsh transform is the unitary 

**==> picture [357 x 26] intentionally omitted <==**

**Proposition 4.4. —** (i) The following equality defines a sesquilinear pairing ⟨L[2][�] R, |ESds(s)|[2] �|L[2] (R, dmS)⟩ 

**==> picture [392 x 26] intentionally omitted <==**

**==> picture [278 x 13] intentionally omitted <==**

Proof. — The proof of (i) and (ii) follows from the equality valid for any place v and s ∈ R, 

**==> picture [120 x 23] intentionally omitted <==**

and combining (48) with (52). 

## **4.5. The Sonin space in the local case. —** The local definition of Sonin’s space is 

**Definition 4.4. —** Let K be a local field and α an additive character of K. Let λ > 0. The Sonin space Sλ(K, α) is the subspace of the L[2] -space of square integrable functions on K defined as follows 

Sλ(K, α) := {f ∈ L[2] (K) | f (x) = 0 & Fαf (x) = 0 ∀x, |x| < λ} 

where Fα denotes the Fourier transform with respect to α. 

We use the imaginary exponential e : Q/Z →{z ∈ C | |z| = 1}, e(x) := exp(2πix). We endow Qp with the additive character (obtained using the embedding Qp/Zp ⊂ Q/Z) 

**==> picture [353 x 14] intentionally omitted <==**

which is equal to 1 on the maximal compact subring Zp ⊂ Qp. Given a function f ∈ L[2] (K) and a ∈ K[∗] , we let fa be the function fa(x) := f (ax). The Fourier transform fulfills the equality 

**==> picture [93 x 26] intentionally omitted <==**

**Proposition 4.5. —** Let p be a finite prime and K = Qp, α = ep. The Z[∗] p[-invariant][part][of] S1(Qp, ep) is one dimensional, with generator σp := ǫ0 − p[1][ǫ][1][where][ǫ][n][is][the][characteristic][function] of {x ∈ Qp | |x| = p[n] }. Moreover one has Fepσp = σp. 

ZETA AND WAVE OPERATORS 

**21** 

Proof. — The function ǫn is equal to (1Zp)p[n] − (1Zp)pn−1 since one has 

ǫn(x) = 1Zp(p[n] x) − 1Zp(p[n][−][1] x). 

Moreover one has 1Zp =[�][∞] 0[ǫ][−][ℓ][and][(][ǫ][ℓ][)] p[k][=][ǫ][ℓ][+][k][.][The][Fourier][transform][of][the][function][ǫ][n][is] then given by 

**==> picture [414 x 31] intentionally omitted <==**

By (56) one has 

**==> picture [441 x 34] intentionally omitted <==**

thus Fepσp = σp. By construction one has σp(x) = 0 ∀x, |x| < 1 thus σp ∈ S1(Qp, ep). Let us now show that any ψ ∈ S1(Qp, ep) which is Z[∗] p[-invariant][is][proportional][to][σ][p][.][Since][ψ][is] Z[∗] p[-invariant,][there][exists][coefficients][a][n][∈][C][such][that][ψ][=][ �] n∈Z[a][n][ǫ][n][and][the][L][2][condition][means] that[�] p[n] |an|[2] < ∞. Since ψ(x) = 0 when |x| < 1 all the coefficients an for n < 0 vanish and one has ψ =[�] n≥0[a][n][ǫ][n][.][We][now][compute][the][Fourier][transform][F][e][p][ψ][,][which][by][(56)][is] 

**==> picture [244 x 35] intentionally omitted <==**

The sum on the right only involves ǫj for j < 0 except for the terms where n = 0 and k = 0 in the sum[�][∞] 0[ǫ][−][n][−][k][and][the][term][with][n][=][0][and][n][=][1][in][−][p][n][ 1] p[ǫ][−][n][+1][.][Thus][the][terms][not][involving] ǫj for j < 0 are given by the expression a0(1 − p[1][)][ǫ][0][ −][a][1][ǫ][0][ −][a][0 1] p[ǫ][1][.][Since][ψ][∈][S][1][(][Q][p][, e][p][)][the][sum] of the terms involving the ǫj for j < 0 is equal to 0 and thus one gets the equality 

**==> picture [378 x 27] intentionally omitted <==**

Finally in order that Fep(aǫ0 + bǫ1) vanishes for |x| < 1 requires that it vanishes for x = 0 i.e. that � (aǫ0(x) + bǫ1(x))dx = 0 which means that a + pb = 0. This gives �a0(1 − p[1][)][ −][a][1] � − a0 = 0, i.e. a0 = −pa1, so that ψ is a scalar multiple of σp. 

**4.6. The Sonin space in the semilocal case. —** Let S be as above, and |•|S : XS = AS/Γ → R+ be the module as in (40). We let α be the character of the additive group AS =[�] S[Q][v][obtained][as] the product of the ep (see (55)) with e∞(x) := exp(2πix). We let σS := ⊗S\{∞}σp. 

**Definition 4.5. —** Let λ > 0. The semilocal Sonin space Sλ(XS, α) is the subspace of the Hilbert space L[2] (XS)[K][S] defined as follows 

Sλ(XS , α) := {f ∈ L[2] (XS )[K][S] | f (x) = 0 & FSf (x) = 0 ∀x, |x| < λ} 

where FS denotes the Fourier transform with respect to α. 

**Proposition 4.6. —** (i) Let f ∈ Sλ(R, e∞), θS(f ) be the class of the function σS ⊗f in L[2] (XS ). Then θS(f ) belongs to Sλ(XS, α). 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**22** 

(ii) One has 

**==> picture [371 x 29] intentionally omitted <==**

Proof. — (i) Let z = (x, y) ∈ RS × R = AS be such that |z| = |x|S\{∞}|y|∞ < λ. Then either � |x|S\{∞} < 1 or |y|∞ < λ. In both cases one gets σS(x)f (y) = 0 as well as σS(x)f[�] (y) = 0. The same holds for the elements γz ∈ AS, γ ∈ Γ+ so that the class of σS ⊗ f in L[2] (XS ) belongs to Sλ(XS , α). 

(ii) For simplicity of notation we assume S = {p, ∞}. One has, as in (44), 

**==> picture [354 x 30] intentionally omitted <==**

since σp = ǫ0 −[1] p[ǫ][1][.][Let][g][=][ w][∞][(][f][)][then][one][has] 

**==> picture [222 x 15] intentionally omitted <==**

so that one gets 

**==> picture [197 x 14] intentionally omitted <==**

Next one has 

**==> picture [126 x 26] intentionally omitted <==**

so that with g1(λ) = g(λ/p) one gets with λ = pu, 

**==> picture [402 x 26] intentionally omitted <==**

which gives the required equality (57). 

**4.7. The stability of Sonin spaces. —** We keep the above notation. Since 1 − p[−] 2[1][−][is][�][−][1] = � Lp( 2[1][+][ is][)][,][we][rewrite][(57)][as] 

**==> picture [369 x 31] intentionally omitted <==**

**Proposition 4.7. —** Let λ > 0. 

(i) Let FS be the Fourier transform in L[2] (XS ). One has FS ◦ θS = θS ◦ FeR. 

ds ds (ii) Let ι[′] S[be][the][map][f][�→][f][,][L][2][�] R, |E∞(s)|[2] � → L[2][�] R, |ES(s)|[2] �. One has the commutative diagram 

**==> picture [325 x 68] intentionally omitted <==**

(iii) Let f, g ∈ L[2] (R)[ev] . One has ⟨θS(f )|ηS(g)⟩ = ⟨f |g⟩. 

ZETA AND WAVE OPERATORS 

**23** 

Proof. — By proposition 4.6, one has θS(Sλ(R, e∞)) ⊂ Sλ(XS , α) where Sλ(XS, α) is the semilocal Sonin space. 

(i) This follows from the equality Fepσp = σp. 

(ii) Let f ∈ L[2] (R)[ev] . We compute υS ◦ θS(f ). By (53) one has υS = βS ◦ US = βS ◦ FµwS. By (58) 

**==> picture [462 x 75] intentionally omitted <==**

(iii) The map US = FµwS : L[2] (XS)[K][S] → L[2] (R) is unitary so that one has 

**==> picture [170 x 12] intentionally omitted <==**

and using (58) for the left term and (47) for the right term, one gets 

**==> picture [435 x 31] intentionally omitted <==**

which gives the required equality. 

We are now ready to prove the following fact 

**Theorem 4.6. —** Let S ∋∞ be a finite set of places and λ > 0. Then the map θS is a hilbertian isomorphism of the Sonin spaces θS : Sλ(R, e∞) → Sλ(XS, α) where α is the normalized character. 

Proof. — We already know that θS(Sλ(R, e∞)) ⊂ Sλ(XS, α) by proposition 4.6 (i). To show that one has equality, let h ∈ Sλ(XS, α). The commutative diagram (59) shows that the map θS : L[2] (R)[ev] → L[2] (XS )[K][S] is bounded with bounded inverse, hence there exists a unique f ∈ L[2] (R)[ev] such that θS(f ) = h. To show that f ∈ Sλ(R, e∞) it is enough to show that f is orthogonal to all elements of Pλ and P[�] λ. By proposition 4.1 (ii) and (iv), one has ηS(Pλ) ⊂ Pλ[S][and][η][S][(] P[�] λ) ⊂ P[�] λ[S][.] Thus one obtains using proposition 4.7 (iii) that for any element g ∈ Pλ, or g ∈ P[�] λ[S][one][has] 

**==> picture [122 x 12] intentionally omitted <==**

since by construction the subspace Sλ(XS , α) is orthogonal to Pλ[S][and][to] P[�] λ[S][.][Thus][we][conclude] that f ∈ Sλ(R, e∞). 

**4.8. Hilbertian spaces of entire functions. —** The stability exhibited by Theorem 4.6 shows that the hilbertian structure of the Sonin spaces Sλ(XS , α) is independent of S and the theory of Hilbert spaces of entire functions [3] in fact provides a canonical realization of these spaces which we now describe. It is important to point out that the choice of the finite set S plays a key role in fixing the inner product in the Hilbertian space. 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**24** 

**4.8.1.** Link with Hilbert spaces of entire functions. — The link between Sonin spaces (called in [3] “Sonine spaces") and Hilbert spaces of entire functions, due to de Branges [2,3], is that the map (cf. also [4,6]) 

**==> picture [367 x 25] intentionally omitted <==**

sends Sλ(R, e∞) onto a Hilbert space of entire functions, denoted here Bλ, which belongs to the class of de Branges spaces. 

**4.8.2.** Stability under semilocal amplification. — The restriction of M[ˇ] (f )(z) to the critical line, i.e. z =[1][coincides][with][the][dual][Hardy-Titchmarsh][transform][in][the][case][S][=][ {∞}][,] 2[+][ is][,] 

**==> picture [302 x 27] intentionally omitted <==**

as follows from Definition 4.3, (52), (53). 

**Proposition 4.8. —** Let S ∋∞ be a finite set of places and λ > 0. The map υS is an isomorphism of hilbertian spaces Sλ(XS , α) with Bλ and one has the commutative diagram 

**==> picture [322 x 57] intentionally omitted <==**

Proof. — This follows from the diagram (59) together with (61). 

Note that Bλ inherits different inner products from its embedding in L[2][�] R, |ESds(s)|[2] �. 

**4.8.3.** De Branges space B[S] λ[.][—][Let][z][♯][designate][the][symmetric][of][z][with][respect][to][the][critical] line L =[1][A de Branges][space is a Hilbert space][ K][ of][entire][functions][satisfying the following] 2[+][i][R][.] axioms: 

(1) the evaluation at any w ∈ C is continuous; 

(2) the map F �→ F[#] , F[#] (w) = F (w[#] ) is a unitary anti-isometry of K; 

(3) if F (γ) = 0 then G(w) = �w − γ[#][�] /(w − γ)F (w) belongs to K and ∥G∥ = ∥F ∥. It follows from these axioms that for any finite S ∋∞ the space B[S] λ[obtained by endowing the space] Bλ with the norm induced by its embedding in L[2][�] R, |ESds(s)|[2] � is a de Branges space. 

## **5. Metaplectic representation in the Jacobi picture** 

**5.1. Infinitesimal representation and prolate operator. —** We recall that the metaplectic representation ̟ of sl(2, R) on L[2] (R) is realized at the infinitesimal level by letting the standard basis {h, e+, e−}, with [h, e+] = 2e+, [h, e−] = −2e−, [e+, e−] = h, act on S(R), via the differential operators 

**==> picture [365 x 24] intentionally omitted <==**

ZETA AND WAVE OPERATORS 

**25** 

Thus ̟(h) is up to a factor of i the scaling S while the Hermite operator, is obtained as ̟(k) using the generator k = i(e− − e+) of the maximal compact subgroup K = SO[�] (2). With these notations one has 

**==> picture [284 x 23] intentionally omitted <==**

is the Hermite operator with spectrum {n +[1] 2[;][n][ ∈][Z][+][}][and][the][Hermite][functions] 

**==> picture [380 x 23] intentionally omitted <==**

provide the associated eigenfunctions forming an orthonormal basis. Thus, switching to the other standard C-basis {k, n+, n−}, where n± =[1] 2 �h ∓ i(e+ + e−)�, the representation ̟ is determined by (64) together with 

**==> picture [401 x 64] intentionally omitted <==**

where a = ∂ π[a][∗][=][−] ∂ π[the][annihilation][and][creation][operators,][in] 2√2π[+][ x][�] 2[and] 2√2π[+][ x][�] 2[are] terms of which ̟(k) = aa[∗] + a[∗] a. They function as lowering and raising operators with respect to the basis {hn; n ∈ Z[+] } since 

**==> picture [416 x 28] intentionally omitted <==**

The Casimir operator C := h[2] + 2(e+e− + e−e+) fulfills ̟(C) = − 4[3][.][In][particular][this][shows][that] L[2] (R) = L[2] (R)[ev] ⊕ L[2] (R)[odd] represents the decomposition of ̟ into two irreducible subrepresentations of lowest weight 2[1][and] 2[3][respectively.] 

**Proposition 5.1. —** At the formal level the operator Wλ is of the form ̟(Wλ) where Wλ is the following element of the enveloping algebra U(sl(2, R)) 

**==> picture [112 x 23] intentionally omitted <==**

Proof. — This follows using (4), (63) and (64). 

**5.2. Metaplectic representation and orthogonal polynomials. —** We shall now present the 

metaplectic representation as a special case of a general construction for othogonal polynomials. We first consider, as in section 2.2, the general set-up of orthogonal polynomials with respect to a measure dµ on R such that dµ(−s) = dµ(s). Modulo a change of phase in the orthonormal basis we may assume that the coefficients an of the Jacobi matrix A for the multiplication by the variable 

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**26** 

s ∈ R are positive, 

**==> picture [325 x 79] intentionally omitted <==**

The coefficients an are determined by the moments cn := � t[n] dµ(t) by (see [19, 2.2.7, 2.2.15]) 

**==> picture [316 x 26] intentionally omitted <==**

where the Dn are the determinants of Hankel matrices of the form, since the odd moments vanish, 

**==> picture [170 x 80] intentionally omitted <==**

To investigate the Lie algebra generated by A and the grading operator N , NPn = nPn. We let 

**==> picture [338 x 23] intentionally omitted <==**

**Lemma 5.1. —** (i) The double commutator [[A, N ], N ] = A. 

(ii) The commutator [F+, F−] is equal to −iA. 

(iii) The double commutator [A, [A, N ]] is equal to f (N ) for the function 

**==> picture [285 x 13] intentionally omitted <==**

(iv) One has [A, F+] = 2iF+ + Υ where the diagonal matrix Υ has the entries dn with 

**==> picture [293 x 23] intentionally omitted <==**

(v) The matrix F+ − 2[1][iA][is][upper][triangular][and][is][the][sum][N][ −][i][S][where][S][is][the][weighted][shift] 

**==> picture [158 x 79] intentionally omitted <==**

ZETA AND WAVE OPERATORS 

**27** 

Proof. — (i) The commutator [A, N ] is of the form 

**==> picture [329 x 79] intentionally omitted <==**

and the double commutator [[A, N ], N ] = A. (ii) One has 

**==> picture [304 x 24] intentionally omitted <==**

(iii) This important fact comes from computing [A, [A, N ]] which gives this matrix 

**==> picture [298 x 80] intentionally omitted <==**

(iv) One has 

**==> picture [322 x 23] intentionally omitted <==**

(v) By (73), the matrix F+ − 2[1][iA][is][upper][triangular.] 

We look for a representation σ of sl(2, R) such that, with A as in (68) and k = i(e− − e+), 

**==> picture [304 x 12] intentionally omitted <==**

for some constant c. The identity 

**==> picture [365 x 12] intentionally omitted <==**

translates into the relation 

**==> picture [295 x 12] intentionally omitted <==**

By lemma 5.1 (iii), [A, [A, N ]] is the diagonal matrix with diagonal entries 2�a[2] n−1[−][a] n[2] �. The identity (76) is thus equivalent to 

**==> picture [322 x 13] intentionally omitted <==**

One has [h, k] = −2i(e+ + e−) so that 

**==> picture [350 x 27] intentionally omitted <==**

Thus with the notation (70) one gets, using (74) 

**==> picture [202 x 23] intentionally omitted <==**

ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

**28** 

Thus by Lemma 5.1 (iv) one obtains 

**==> picture [182 x 23] intentionally omitted <==**

The Lie algebra equality [h, e+] = 2e+ together with (72) and (77) then determine uniquely c =[1] 4[.] This uniquely determines the an, the representation σ, and E± := −iσ(e±) are given by 

**==> picture [392 x 28] intentionally omitted <==**

**Theorem 5.2. —** (i) The positive coefficients an are specified uniquely in order for (74) to define a representation of the Lie algebra sl(2, R), one has 

**==> picture [300 x 23] intentionally omitted <==**

- (ii) The Hamburger moment problem for the moments associated to the sequence an by (69) is determinate. 

- (iii) The unique measure dµ of the moment problem of (ii) is the probability measure proportional to |Γ( 4[1][+] 2[1][is][)][|][2][ds][.] 

(iv) The representation σ is the even component of the metaplectic representation ̟ of SL[�] (2, R). Proof. — (i) Using (77) together with c =[1] 4[one][gets] 

**==> picture [116 x 13] intentionally omitted <==**

so that one obtains (80). 

(ii) By [18, Thm. 2, p. 86] the Hamburger moment problem corresponding is determinate, as follows from [17, Corollary 6.19] since 

**==> picture [186 x 31] intentionally omitted <==**

(iii) The coefficients an agree with those given by proposition 3.3, after rescaling by powers of i. (iv) The eigenvalues of σ(k), which serve as weights for the representation σ relative to the Cartan subgroup S[�] 0(2) ⊂ SL[�] (2, R), exactly reproduce the spectrum of the Hermite operator transported from L[2] (R)[ev] . This identifies the irreducible representation σ as being the even component of the metaplectic representation ̟ of SL[�] (2, R). 

We now determine explicitly the moments cn := � t[n] dµ(t) where dµ is the probability measure proportional to |Γ([1] 4[+] 2[1][is][)][|][2][.][We][use][the][equalities][(69),] 

**==> picture [284 x 26] intentionally omitted <==**

which imply 

**==> picture [237 x 33] intentionally omitted <==**

ZETA AND WAVE OPERATORS 

**29** 

This then determines the moments and shows that they are rational numbers, the first are 

**==> picture [289 x 24] intentionally omitted <==**

What one finds in general is that the denominators of the moments are 2[n] for c2n so that they are determined by a sequence of integers. The first ones are 

1, 7, 139, 5473, 357721, 34988647, 4784061619, 871335013633, 203906055033841, 

59618325600871687, 21297483077038703899, 9127322584507530151393, . . . 

This is a classical integer sequence, known as A126156 [15]. In fact one has 

**Proposition 5.2. —** The normalized moments cn of the measure (2π)[−][3][/][2] |Γ( 4[1][+] 2[1][is][)][|][2][ds][are][such] that cn = 0 for n odd and 

**==> picture [300 x 27] intentionally omitted <==**

Proof. — The normalization means c0 = 1 and that the measure dµ proportional to |Γ( 4[1][+] 2[1][is][)][|][2][ds] is a probability measure. The left hand side of (81) is then equal to 

**==> picture [312 x 27] intentionally omitted <==**

where ξ ∈ L[2] (R)[ev] , ξ(x) = e[−][πx][2] , and h is the self-adjoint operator of multiplication by s. 

**==> picture [284 x 27] intentionally omitted <==**

One has (Fµfλ)(s) = λ[is] (Fµf )(s) where fλ(u) := f (λu), and taking λ = e[x] one obtains 

**==> picture [335 x 26] intentionally omitted <==**

which gives the required equality. 

## **References** 

- [1] M. Berry and J. Keating, H = qp and the Riemann zeros, “Supersymmetry and Trace Formulae: Chaos and Disorder”, edited by J.P. Keating, D.E. Khmelnitskii and I.V. Lerner, Plenum Press. 

- [2] L. de Branges, Self-reciprocal functions, J. Math. Anal. Appl. **9** (1964), 433–457. 

- [3] L. de Branges, Hilbert Spaces of Entire Functions, Prentice-Hall, Inc., Englewood Cliffs, NJ, 1968. 

- [4] J.-F. Burnol, Sur certain espaces de Hilbert de fonctions entières, liés à la transformation de Fourier et aux fonctions L de Dirichlet et de Riemann, C. R. Acad. Sci. Paris Ser. I **333** (2001), 201–206. 

- [5] J.-F. Burnol, Sur les espaces de Sonine associés par de Branges à la transformation de Fourier, C. R. Acad. Sci. Paris Ser. I **335** (2002), 689–692. 

- [6] J.-F. Burnol, Two complete and minimal systems associated with the zeros of the Riemann zeta function. J. Théor. Nombres Bordeaux 16 (2004), no. 1, 65-94. 

- [7] A. Connes, Trace formula in noncommutative geometry and the zeros of the Riemann zeta function. Selecta Math. (N.S.) **5** (1999), no. 1, 29–106. 

**30** ALAIN CONNES, CATERINA CONSANI and HENRI MOSCOVICI 

- [8] A. Connes, M. Marcolli, Noncommutative Geometry, Quantum Fields, and Motives, Colloquium Publications, Vol.55, American Mathematical Society, 2008. 

- [9] A. Connes, C. Consani, The Scaling Hamiltonian, J. Operator Theory **851** (2021), pp. 257-276. 

- [10] A. Connes, C. Consani, Weil positivity and trace formula, the archimedean place. Selecta Math. (N.S.) **27** (2021), no. 4, Paper No. 77, 70 pp. 

- [11] A. Connes, C. Consani, Spectral triples and ζ–cycles. Enseign. Math. **69** (2023), no. 1–2, 93-148. 

- [12] A. Connes, H. Moscovici, The UV prolate spectrum matches the zeros of zeta. Proc. Natl. Acad. Sci. USA **119** (2022), no. 22. 

- [13] A. Grünbaum, A New Property of Reproducing Kernels for Classical Orthogonal Polynomials, Journal of Mathematical Analysis and Applications, 95. 491-500 (1983). 

- [14] G. H. Hardy and E. C. Titchmarsh, Self-reciprocal functions, Quart. J. Math. (Oxford), **1** (1930), 196-231. 

- [15] The On-Line Encyclopedia of Integer Sequences, https://oeis.org 

- [16] Osipov, Andrei; Rokhlin, Vladimir; Xiao, Hong Prolate spheroidal wave functions of order zero. Mathematical tools for bandlimited approximation. Applied Mathematical Sciences, **187** . Springer, New York, 2013. 

- [17] K. Schmüdgen, The Moment problem, Graduate Texts in Mathematics **277** Springer. 

- [18] B. Simon, The classical moment problem as a self-adjoint finite difference operator, Adv. Math., **137** (1998), 82-203. 

- [19] G. Szego, Orthogonal polynomials, American Math. Soc. 4th edition (1975). 

- [20] A. Weil, Sur certains groupes d’opérateurs unitaires, Acta Math. **111** (1964), 143-211. 

- Alain Connes, Collège de France, 3 Rue d’Ulm, 75005 Paris, France • I.H.E.S., France E-mail : alain@connes.org 

- Caterina Consani, Department of Mathematics, Johns Hopkins University, Baltimore, MD 21218, USA E-mail : cconsan1@jhu.edu 

- Henri Moscovici, Department of Mathematics, Ohio State University, Columbus, OH 43210, USA E-mail : moscovici.1@osu.edu 

