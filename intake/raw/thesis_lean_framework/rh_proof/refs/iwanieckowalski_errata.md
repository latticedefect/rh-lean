# **Counterexamples to the maximal** p **-norm multiplicativity conjecture for all** p > 1 

Patrick Hayden[1,][ ∗] and Andreas Winter[2, 3,][ †] 

> _1 School of Computer Science, McGill University, Montreal, Quebec, H3A 2A7, Canada_ 

> _2 Department of Mathematics, University of Bristol, University Walk, Bristol BS8 1TW, U. K._ 

> _3 Centre for Quantum Technologies, National University of Singapore, 2 Science Drive 3, Singapore 117542_ 

(Dated: 30 July 2008) 

For all p > 1, we demonstrate the existence of quantum channels with non-multiplicative maximal output p-norms. Equivalently, for all p > 1, the minimum output R´enyi entropy of order p of a quantum channel is not additive. The violations found are large; in all cases, the minimum output R´enyi entropy of order p for a product channel need not be significantly greater than the minimum output entropy of its individual factors. Since p = 1 corresponds to the von Neumann entropy, these counterexamples demonstrate that if the additivity conjecture of quantum information theory is true, it cannot be proved as a consequence of any channel-independent guarantee of maximal p-norm multiplicativity. We also show that a class of channels previously studied in the context of approximate encryption lead to counterexamples for all p > 2. 

## **I. INTRODUCTION** 

The oldest problem of quantum information theory is arguably to determine the capacity of a quantum-mechanical communications channel for carrying information, specifically _classical_ bits of information. (Until the 1990’s it would have been unnecessary to add that additional qualification, but today the field is equally concerned with other forms of information like _qubits_ and _ebits_ that are fundamentally quantum-mechanical.) The classical capacity problem long predates the invention of quantum source coding [1, 2] and was of concern to the founders of information theory themselves [3]. The first major result on the problem came with the resolution of a conjecture of Gordon’s [4] by Alexander Holevo in 1973, when he published the first proof [5] that the maximum amount of information that can be extracted from an ensemble of states σi occurring with probabilities pi is bounded above by 

**==> picture [332 x 26] intentionally omitted <==**

where H(σ) = − Tr σ ln σ is the von Neumann entropy of the density operator σ. For a quantum channel N , one can then define the Holevo capacity 

**==> picture [314 x 14] intentionally omitted <==**

where the maximization is over all ensembles of input states. Writing C(N ) for the classical capacity of the channel N , this leads easily to an upper bound of 

**==> picture [292 x 23] intentionally omitted <==**

> ∗Electronic address: patrick@cs.mcgill.ca 

> †Electronic address: a.j.winter@bris.ac.uk 

2 

It then took more than two decades for further substantial progress to be made on the problem, but in 1996, building on recent advances [6], Holevo [7] and Schumacher-Westmoreland [8] managed to show that the upper bound in Eq. (3) is actually achieved. This was a resolution of sorts to the capacity problem, but the limit in the equation makes it in practice extremely difficult to evaluate. If the codewords used for data transmission are restricted such that they are not entangled across multiple uses of the channel, however, the resulting _product state capacity_ C1∞(N ) has the simpler expression 

**==> picture [276 x 12] intentionally omitted <==**

The additivity conjecture for the Holevo capacity asserts that for all channels N1 and N2, 

**==> picture [307 x 12] intentionally omitted <==**

This would imply, in particular, that C1∞(N ) = C(N ), or that entangled codewords do not increase the classical capacity of a quantum channel. 

In 2003, Peter Shor [9], building on several previously established connections [10, 11, 12], demonstrated that the additivity of the Holevo capacity, the additivity of the entanglement of formation [13, 14, 15, 16] and the superadditivity of the entanglement of formation [17] are all equivalent to another conjecture of Shor’s which is particularly simple to express mathematically, known as the _minimum output entropy conjecture_ [18]. For a channel N , define 

**==> picture [297 x 20] intentionally omitted <==**

where the minimization is over all pure input states |ϕ⟩. The minimum output entropy conjecture asserts that for all channels N1 and N2, 

**==> picture [333 x 13] intentionally omitted <==**

There has been a great deal of previous work on these conjectures, particularly inconclusive numerical searches for counterexamples, necessarily in low dimension, at Caltech, IBM, in Braunschweig (IMaPh) and Tokyo (ERATO) [19], as well as proofs of many special cases. For example, the minimum output entropy conjecture has been shown to hold if one of the channels is the identity channel [20, 21], a unital qubit channel [22], a generalized depolarizing channel [23, 24] or an entanglement-breaking channel [25, 26, 27]. In addition, the weak additivity conjecture was confirmed for generalized dephasing channels [28], the conjugates of all these channels [29] and some other special classes of channels [16, 30, 31, 32]. Further evidence for qubit channels was supplied in [18]. This list is by no means exhaustive. The reader is directed to Holevo’s reviews for a detailed account of the history of the additivity problem [33, 34]. 

For the past several years, the most commonly used strategy for proving these partial results has been to demonstrate the multiplicativity of maximal p-norms of quantum channels for p approaching 1 [20]. For a quantum channel N and p > 1, define the maximal p-norm of N to be 

**==> picture [334 x 21] intentionally omitted <==**

In the equation, ∥σ∥p = � Tr |σ|[p][�][1][/p] . The _maximal_ p _-norm multiplicativity conjecture_ [20] asserts that for all quantum channels N1 and N2, 

**==> picture [305 x 12] intentionally omitted <==**

3 

This can be re-expressed in an equivalent form more convenient to us using R´enyi entropies. Define the R´enyi entropy of order p to be 

**==> picture [287 x 25] intentionally omitted <==**

for p > 0, p = 1. Since limp↓1 Hp(ρ) = H(ρ), we will also define H1(ρ) to be H(ρ). All these entropies have the property that they are 0 for pure states and achieve their maximum value of the logarithm of the dimension on maximally mixed states. Define the minimum output R´enyi entropy Hp[min] by substituting Hp for H in Eq. (6). Since Hp[min] (N ) = 1−p p[ln][ ν][p][(][N][)][, Eq. (9) can then] be written equivalently as 

**==> picture [333 x 15] intentionally omitted <==**

in which form it is clear that the maximal p-norm multiplicativity conjecture is a natural strengthening of the original minimum output entropy conjecture (7). 

This conjecture spawned a significant literature of its own which we will not attempt to summarize. Holevo’s reviews are again an excellent source [33, 34]. Some more recent important references include [35, 36, 37, 38, 39, 40]. Unlike the von Neumann entropy case, however, some counterexamples had already been found prior to this paper. Namely, Werner and Holevo found a counterexample to Eq. (11) for p > 4.79 [41] that nonetheless doesn’t violate the p-norm multiplicativity conjecture for 1 < p < 2 [42, 43, 44]. 

Moreover, in 2007, Winter showed that a class of channels that had previously been studied in the context of approximate encryption provide counterexamples to the conjecture for all p > 2 [45]. In light of these developments, the standing conjecture was that the maximal p-norm multiplicativity held for 1 ≤ p ≤ 2, corresponding to the region in which the map X �→ X[p] is operator convex [35]. More conservatively, it was conjectured to hold at least in an open interval (1, 1 + ǫ), which would be sufficient to imply the minimum output entropy conjecture. On the contrary, shortly after Winter’s discovery, Hayden showed that the conjecture is false for all 1 < p < 2 [46]. 

The current paper merges and slightly strengthens [45] and [46]. We begin in Section II, by presenting Winter’s counterexamples from [45], which share some important features with [46] but are simpler to analyze. Section III then presents Hayden’s counterexamples from [46] with an improved analysis showing that they work for all p > 1, not just 1 < p < 2. 

In particular, given p > 1, we show that there exist channels N1 and N2 with output dimension d such that both Hp[min] (N1) and Hp[min] (N2) are equal to ln d −O(1) but Hp[min] (N1 ⊗N2) = ln d + O(1), so 

**==> picture [367 x 15] intentionally omitted <==**

Thus, one finds that the minimum output entropy of the product channel need not be significantly larger than the minimum output entropy of the individual factors. Since [20, 24] 

**==> picture [337 x 15] intentionally omitted <==**

these counterexamples are essentially the strongest possible for all p > 1, up to a constant additive term. (Note that the dependence of Hp[min] on p is absorbed here in the asymptotic notation.) 

At p = 1 itself, however, we see no evidence of a violation of the additivity conjecture for the channels we study. Thus, the conjecture stands and it is still an open question whether entangled codewords can increase the classical capacity of a quantum channel. 

4 

**Notation:** If A and B are finite dimensional Hilbert spaces, we write AB ≡ A ⊗ B for their tensor product and |A| for dim A. The Hilbert spaces on which linear operators act will be denoted by a superscript. For instance, we write ϕ[AB] for a density operator on AB. Partial traces will be abbreviated by omitting superscripts, such as ϕ[A] ≡ TrB ϕ[AB] . We use a similar notation for pure states, e.g. |ψ⟩[AB] ∈ AB, while abbreviating ψ[AB] ≡|ψ⟩⟨ψ|[AB] . We associate to any two isomorphic Hilbert spaces A ≃ A[′] a unique maximally entangled state which we denote |Φ⟩[AA][′] . Given any orthonormal basis {|i⟩[A] } for A, if we define |i⟩[A][′] = V |i⟩[A] where V is the associated isomorphism, we can write this state as |Φ⟩[AA][′] = |A|[−][1][/][2][ �][|] i[A] =1[|][|][i][⟩][A][|][i][⟩][A][′][.][We will also make use of the asymptotic] notation f (n) = O(g(n)) if there exists C > 0 such that for sufficiently large n, |f (n)| ≤ Cg(n). f (n) = Ω(g(n)) is defined similarly but with the reverse inequality |f (n)| ≥ Cg(n). Finally, f (n) = Θ(g(n)) if f (n) = O(g(n)) and f (n) = Ω(g(n)). 

## **II. RANDOM UNITARY CHANNELS:** p > 2 

This class of counterexamples, while only working for p > 2, has the advantage of being a straightforward application of well-known results. Later in the paper we will present stronger counterexamples that reuse the same basic strategy, albeit with some additional technical complications. A random unitary channel is a map of the form 

**==> picture [289 x 31] intentionally omitted <==**

with the Vi unitary transformations of an underlying (finite dimensional) Hilbert space. Let d be the dimension of this space. Following [47], we call N ǫ _-randomizing_ if for all ρ, 

**==> picture [283 x 27] intentionally omitted <==**

In that paper, it was shown that for 0 < ǫ < 1, ǫ-randomizing channels exist in all dimensions d >[10] ǫ[, with][ n][ =][134] ǫ[2][d][ ln][ d][.][In fact, randomly picking the][ V][i][ from the Haar measure on the unitary] group will, with high probability, yield such a channel. 

Recently, it was shown by Aubrun [48] that n can in fact be taken to be O(d/ǫ[2] ) for Haar distributed Vi, and O(d(ln d)[4] /ǫ[2] ) for Vi drawn from any ensemble of exactly randomizing unitaries. 

† **Lemma II.1** _For a random unitary channel_ N _and its complex conjugate,_ N : ρ �→ n[1] � ViρVi _, one has_ νp(N ⊗ N ) ≥ n[1] _[.]_ 

**Proof** We use the maximally entangled state |Φ⟩ = d[−][1][/][2][ �] i[|][i][⟩|][i][⟩][as][test][state,][abbreviating] Φ = |Φ⟩⟨Φ|: 

**==> picture [270 x 107] intentionally omitted <==**

5 

where in the third line we have invoked the U ⊗ U -invariance of Φ for the n terms when i = j. For the final inequality, observe that the largest eigenvalue λ1 of (N ⊗ N )Φ is at least n[1][. Denoting] the other eigenvalues λα, ∥(N ⊗ N )Φ∥p = ([�] α[λ] α[p][)][1][/p][≥][λ] 1[, and we are done.] ⊓⊔ 

**Lemma II.2** _If the channel_ N _is_ ǫ _-randomizing, then when_ p > 1 _,_ 

**==> picture [159 x 30] intentionally omitted <==**

**Proof** Clearly, N and N have the same maximum output p-norm. For the former, observe that the ǫ-randomizing condition implies that for an arbitrary input state ρ, ∥N (ρ)∥∞ ≤[1+] d[ǫ][.][In other] words, all the eigenvalues λα of the output state N (ρ) are bounded between 0 and[1+] d[ǫ][.][In addi-] tion, because N (ρ) is a density operator, the eigenvalues sum to 1. 

Subject to these constraints, however, the convexity of the function x �→ x[p] ensures that the p- norm ∥N (ρ)∥p = ([�] α[λ] α[p][)][1][/p][is maximized when the largest eigenvalue is][1+] d[ǫ] and it occurs with multiplicity ⌊ 1+[d] ǫ[⌋][, and all but possibly one remaining eigenvalue is][ 0][.][Thus,] 

**==> picture [393 x 52] intentionally omitted <==**

**Theorem II.3** _Fix any_ 0 < ǫ < 1 _and a family of_ ǫ _-randomizing maps_ N _as in Eq. (14) with_ n > 134 d ln d/ǫ[2] _. Then, for any_ p > 2 _and sufficiently large_ d _,_ 

**==> picture [352 x 30] intentionally omitted <==**

_In other words, for this family of channels, the maximum output_ p _-norm is strictly supermultiplicative for sufficiently large_ d _when_ p > 2 _._ 

**Proof** Follows from Lemmas II.1 and II.2 since 2 − 2/p > 1. 

⊓⊔ 

These counterexamples to the multiplicativity of the output p-norm for p > 2 are interesting in that they are random unitary channels, which are among the simplest truly quantum maps. In fact, the first proofs of multiplicativity for unital qubit channels [22] and depolarizing channels [24] exploited this type of structure. Indeed, unital qubit channels are always random unitary channels (with d = 2) [18]. Despite the fact that King showed multiplicativity for such channels at all p > 1 [22], there is no conflict with the result here, as the bound on n becomes better than d[2] only for rather large dimension d. 

We observe, furthermore, that p = 2 is indeed the limit of validity of this class of counterexamples, since n ≥ d for any ǫ-randomizing map. 

## **III. GENERIC QUANTUM CHANNELS: ALL** p > 1 

Let E, F and G be finite dimensional quantum systems, then define R = E, S = FG, A = EF and B = G, so that RS = AB = EFG. Our second and stronger class of counterexamples will be channels from S to A of the form 

**==> picture [309 x 15] intentionally omitted <==**

6 

for U unitary and |0⟩ some fixed state on R. Another, slightly more flexible way of writing this is in the language of isometric Stinespring dilations: namely, the Hilbert space isometry V : S ֒→ AB defined by V |ϕ⟩ = U �|0⟩[R] |ϕ⟩[S][�] . In this notation, to which we will adhere from now, N (ρ) = TrB V ρV[†] . 

Our method will be to fix the dimensions of the systems involved, select U (i.e., the isometry V ) at random, and show that the resulting channel is likely to violate additivity. The rough intuition motivating our examples is the same as in the previous section: we will exploit the fact that there are channels that appear to be highly depolarizing for product state inputs despite the fact that they are not close to the depolarizing channel in, for example, the norm of complete boundedness [49]. 

Consider a single copy of N and the associated map V : |ϕ⟩[S] �→ U �|0⟩[R] |ϕ⟩[S][�] . This map takes S to a subspace of A ⊗ B, and if U is selected according to the Haar measure, then the image of S is itself a random subspace, distributed according to the unitarily invariant measure. In [50], it was shown that if |S| is chosen appropriately, then the image is likely to contain only almost maximally entangled states, as measured by the entropy of entanglement. After tracing over B, this entropy of entanglement becomes the entropy of the output state. Thus, for S of suitable size, all input states get mapped to high entropy output states. We will repeat the analysis below, finding that the maximum allowable size of S will depend on p as described by the following two lemmas. 

**Lemma III.1** _The maps_ fp(|ϕ⟩) = Hp(ϕ[A] ) _on unit vectors (states)_ |ϕ⟩∈ A ⊗ B _,_ 2 ≤|A| ≤|B| _, have expectation_ 

**==> picture [315 x 15] intentionally omitted <==**

_for a uniformly random state_ ϕ _, with a universal constant_ γ _which may be chosen arbitrarily close to_ 3 _for sufficiently large_ |A| _._ 

_Furthermore, for_ p > 1 _, the functions_ fp _are all Lipschitz continuous, with the Lipschitz constant_ Λp _bounded above by_ 

**==> picture [285 x 28] intentionally omitted <==**

**Proof** The first inequality in Eq. (19) is by the monotonicity of the R´enyi entropies in p. For the second, observe f∞(|ϕ⟩) = − ln ∥ϕ[A] ∥∞, so 

**==> picture [218 x 16] intentionally omitted <==**

The expectation of the largest eigenvalue of ϕ[A] has been widely studied in random matrix theory. Just note that |ϕ⟩ is well-approximated by a Gaussian unit vector |Γ⟩, that is, a random vector all of whose real and imaginary components (in any basis) are i.i.d. normal with expectation 0 and variance 1/2|A||B|. (See [51, Appendix].) Indeed, by the triangle inequality, 

**==> picture [120 x 16] intentionally omitted <==**

and the right hand side, for large A and B, is known [52, 53] to be asymptotically 

**==> picture [309 x 40] intentionally omitted <==**

7 

2 “√|A|+[√] |B|” The explicit upper bound of |A||B| has been obtained for matrices with _real_ Gaussian entries [54], but the analogous statement for complex Gaussian entries seems to be unknown. 

Now, for the Lipschitz bound: we proceed as in [50], inferring the general bound from a Lipschitz bound for the R´enyi entropy of a dephased version on ϕ[A] . Fix bases {|j⟩} and {|k⟩} of A and B, respectively, so that we can write |ϕ⟩ =[�] jk[ϕ][jk][|][j][⟩|][k][⟩][,][where][the][coefficients][are][to][be] decomposed into real and imaginary parts: ϕjk = tjk0 + itjk1. 

We actually show that 

**==> picture [458 x 41] intentionally omitted <==**

is p2−p1[|][A][|][1][/][2][−][1][/][2][p][-Lipschitz.][This][implies][the][result][for][f][p][as][follows.][Note][first][that][g][p][(][|][ϕ][⟩][)][≥] fp(|ϕ⟩), with equality if {|j⟩} is an eigenbasis of ϕ[A] . Now, for two vectors |ϕ⟩, |ψ⟩, we may without loss of generality assume that fp(|ψ⟩) ≥ fp(|ϕ⟩), and that {|j⟩} is the eigenbasis of ϕ[A] . Thus, by assumption, 

**==> picture [328 x 25] intentionally omitted <==**

To bound the Lipschitz constant of gp, it is sufficient to find an upper bound on its gradient. It is straightforward to see that 

**==> picture [280 x 40] intentionally omitted <==**

so introducing the notation xj =[�] kz[t][2] jkz[, we have] 

**==> picture [270 x 41] intentionally omitted <==**

which we need to maximize subject to the constraint[�] j[x][j][= 1][.][Since][ (2][p][−][1)][/p][≥][1][, the function] y[(2][p][−][1)][/p] is convex. Therefore, for fixed s =[�] j[x][p] j[≥|][A][|][1][−][p][, the right hand side is maximal when] all the x[p] j[except for one are][ 0][.][Thus,] 

**==> picture [312 x 28] intentionally omitted <==**

and we are done. 

**==> picture [9 x 8] intentionally omitted <==**

**Lemma III.2** _Let_ A _and_ B _be quantum systems with_ 2 ≤|A| ≤|B| _and_ 1 < p ≤∞ _. Then there exists a subspace_ S ⊂ A ⊗ B _of dimension_ 

**==> picture [324 x 34] intentionally omitted <==**

_(with a universal constant_ c _), that contains only states_ |ϕ⟩∈ S _with high entanglement, in the sense that_ 

**==> picture [322 x 15] intentionally omitted <==**

8 

_where_ β = γ�|A|/|B| _is as in Lemma III.1. The probability that a subspace of dimension_ |S| _chosen at random according to the unitarily invariant measure will not have this property is bounded above by_ 

**==> picture [338 x 34] intentionally omitted <==**

_The universal constant_ c _may be chosen to be_ 1/72π[3] _._ 

**Proof** The argument is nearly identical to the proof of Theorem IV.1 in [50], but with an improvement, possible due to the fact the we are looking at a function defined via a norm. (See [55] and [48].) 

First of all, by Levy’s Lemma, for a function f on pure states of A ⊗ B with Lipschitz constant Λ, the random variable f (|ϕ⟩) for a uniformly distributed |ϕ⟩ on the unit sphere in A ⊗ B obeys 

**==> picture [212 x 28] intentionally omitted <==**

(See [50, Lemma III.1] for an exposition.) We apply this to fp, for which we have a Lipschitz bound by Lemma III.1. Furthermore, we can find a δ-net M of cardinality |M| ≤ (5/δ)[2][|][S][|] on the unit vectors in S [50, Lemma III.6]. In other words, for each unit vector |ϕ⟩∈ S there exists a |ϕ ˜⟩∈M such that ∥|ϕ⟩−|ϕ ˜⟩∥2 ≤ δ. Combining the net, the Lipschitz constant and the union bound, we get 

**==> picture [430 x 30] intentionally omitted <==**

which is the probability inequality claimed in the theorem. Moreover, the right hand side is less than 1 if |S| is chosen as stated in the theorem. 

Now, assume we have a subspace S with a δ-net M such that 

**==> picture [451 x 16] intentionally omitted <==**

Denote 

**==> picture [288 x 16] intentionally omitted <==**

where the latter equality is due to the convexity of the norm. Hence, for each unit vector |ϕ⟩∈ S and corresponding |ϕ ˜⟩∈M such that ∥ϕ − ϕ˜∥1 ≤ δ, 

**==> picture [195 x 15] intentionally omitted <==**

˜ where we have used triangle inequality and the trace norm bound on ϕ − ϕ. Consequently, R ≤ r/(1 − δ), and inserting that into Eq. (24) finishes the proof. ⊓⊔ 

Consider now the product channel N ⊗ N[¯] , where N[¯] (ρ) = TrB V ρV[¯][T] is the complex conjugate of N . We will exploit an approximate version of the symmetry used in the random unitary channel counterexamples. Fix orthonormal bases of S, A and B to be used in the definition of maximally entangled states involving these systems. (These have to be the same product bases with respect to which we define the complex conjugate.) 

In the trivial case where |S| = |A ⊗ B|, the isometry V is unitary and the identity V ⊗ V[¯] |Φ⟩ = (V V[¯][T] ⊗ I)|Φ⟩ = |Φ⟩ for the maximally entangled state |Φ⟩[S][1][S][2] implies that 

**==> picture [403 x 15] intentionally omitted <==**

9 

The output of N ⊗ N[¯] will thus be a pure state. In the general case, we will choose |S|/|A ⊗ B| to be large but not trivial, in which case useful bounds can still be placed on the largest eigenvalue of the output state for an input state maximally entangled between S1 and S2. 

**Lemma III.3** _Let_ |Φ⟩[S][1][S][2] _be a state maximally entangled between_ S1 _and_ S2 _as in the previous paragraph._ |S| _Then_ (N ⊗ N[¯] )(Φ[S][1][S][2] ) _has an eigenvalue of at least_ |A||B| _[.]_ 

**Proof** This is an easy calculation again exploiting the U ⊗U[¯] invariance of the maximally entangled state. Note that whereas V is an isometric embedding, V[†] is a partial isometry. More precisely, it can be understood as a unitary U[†] on A ⊗ B followed by a fixed projection P , say onto the first |S| coordinates of A ⊗ B. Now, 

**==> picture [454 x 93] intentionally omitted <==**

and we are done. 

⊓⊔ 

In order to demonstrate violations of additivity, the first step is to bound the minimum output entropy from below for a single copy of the channel. Fix 1 < p ≤∞, let |B| = |A| so that β = γ, set α = δ = 1/2, and then choose |S| according to Lemma III.2. With probability approaching 1 as |A| →∞, 

**==> picture [317 x 15] intentionally omitted <==**

when the subspace S defining the channel is chosen according to the unitary invariant measure. (Since we’re interested in |A| →∞, we may choose any γ > 3.) The same obviously holds for Hp[min] (N[¯] ). Recall that the entropy of the uniform distribution is ln |A| so the minimum entropy is near the maximum possible. Fix a channel such that these lower bounds on Hp[min] (N ) and Hp[min] (N[¯] ) are satisfied. 

By Lemma III.3, 

**==> picture [423 x 34] intentionally omitted <==**

where the λα are the eigenvalues of (N ⊗ N[¯] )(Φ). Substituting the value of |S| from Lemma III.2 into this inequality yields 

**==> picture [425 x 28] intentionally omitted <==**

where the O notation hides only an absolute constant, independent of |A| and p > 1. Thus, the R´enyi entropy of (N ⊗ N[¯] )(Φ) is strictly less than Hp[min] (N ) + Hp[min] (N[¯] ) ≥ 2 ln |A| −O(1). This is a violation of conjecture (11), with the size of the gap approaching ln |A| −O(1) for large |A|. 

**Theorem III.4** _For all_ 1 < p ≤∞ _, there exists a quantum channel for which the inequalities (26) and (28) both hold. The inequalities are inconsistent with the maximal_ p _-norm multiplicativity conjecture._ ⊓⊔ 

10 

Note, however, that changing p also requires changing |S| according Lemma III.2, so we have a sequence of channels violating additivity of the minimal output R´enyi entropy as p decreases to 1, as opposed to a single channel doing so for every p. This prevents us from drawing conclusions about the von Neumann entropy by taking the limit p → 1. Likewise, an examination of Eq. (28) reveals that we also lose control over the two-copy minimum output entropy of a fixed channel as p → 1. 

Another observation comes from the fact that our examples violate additivity by so much: namely that, due to Lemma III.3, the dimension of the subspace S in Lemma III.2 is essentially optimal up to constant factors (depending on p). Any stronger violations of additivity would contradict Eq. (13), the inequality Hp[min] (N ⊗ N[¯] ) ≥ Hp[min] (N ). 

As an aside, it is interesting to observe that violating maximal p-norm multiplicativity has structural consequences for the channels themselves. For example, because entanglementbreaking channels do not violate multiplicativity [56], there must be states |ψ⟩[S][1][S][2] such that (N ⊗ I[S][2] )(ψ) is entangled, despite the fact that N will be a rather noisy channel. (The same conclusions apply to the maps of section II , where the conclusion takes the form that ǫ-randomizing random unitary channels need not be entanglement-breaking.) 

## **IV. THE VON NEUMANN ENTROPY CASE** 

Despite the large violations found for p close to 1, the class of examples presented here do not appear to contradict the minimum output entropy conjecture for the von Neumann entropy. The reason is that the upper bound demonstrated for Hp�(N ⊗ N[¯] )(Φ)� in the previous section rested entirely on the existence of one large eigenvalue for (N ⊗ N[¯] )(Φ). The von Neumann entropy is not as sensitive to the value of a single eigenvalue as are the R´enyi entropies for p > 1 and, consequently, does not appear to exhibit additivity violations. With a bit of work, it is possible to make these observations more rigorous. 

**Lemma IV.1** _Let_ |Φ⟩[S][1][S][2] _be a maximally entangled state between_ S1 _and_ S2 _. Assuming that_ |A| ≤|B| ≤ |S| _,_ 

**==> picture [368 x 28] intentionally omitted <==**

_where “_ dU _” is the normalized Haar measure on_ R ⊗ S =[∼] A ⊗ B _._ 

A description of the calculation can be found in Appendix A. Let the eigenvalues of (N ⊗ N[¯] )(Φ) be equal to λ1 ≥ λ2 ≥· · · ≥ λ|A|2. For a typical U , Lemmas III.3 and IV.1 together imply that 

**==> picture [282 x 31] intentionally omitted <==**

Thus, aside from λ1, the eigenvalues λj must be quite small. A typical eigenvalue distribution is plotted in Figure 1. If we define λ[˜] j = λj/(1 − λ1), then[�] j>1[λ][˜][j][= 1][ and] 

**==> picture [346 x 26] intentionally omitted <==**

An application of the grouping property then gives us a good lower bound on the von Neumann entropy: 

**==> picture [401 x 15] intentionally omitted <==**

11 

**==> picture [357 x 268] intentionally omitted <==**

**----- Start of picture text -----**<br>
0 Spectrum of the output density operator<br>10<br>−2<br>10<br>−4<br>10<br>−6<br>10<br>−8<br>10<br>−10<br>10<br>0 100 200 300 400 500 600<br>Eigenvalue index<br>Eigenvalue<br>**----- End of picture text -----**<br>


FIG. 1: Typical eigenvalue spectrum of (N ⊗ N[¯] )(Φ) when |R| = 3 and |A| = |B| = 24. The eigenvalues are plotted in increasing order from left to right. The green dashed line corresponds to |S|/(|A||B|) = 1/3, which is essentially equal to the largest eigenvalue. The red solid line represents the value (1− |A|S||B| |[)][/][|][A][|][2][= 1][/][864.] If the density operator were maximally mixed aside from its largest eigenvalue, all but that one eigenvalue would fall on this line. While that is not the case here or in general, the remaining eigenvalues are nonetheless sufficiently small to ensure that the density operator has high von Neumann entropy. 

where h is the binary entropy function. This entropy is nearly as large as it can be and, in particular, as large as H[min] (N ) + H[min] (N[¯] ) according to Theorem IV.1 of [50], the von Neumann entropy version of Lemma III.2. 

## **V. DISCUSSION** 

The counterexamples presented here demonstrate that the maximal p-norm multiplicativity conjecture and, equivalently, the minimum output p-R´enyi entropy conjecture are false for all 1 < p ≤∞. The primary motivation for studying this conjecture was that it is a natural strengthening of the minimum (von Neumann) output entropy conjecture, which is of fundamental importance in quantum information theory. In particular, since the multiplicativity conjecture was formulated, most attempts to prove the minimum output entropy conjecture for special cases actually proved maximal p-norm multiplicativity and then took the limit as p decreases to 1. This strategy, we now know, cannot be used to prove the conjecture in general. 

From that perspective, it would seem that the results in this paper cast doubt on the validity of the minimum output entropy conjecture itself. However, as we have shown, the examples explored here appear to be completely consistent with the conjecture, precisely because the von Neumann entropy is more difficult to perturb than the R´enyi entropies of order p > 1. It is therefore still possible that the p = 1 conjecture could be demonstrated using subtle variants of p-norm multiplicativity such as exact or approximate multiplicativity in a channel-dependent 

12 

## interval (1, 1 + δ). 

Another strategy that is still open would be to approach the von Neumann minimum output entropy via R´enyi entropies for p < 1. It is possible that additivity holds there even as it fails for p > 1. That is not, unfortunately, a very well-informed speculation. With few exceptions [57], there has been very little research on the additivity question in the regime p < 1, even though many arguments can be easily adapted to this parameter region. (Eq. (13), for example, holds for all 0 < p.) Unfortunately, since the time the examples presented here were first circulated, counterexamples for p close to 0 were also discovered [58], casting doubt on the conjecture for the whole set of R´enyi entropies with p < 1. Indeed, as in the current paper, those examples are based on influencing a single eigenvalue of the output state of the tensor product channel; while here we increase the largest one, there the smallest is suppressed. 

Thus, while it seems doubtful that the examples of channels presented here will have direct implications for the addivity of the minimum von Neumann entropy, we think that they are still very useful as a new class of test cases. Indeed, as we remarked earlier, our examples eliminate what had been the previously favoured route to the conjecture via the output p-norms. 

As a final comment, while this paper has demonstrated that the maximal p-norm additivity conjecture fails for p > 1, all the counterexamples presented here have been nonconstructive. For the examples based on ǫ-randomizing maps, all the known explicit constructions (by Ambainis and Smith [59] or via iterated quantum expander maps [60, 61]) only give bounds in the 2-norm, which do imply bounds on the output p-norm but those are too weak to yield counterexamples to multiplicativity. Likewise, the counterexamples based on generic quantum channels rely on the existence of large subspaces containing only highly entangled states. Even when the entanglement is quantified using von Neumann entropy, in which case the existence of these subspaces was demonstrated in 2003 [50], not a single explicit construction is known. The culprit, as in many other related contexts [62], is our use of the probabilistic method. Since we don’t have any _explicit_ counterexamples, only a proof that counterexamples exist, it remains an open problem to “derandomize” our argument. 

## **Acknowledgments** 

We would like to thank Fr´ed´eric Dupuis and Debbie Leung for an inspiring late-night conversation at the Perimeter Institute, Aram Harrow for several insightful suggestions, and Mary Beth Ruskai for discussions on the additivity conjecture. We also thank BIRS for their hospitality during the Operator Structures in Quantum Information workshop, which rekindled our interest in the additivity problem. PH was supported by the Canada Research Chairs program, a Sloan Research Fellowship, CIFAR, FQRNT, MITACS, NSERC and QuantumWorks. AW received support from the U.K. EPSRC, the Royal Society and the European Commission (project “QAP”). 

13 

## **APPENDIX A: PROOF OF LEMMA IV.1** 

We will estimate the integral, in what is perhaps not the most illuminating way, by expressing it in terms of the matrix entries of U . Let Us,ab =[R] ⟨0|[S] ⟨s|U |a⟩[A] |b⟩[B] . Expanding gives 

**==> picture [453 x 68] intentionally omitted <==**

Following [63, 64], the non-zero terms in the sum can be represented using a simple graphical notation. Make two parallel columns of four dots, then label the left-hand dots by the indices (s1, s2, s[′] 1[, s][′] 2[)][ and][the right-hand][dots by][the indices][ ⃗v][=][(][a][2][b][2][, a][′] 1[b][1][, a][′] 2[b][′] 2[, a][1][b][′] 1[)][.][Join dots with a] solid line if the corresponding U[¯] matrix entry appears in Eq. (A1). Since terms integrate to a nonzero value only if the vector of U indices ⃗w = (a1b1, a[′] 2[b][2][, a][′] 1[b][′] 1[, a][2][b][′] 2[)][ is a permutation of the vector] of U[¯] indices, a non-zero integral can be represented by using a dotted line to connect left-hand and right-hand dots whenever the corresponding U matrix entry appears in the integral. 

Assuming for the moment that the vertex labels in the left column are all distinct and likewise for the right column, the integral evaluates to the Weingarten function Wg(π), where π is the permutation such that wi = vπ(i). For the rough estimate required here, it is sufficient to know that Wg(π) = Θ�(|A||B|)[−][4][−|][π][|][�] , where |π| is the minimal number of factors required to write π as a product of transpositions, and that Wg(e) = (|A||B|)[−][4][�] 1 + O(|A|[−][2] |B|[−][2] )� [65]. 

The dominant contribution to Eq. (A1) comes from the “stack” diagram 

**==> picture [117 x 71] intentionally omitted <==**

in which the solid and dashed lines are parallel and for which the contribution is positive and approximately equal to 

**==> picture [417 x 42] intentionally omitted <==**

(The expression on the left-hand side would be exact but for the terms in which vertex labels are not distinct.) To obtain an estimate of Eq. (A1), it is then sufficient to examine the other terms and confirm that they are all of smaller asymptotic order than this. There are six diagrams representing transpositions, and their associated (negative) contributions are 

**==> picture [400 x 93] intentionally omitted <==**

14 

**==> picture [398 x 92] intentionally omitted <==**

For permutations π such that |π| > 1, the Weingarten function is significantly suppressed: Wg(π) = O(|A|[−][6] |B|[−][6] ). Moreover, for a given diagram type, the requirement that wi = vπ(i) can only hold if at least two pairs of the indices a1, a2, a[′] 1[, a][′] 2[, b][1][, b][2][, b][′] 1[, b][′] 2[are identical.][The contri-] bution from such diagrams is therefore O(|S|[2] |A|[−][4] |B|[−][2] ). 

To finish the proof, it is necessary to consider integrals in which the vertex labels on the left- or the right-hand side of a diagram are not all distinct. In this more general case, choosing a set C of representatives for the conjugacy classes of the permutation group on four elements, the value of the integral can be written 

**==> picture [271 x 25] intentionally omitted <==**

where 

**==> picture [311 x 34] intentionally omitted <==**

These formulas have a simple interpretation. Symmetry in the vertex labels introduces ambiguities in the diagrammatic notation; the formula states that every one of the diagrams consistent with a given vertex label set must be counted, and with a defined dimension-independent multiplicity. Conveniently, our crude estimates have already done exactly that, ignoring the multiplicities. The only case for which we need to know the multiplicities, moreover, is for contributions to the dominant term, which we want to know exactly and not just up to a constant multiple. 

We claim that in the sum (A1) there are at most O(|S|[4] |A||B|[3] ) terms with vertex label symmetry. The total contribution for terms with vertex label symmetries τ and σ in which |τπσ| ≥ 1 is therefore of size O(|S|[2] |A|[−][4] |B|[−][2] ) and does not affect the dominant term. To see why the claim holds, fix a diagram type and recall that the requirement wi = vπ(i) for a permutation π can only hold if at least two pairs of the indices a1, a2, a[′] 1[, a][′] 2[, b][1][, b][2][, b][′] 1[, b][′] 2[are identical.][Equality is achieved] only when all the A indices or all the B indices are aligned, corresponding to the following two diagrams: 

**==> picture [256 x 72] intentionally omitted <==**

For the first diagram, using the fact that |A| ≤|B| ≤|S|, it is easy to check that imposing the extra constraint that either the top or bottom two S or AB vertex labels match singles at most O(|S|[4] |A||B|[3] ) terms from Eq. (A1). Similar reasoning applies to the second diagram, but imposing the constraint instead on rows one and four, or two and three. For all other diagram types, at least four pairs of the indices a1, a2, a[′] 1[, a][′] 2[, b][1][, b][2][, b] 1[′][, b][′] 2[are][identical.][(The][number][of matching][A] 

15 

and B indices is necessarily even.) In a term for which the vertex labels are not all distinct, either a pair of S indices or a further pair of A or B indices must be identical. In the latter case, there must exist an identical A pair _and_ an identical B pair among all the pairs. Again using |A| ≤|B| ≤|S|, there can be at most O(|S|[4] |B|[3] ) such terms per diagram type, which demonstrates the claim. 

We are thus left to consider integrals with vertex label symmetry and N (e) = 0 in Eq. (A3). If N (e) = 1, then our counting was correct and there is no problem. It is therefore sufficient to bound the number of integrals in which N (e) > 1. This can occur only in terms with at least 2 vertex label symmetries. Running the argument of the previous paragraph again, for the two diagrams with A or B indices all aligned, this occurs in at most O(|S|[4] |B|[2] ) terms. For the rest of the cases, it is necessary to impose equality on yet another pair of indices, leading again to at most O(|S|[4] |B|[2] ) terms. Since Wg(e) = O(|A|[−][4] |B|[−][4] ), these contributions are collectively O(|S|[2] |A|[−][4] |B|[−][2] ). 

The bound on the error term in Eq. (29) arises by substituting the inequalities |S| ≤|A||B| and |A| ≤|B| into each of the estimates calculated above. 

- [1] B. Schumacher. Quantum coding. _Physical Review A_ , 51:2738–2747, 1995. 

- [2] R. Jozsa and B. Schumacher. A new proof of the quantum noiseless coding theorem. _J. Mod. Opt._ , 41:2343–2349, 1994. 

- [3] J. Pierce. The early days of information theory. _IEEE Transactions on Information Theory_ , 19(1):3–8, 1973. 

- [4] J. P. Gordon. Noise at optical frequencies; information theory. In P. A. Miles, editor, _Quantum electronics and coherent light; Proceedings of the international school of physics Enrico Fermi, Course XXXI_ , pages 156– 181, New York, 1964. Academic Press. 

- [5] A. S. Holevo. Information theoretical aspects of quantum measurements. _Probl. Info. Transm. (USSR)_ , 9(2):31–42, 1973. Translation: Probl. Info. Transm. vol. 9, pp. 177-183, 1973. 

- [6] P. Hausladen, R. Jozsa, B. Schumacher, M. Westmoreland, and W. K. Wootters. Classical information capacity of a quantum channel. _Physical Review A_ , 54:1869–1876, 1996. 

- [7] A. S. Holevo. The capacity of the quantum channel with general signal states. _IEEE Trans. Inf. Theory_ , 44:269–273, 1998. 

- [8] B. Schumacher and M. D. Westmoreland. Sending classical information via noisy quantum channels. _Physical Review A_ , 56:131–138, 1997. 

- [9] P. W. Shor. Equivalence of additivity questions in quantum information theory. _Communications in Mathematical Physics_ , 246:453–472, 2004. arXiv:quant-ph/0305035. 

- [10] A. A. Pomeransky. Strong superadditivity of the entanglement of formation follows from its additivity. _Physical Review A_ , 68(3):032317–+, September 2003. arXiv:quant-ph/0305056. 

- [11] K. M. R. Audenaert and S. L. Braunstein. On strong superadditivity of the entanglement of formation. _Communications in Mathematical Physics_ , 246:443–452, 2004. arXiv:quant-ph/0303045. 

- [12] K. Matsumoto, T. Shimono, and A. Winter. Remarks on additivity of the Holevo channel capacity and of the entanglement of formation. _Communications in Mathematical Physics_ , 246:427–442, 2004. arXiv:quant-ph/0206148. 

- [13] C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, and W. K. Wootters. Mixed-state entanglement and quantum error correction. _Physical Review A_ , 54:3824–3851, 1996. arXiv:quant-ph/9604024. 

- [14] P. M. Hayden, M. Horodecki, and B. M. Terhal. The asymptotic entanglement cost of preparing a quantum state. _Journal of Physics A: Mathematical and General_ , 34:6891–6898, 2001. arXiv:quant-ph/0008134. 

- [15] G. Vidal, W. D¨ur, and J. I. Cirac. Entanglement cost of bipartite mixed states. _Physical Review Letters_ , 89(2):027901–+, 2002. arXiv:quant-ph/0112131. 

- [16] K. Matsumoto and F. Yura. Entanglement cost of antisymmetric states and additivity of capacity of some quantum channels. _Journal of Physics A: Mathematical and General_ , 37:L167–L171, 2004. arXiv:quant-ph/0306009. 

- [17] K. G. H. Vollbrecht and R. F. Werner. Entanglement measures under symmetry. _Physical Review A_ , 64(6):062307–+, 2001. arXiv:quant-ph/0010095. 

- [18] C. King and M. B. Ruskai. Minimal entropy of states emerging from noisy quantum channels. _IEEE_ 

16 

_Transactions on Information Theory_ , 47(1):192–209, 2001. arXiv:quant-ph/9911079. 

- [19] S. Osawa and H. Nagaoka. Numerical experiments on the capacity of quantum channel with entangled input states. _IEICE Transactions on Fundamentals of Electronics, Communications and Computer Sciences_ , E84-A(10):2583–2590, 2001. arXiv:quant-ph/0007115. 

- [20] G. G. Amosov, A. S. Holevo, and R. F. Werner. On some additivity problems of quantum information theory. _Probl. Inform. Transm._ , 36(4):25, 2000. 

- [21] G. G. Amosov and A. S. Holevo. On the multiplicativity conjecture for quantum channels. arXiv:mathph/0103015, March 2001. 

- [22] C. King. Additivity for unital qubit channels. _Journal of Mathematical Physics_ , 43(10):4641–4643, 2002. arXiv:quant-ph/0103156v1. 

- [23] A. Fujiwara and T. Hashizum´e. Additivity of the capacity of depolarizing channels. _Physics Letters A_ , 299:469–475, July 2002. 

- [24] C. King. The capacity of the quantum depolarizing channel. _IEEE Transactions on Information Theory_ , 49(1):221–229, 2003. arXiv:quant-ph/0204172. 

- [25] A. S. Holevo. Quantum coding theorems. _Russ. Math. Surv._ , 53:1295–1331, 1998. 

- [26] C. King. Maximization of capacity and p-norms for some product channels. arXiv:quant-ph/0103086, 2001. 

- [27] P. W. Shor. Additivity of the classical capacity of entanglement-breaking quantum channels. _Journal of Mathematical Physics_ , 43:4334–4340, 2002. arXiv:quant-ph/0201149. 

- [28] I. Devetak and P. W. Shor. The capacity of a quantum channel for simultaneous transmission of classical and quantum information. _Communications in Mathematical Physics_ , 256:287–303, June 2005. 

- [29] C. King, K. Matsumoto, M. Nathanson, and M. B. Ruskai. Properties of conjugate channels with applications to additivity and multiplicativity. arXiv:quant-ph/0509126, 2005. 

- [30] J. Cortese. Holevo-Schumacher-Westmoreland channel capacity for a class of qudit unital channels. _Physical Review A_ , 69(2):022302–+, 2004. 

- [31] N. Datta, A. S. Holevo, and Y. M. Suhov. A quantum channel with additive minimum output entropy. arXiv:quant-ph/0403072, 2004. 

- [32] M. Fukuda. Extending additivity from symmetric to asymmetric channels. _Journal of Physics A: Mathematical and General_ , 38:L753–L758, November 2005. arXiv:quant-ph/0505022. 

- [33] A. S. Holevo. Additivity of classical capacity and related problems. Available online at: http://www.imaph.tu-bs.de/qi/problems/10.pdf, 2004. 

- [34] A. S. Holevo. The additivity problem in quantum information theory. In _Proceedings of the International Congress of Mathematicians, Madrid, Spain, 2006_ , Publ. EMS, pages 999–1018, Zurich, 2007. 

- [35] C. King and M. B. Ruskai. Comments on multiplicativity of maximal p-norms when p= 2. _Quantum Information and Computation_ , 4:500–512, 2004. arXiv:quant-ph/0401026. 

- [36] C. King, M. Nathanson, and M. B. Ruskai. Multiplicativity properties of entrywise positive maps. _Linear algebra and its applications_ , 404:367–379, 2005. arXiv:quant-ph/0409181. 

- [37] A. Serafini, J. Eisert, and M. M. Wolf. Multiplicativity of maximal output purities of Gaussian channels under Gaussian inputs. _Phys. Rev. A_ , 71(1):012320–+, January 2005. 

- [38] V. Giovannetti and S. Lloyd. Additivity properties of a Gaussian channel. _Physical Review A_ , 69:062307, 2004. arXiv:quant-ph/0403075. 

- [39] I. Devetak, M. Junge, C. King, and M. B. Ruskai. Multiplicativity of completely bounded p-norms implies a new additivity result. _Communications in Mathematical Physics_ , 266:37–63, August 2006. 

- [40] S. Michalakis. Multiplicativity of the maximal output 2-norm for depolarized Werner-Holevo channels. arXiv:0707.1722, 2007. 

- [41] R. F. Werner and A. S. Holevo. Counterexample to an additivity conjecture for output purity of quantum channels. _Journal of Mathematical Physics_ , 43:4353–4357, 2002. arXiv:quant-ph/0203003. 

- [42] R. Alicki and M. Fannes. Note on multiple additivity of minimal Renyi entropy output of the Werner-Holevo channels. _Open Systems and Information Dynamics_ , 11(4):339–342, 2005. arXiv:quantph/0407033. 

- [43] N. Datta. Multiplicativity of maximal p-norms in Werner-Holevo channels for 1 < p < 2. arXiv:quantph/0410063, 2004. 

- [44] V. Giovannetti, S. Lloyd, and M. B. Ruskai. Conditions for multiplicativity of maximal p -norms of channels for fixed integer p. _Journal of Mathematical Physics_ , 46:042105, 2005. arXiv:quant-ph/0408103. 

- [45] A. Winter. The maximum output p-norm of quantum channels is not multiplicative for any p>2. 

17 

arXiv:0707.0402, 2007. 

- [46] P. Hayden. The maximal p-norm multiplicativity conjecture is false. arXiv.org:0707.3291, 2007. 

- [47] P. Hayden, D. Leung, P. W. Shor, and A. Winter. Randomizing Quantum States: Constructions and Applications. _Communications in Mathematical Physics_ , 250:371–391, 2004. 

- [48] G. Aubrun. On almost randomizing channels with a short Kraus decomposition. arXiv.org:0805.2900v2, 2008. 

- [49] V. I. Paulsen. _Completely bounded maps and dilations_ . Longman Scientific and Technical, New York, 1986. 

- [50] P. Hayden, D. W. Leung, and A. Winter. Aspects of generic entanglement. _Communications in Mathematical Physics_ , 265:95–117, 2006. arXiv:quant-ph/0407049. 

- [51] C.H. Bennett, P. Hayden, D.W. Leung, P.W. Shor, and A. Winter. Remote preparation of quantum states. _IEEE Transactions on Information Theory_ , 51(1):56–74, Jan. 2005. arXiv:quant-ph/0307100. 

- [52] S. Geman. A Limit Theorem for the Norm of Random Matrices. _Annals of Probability_ , 8(2):252–261, 1980. 

- [53] I. M. Johnstone. On the distribution of the largest eigenvalue in principal components analysis. _Annals of Statistics_ , 29(2):295–327, 2001. 

- [54] K. R. Davidson and S. J. Szarek. Local Operator Theory, Random Matrices and Banach Spaces. In W. B. Johnson and J. Lindenstrauss, editors, _Handbook of the Geometry of Banach Spaces, Vol. I_ , chapter 8, pages 317–366. Elsevier, 2001. 

- [55] M. Ledoux. _The concentration of measure phenomenon_ , volume 89 of _Mathematical Surveys and Monographs_ . American Mathematical Society, 2001. 

- [56] C. King. Maximal p-norms of entanglement breaking channels. _Quantum Information and Computation_ , 3(2):186–190, 2003. arXiv:quant-ph/0212057. 

- [57] M. M. Wolf and J. Eisert. Classical information capacity of a class of quantum channels. _New Journal of Physics_ , 7:93–+, 2005. arXiv:quant-ph/0412133. 

- [58] T. Cubitt, A. W. Harrow, D. Leung, A. Montanaro, and A. Winter. Counterexamples to additivity of minimum output p-R´enyi entropy for p close to 0. arXiv.org:0712.3628v2, 2007. 

- [59] A. Ambainis and A. Smith. Small pseudo-random families of matrices: Derandomizing approximate quantum encryption. In _Proc. RANDOM_ , LNCS 3122, pages 249–260. Springer, 2004. arXiv.org:quantph/0404075. 

- [60] A. Ben-Aroya and A. Ta-Shma. Quantum expanders and the quantum entropy difference problem. arXiv.org:quant-ph/0702129, 2007. 

- [61] M. B. Hastings. Random unitaries give quantum expanders. _Physical Review A_ , 76(3):032315–+, 2007. arXiv:0706.0556. 

- [62] D. P´erez-Garc´ıa, M. M. Wolf, C. Palazuelos, I. Villanueva, and M. Junge. Unbounded Violation of Tripartite Bell Inequalities. _Communications in Mathematical Physics_ , 279(2):455–486, 2008. arXiv:quantph/0702189. 

- [63] S. Aubert and C. S. Lam. Invariant integration over the unitary group. _Journal of Mathematical Physics_ , 44:6112–6131, 2003. arXiv:math-ph/0307012. 

- [64] S. Aubert and C. S. Lam. Invariant and group theoretical integrations over the U(n) group. _Journal of Mathematical Physics_ , 45:3019–3039, 2004. arXiv:math-ph/0405036. 

- [65] B. Collins and P. Sniady.[´] Integration with respect to the Haar measure on unitary, orthogonal and symplectic group. _Communications in Mathematical Physics_ , 264:773–795,2006. arXiv:math-ph/0402073. 

