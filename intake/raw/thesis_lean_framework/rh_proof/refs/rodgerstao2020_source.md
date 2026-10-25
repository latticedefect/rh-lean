Forum of Mathematics, Pi (2021), vol. ???, e1, 61 pages doi:??? 

1 

# THE DE BRUIJN-NEWMAN CONSTANT IS NON-NEGATIVE 

BRAD RODGERS[1] and TERENCE TAO[2] 

> 1Dept. of Math. and Stat., Queen’s University, Kingston ON K7L 3N6, Canada; brad.rodgers@queensu.ca 

2Department of Mathematics, UCLA, Los Angeles CA 90095, USA; tao@math.ucla.edu 

Received ??? 

Abstract 

For each t ∈ R, define the entire function 

**==> picture [112 x 21] intentionally omitted <==**

where Φ is the super-exponentially decaying function 

**==> picture [162 x 24] intentionally omitted <==**

Newman showed that there exists a finite constant Λ (the de Bruijn-Newman constant) such that the zeroes of Ht are all real precisely when t ≥ Λ. The Riemann hypothesis is the equivalent to the assertion Λ ≤ 0, and Newman conjectured the complementary bound Λ ≥ 0. 

In this paper we establish Newman’s conjecture. The argument proceeds by assuming for contradiction that Λ < 0, and then analyzing the dynamics of zeroes of Ht (building on the work of Csordas, Smith, and Varga) to obtain increasingly strong control on the zeroes of Ht in the range Λ < t ≤ 0, until one establishes that the zeroes of H0 are in local equilibrium, in the sense that locally behave (on average) as if they were equally spaced in an arithmetic progression, with gaps staying close to the global average gap size. But this latter claim is inconsistent with the known results about the local distribution of zeroes of the Riemann zeta function, such as the pair correlation estimates of Montgomery. 

2010 Mathematics Subject Classification: 11M06 (primary) 

> © The Author(s) 2021. This is an Open Access article, distributed under the terms of the Creative Commons Attribution licence (<http://creativecommons.org/licenses/by/3.0/>), which permits unrestricted re-use, distribution, and reproduction in any medium, provided the original work is properly cited. 

Brad Rodgers and Terence Tao 

2 

## 1. Introduction 

Let H0 : C → C denote the function 

**==> picture [215 x 26] intentionally omitted <==**

where ξ denotes the Riemann xi function 

**==> picture [233 x 23] intentionally omitted <==**

and ζ is the Riemann zeta function. Then H0 is an entire even function with functional equation H0(z) = H0(z), and the Riemann hypothesis is equivalent to the assertion that all the zeroes of H0 are real. 

It is a classical fact (see [30, p. 255]) that H0 has the Fourier representation 

**==> picture [122 x 25] intentionally omitted <==**

where Φ is the super-exponentially decaying function 

**==> picture [267 x 29] intentionally omitted <==**

The sum defining Φ(u) converges absolutely for negative u also. From Poisson summation one can verify that Φ satisfies the functional equation Φ(u) = Φ(−u) (i.e., Φ is even). 

De Bruijn [4] introduced the more general family of functions Ht : C → C for t ∈ R by the formula 

**==> picture [238 x 25] intentionally omitted <==**

As noted in [11, p.114], one can view Ht as the evolution of H0 under the backwards heat equation ∂tHt(z) = −∂zzHt(z). As with H0, each of the Ht are entire even functions with functional equation Ht(z) = Ht(z). From results of P´olya [22] it is known that Ht has purely real zeroes for some t then Ht[′] has purely real zeroes for all t[′] > t. De Bruijn showed that the zeroes of Ht are purely real for t ≥ 1/2. Strengthening these results, Newman [18] showed that there is an absolute constant −∞ < Λ ≤ 1/2, now known as the De Bruijn-Newman constant, with the property that Ht has purely real zeroes if and only if t ≥ Λ. The Riemann hypothesis is then clearly equivalent to the upper bound Λ ≤ 0. Newman conjectured the complementary lower bound Λ ≥ 0, and noted that this conjecture asserts that if the Riemann hypothesis is true, it is only “barely so”. 

The De Bruijn-Newman constant is non-negative 

3 

Table 1. Previous lower bounds on Λ. Dates listed are publication dates. The final four results use the method of Csordas, Smith, and Varga [11]. 

|Lower bound onΛ|Reference|
|---|---|
|−∞|Newman 1976 [18]|
|−50|Csordas-Norfolk-Varga 1988 [8]|
|−5|te Riele 1991 [29]|
|−0.385|Norfolk-Ruttan-Varga 1992 [19]|
|−0.0991|Csordas-Ruttan-Varga 1991 [10]|
|−4.379×10−6|Csordas-Smith-Varga 1994 [11]|
|−5.895×10−9|Csordas-Odlyzko-Smith-Varga 1993 [9]|
|−2.63×10−9|Odlyzko 2000 [20]|
|−1.15×10−11|Saouter-Gourdon-Demichel 2011 [23]|



As progress towards this conjecture, several lower bounds on Λ were established: see Table 1. 

We also mention that the upper bound Λ ≤ 1/2 of de Bruijn [4] was sharpened slightly[1] by Ki, Kim, and Lee [14] to Λ < 1/2. See also [25], [5] on work on variants of Newman’s conjecture, and [3, Chapter 5] for a survey. 

The main result of this paper is to affirmatively settle Newman’s conjecture: 

## Theorem 1. One has Λ ≥ 0. 

We now discuss the methods of proof. Starting from the work of CsordasSmith-Varga [11], the best lower bounds on Λ were obtained by exploiting the following repulsion phenomenon: if Λ was significantly less than zero, then adjacent zeroes of H0 (or of the Riemann ξ function) cannot be too close to each other (as compared with the other nearby zeroes). See [11, Theorem 1] for a precise statement. In particular, a negative value of Λ gives limitations on the quality of “Lehmer pairs” [15], which roughly speaking refer to pairs of adjacent zeroes of the Riemann zeta function that are significantly closer to each other than the average spacing of zeroes at that level. The lower bounds on Λ in [11], [9], [20], [23] then follow from numerically locating Lehmer pairs of increasingly high quality. (See also [26] for a refinement of the Lehmer pair concept used in the above papers.) 

In principle, one could settle Newman’s conjecture by producing an infinite sequence of Lehmer pairs of arbitrarily high quality. As suggested in [20], we were able to achieve this under the Gaussian Unitary Ensemble (GUE) 

> 1 Added in press: this bound has recently been improved to Λ ≤ 0.22 in [21]. 

Brad Rodgers and Terence Tao 

4 

hypothesis on the asymptotic distribution of zeroes of the Riemann zeta function; we do not detail this computation here[2] as it is superseded by our main result. However, without the GUE hypothesis, the known upper bounds on narrow gaps between zeroes (e.g. [6]) do not appear to be sufficient to make this strategy work, even if one assumes the Riemann Hypothesis (which one can do for Theorem 1 without loss of generality). Instead, we return to the analysis in [11] and strengthen the repulsion phenomenon to a relaxation to local equilibrium phenomenon: if Λ is negative, then the zeroes of H0 are not only repelled from each other, but will nearly always be arranged locally as an approximate arithmetic[3] progression, with the gaps between zero mostly staying very close to the global average gap that is given by the Riemann-von Mangoldt formula. 

To obtain the local relaxation to equilibrium under the hypothesis that Λ < 0 requires a sequence of steps in which we obtain increasingly strong control on the distribution of zeroes of Ht for Λ < t ≤ 0 (actually for technical reasons we will need to move t away from Λ as the argument progresses, restricting instead to ranges such as Λ/2 ≤ t ≤ 0 or Λ/4 ≤ t ≤ 0). The first step is to obtain Riemannvon Mangoldt type formulae for the number of zeroes of Ht in an interval such as [0, T ] or [T, T + α] where T ≥ 2 and 0 < α ≤ o(T ). When t = 0, we can obtain asymptotics of 4[T] π[log] 4[T] π[−] 4[T] π[+][ O][(log][ T][)][and] 4απ[log][ T][+][ o][(log][ T][)][by][the] classical Riemann-von Mangoldt formula and a result of Littlewood respectively; this gives good control on the zeroes down to length scales α ≍ 1. For Λ < t < 0, we were only able to obtain the weaker bounds of 4[T] π[log] 4[T] π[−] 4[T] π[+][ O][(log][2][ T][) and] α[+][ o][(log][2][ T][)][respectively][down][to][length][scales][α][≍][log][ T][,][but][it][turns] 4π[log][ T] out that these bounds still (barely) suffice for our arguments; see Section 3. A key input in the proof of the Riemann-von Mangoldt type formula will be some upper and lower bounds for Ht(x − iy) when y is comparable to log x; see Lemma 4 for a precise statement. The main tool used to prove these bounds is the saddle point method, in which various contour integrals are shifted until they resemble the integral for the Gamma function, to which the Stirling approximation may be applied. 

It was shown in [11] that in the region Λ < t ≤ 0, the zeroes x j(t) of Ht are simple, and furthermore evolve according to the system of ordinary differential equations 

**==> picture [229 x 29] intentionally omitted <==**

2 A sketch of the argument may be found at terrytao.wordpress.com/2018/01/20. 

> 3 To illustrate the equilibrium nature of arithmetic progressions under backwards heat flow, consider the entire functions Ft(z) ≔ e[tu][2] cos(zu) for some fixed real u > 0. These functions all have zeroes on the arithmetic progression { 2π(ku+[1] 2[)] : k ∈ Z} and solve the backwards heat equation ∂tFt = −∂zzF. 

5 

The De Bruijn-Newman constant is non-negative 

see Theorem 11 for a more precise statement. One can view this equation as describing the dynamics of a system of “particles” x j, in which every pair of particles x j, xk experiences a repulsion[4] that is inversely proportional to their separation. By refining the analysis in [11], we can obtain a more quantitative lower bound on the gap x j+1(t) − x j(t) between adjacent “particles” (zeroes), in particular establishing a bound of the form 

**==> picture [152 x 25] intentionally omitted <==**

for all large j in the range Λ/2 ≤ t ≤ 0; see Proposition 13 for a more precise statement. While far from optimal, this bound almost allows one to define the Hamiltonian 

**==> picture [133 x 28] intentionally omitted <==**

although in practice we will have to apply some spatial cutoffs in j, k to make this series absolutely convergent. For the sake of this informal overview we ignore this cutoff issue for now. The significance of this quantity is that the system (5) can (formally, at least) be viewed as the gradient flow for the Hamiltonian H(t). In particular, there is a formal monotonicity formula 

**==> picture [204 x 10] intentionally omitted <==**

where the energy E(t) is defined as 

**==> picture [120 x 29] intentionally omitted <==**

Again, in practice one needs to apply spatial cutoffs to j, k to make this quantity finite, and one then has to treat various error terms arising from this cutoff, which among other things “renormalizes” the summands |x j(t)−1xk(t)|[2][so][that][the][renor-] malized energy vanishes when the zeroes are arranged in the equilibrium state of an arithmetic progression; we ignore these issues for the current discussion. A further formal calculation indicates that E(t) is monotone non-increasing in time (so that H(t) is formally convex in time, as one would expect for the gradient flow of a convex Hamiltonian). Exploiting (a variant of) the equation (6), we are 0 able to control integrated energies that resemble the quantities �Λ/2[E][(][t][)][ dt][;][see] 

> 4 We caution however that the dynamics here are not Newtonian in nature, since (5) prescribes the velocity ∂t xk of each particle rather than the acceleration ∂[2] t[x][k][. Nevertheless we found the physical] analogy to be helpful in locating the arguments used in this paper. 

6 

Brad Rodgers and Terence Tao 

first the weak preliminary integrated energy bound in Proposition 15, and then the final integrated energy bound in Theorem 17. By exploiting local monotonicity properties of the energy (and using a pigeonholing argument of Bourgain [2]), we can then obtain good control (a truncated version of) the energy E(t) at time t = 0, which intuitively reflects the assertion that the “particles” x j(t) are close to local equilibrium at time t = 0. This implies that the zeroes of the Riemann zeta function behave locally like an arithmetic progression on the average. However, this can be ruled out by the existing results on the local distribution of zeroes, such as pair correlation estimates of Montgomery [16]. As it turns out, it will be convenient to make use of a closely related estimate of Conrey, Ghosh, Goldston, Gonek, and Heath-Brown [7]. 

It may be possible to use the methods of this paper to also address the generalized Newman conjecture introduced in [25], but we do not pursue this direction here[5] . 

Remark 2. It is interesting to compare this with the results in [14, Theorem 1.14], which show that regardless of the value of Λ, the zeroes of Ht will be spaced like an arithmetic progression on average for any positive t. 

Remark 3. Added in press: we note that in forthcoming work, Alex Dobner has found a proof that Λ ≥ 0 which avoids the heat equation approach we have used here. Dobner’s approach instead relies on a Riemann-Siegel type approximation for Ht in order to demonstrate the existence of zeros off the critical line. There is also some very intriguing numerical work of Rudolph Dwars (see the comments to terrytao.wordpress.com/2018/12/28) that suggest that many of the zeroes of Ht, t < 0 away from the critical line organize around deterministic curves. 

1.1. Acknowledgments. The first author received partial support from the NSF grant DMS-1701577 and an NSERC grant. The second author is supported by NSF grant DMS-1266164 and by a Simons Investigator Award. We thank anonymous referees for useful suggestions, and likewise we thank Charles Newman for helpful comments and Alex Dobner for corrections. 

> 5 Note added in proof: the generalized Newman conjecture has now been established, with a significantly simpler proof than the one given here: see [12]. 

The De Bruijn-Newman constant is non-negative 

7 

1.2. Notation. Throughout the rest of the paper, we will assume for sake of contradiction that Newman’s conjecture fails: 

**==> picture [29 x 8] intentionally omitted <==**

In particular this implies the Riemann hypothesis (which, as mentioned previously, is equivalent to the assertion Λ ≤ 0). 

We will have a number of logarithmic factors appearing in our upper bounds. To avoid the minor issue of the logarithm occasionally being negative, we will use the modified logarithm 

**==> picture [93 x 11] intentionally omitted <==**

for several of these bounds. We also use the standard branch of the complex logarithm, with imaginary part in the interval (−π, π], and the standard branch z[1][/][2] ≔ exp( 2[1][log][ z][) of the square root,][defined using the standard branch of the] complex logarithm. 

Let Λ < t ≤ 0, then the zeroes of Ht are all real, and symmetric around the origin. It is a result of Csordas, Smith, and Varga [11, Corollary 1] that the zeroes are also distinct and avoid the origin. Thus we can express the zeroes of Ht as (x j(t)) j∈Z∗, where Z[∗] ≔ Z\{0} are the non-zero integers, 

**==> picture [98 x 10] intentionally omitted <==**

and x− j(t) = −x j(t) for all j ≥ 1. 

For any real numbers j− ≤ j+, we use [ j−, j+]Z∗ to denote the discrete interval 

**==> picture [148 x 11] intentionally omitted <==**

We use the usual asymptotic notation X ≪ Y, Y ≫ X, or X = O(Y) to denote a bound of the form |X| ≤ CY for some absolute constant C, and write X ≍ Y for X ≪ Y ≪ X. Note that as Λ is also an absolute constant, C can certainly depend on Λ; thus for instance |Λ| ≍ 1. If we need the implied constant C to depend on other parameters, we will indicate this by subscripts, thus for instance X = Oκ(Y) denotes the estimate |X| ≤ CκY for some C depending on κ. If the quantities X, Y depend on an asymptotic parameter such as T , we write X = oT →∞(Y) to denote a bound of the form |X| ≤ c(T )Y, where c(T ) is a quantity that goes to zero as T →∞. 

For X and Y depending on an asymptotic parameter T , we will also use the notation X ⪅ Y or X = O[˜] (Y) for X ≪ Y log[O][(1)] T in the last two sections of this paper. 

Furthermore, in sums that will appear which depend on a parameter T , we say that indices j, k are nearby, and write j ∼T k, if one has 0 < | j − k| < (T[2] + | j| + |k|)[0][.][1] . 

Brad Rodgers and Terence Tao 

8 

We will use a marked sum to indicate principle value summation: 

**==> picture [93 x 31] intentionally omitted <==**

In cases where there is any chance of confusion for the range of summation we record the index being summed and use a colon to indicate its range; e.g. we write[�] j: j�k[to][indicate][that][the][summation][is][over][j][,][and][j][is][to][not][equal][k] (where k is fixed outside the sum). Semicolons are used to separate additional conditions. 

We use the phrase for almost every t throughout this paper to denote that a relation holds for all t except a set of null Lebesgue measure. 

## 2. Asymptotics of Ht 

In this section we establish some upper and lower bounds on Ht(z) and its t logarithmic derivative[H] Ht[′][(][z][).][We will be able to obtain reasonable upper bounds] in the regime where z = x − iy with y = O(log+ x), and obtain more precise asymptotics when y ≍ log+ x (as long as the ratio y/ log+ x is large enough); this will be the key input for the Riemann-von Mangoldt type asymptotics in the next section. More precisely, we show 

Lemma 4. Let z = x − iκ log+ x for some x ≥ 0 and 0 ≤ κ ≤ C, and let Λ < t ≤ 0. Then one has[6] 

**==> picture [240 x 21] intentionally omitted <==**

Furthermore, there is an absolute constant C[′] > 0 (not depending on C) such that if κ ≥ C[′] , then one has the refinement 

**==> picture [238 x 21] intentionally omitted <==**

as well as the additional estimate 

**==> picture [242 x 26] intentionally omitted <==**

using the standard branch of the complex logarithm. 

> 6 The reader is advised not to take the numerous factors of π, √2, etc. appearing in this section too seriously, as the exact numerical values of these constants are not of major significance in the rest of the arguments. 

The De Bruijn-Newman constant is non-negative 

9 

Remark 5. With a little more effort one could replace the hypothesis Λ < t here by −C < t; in particular (in contrast to the remaining arguments in this paper) these results are non-vacuous when Λ ≥ 0. However, we will need to assume Λ < t in the application of these estimates in the next section, particularly with regards to the proof of (49). Our proof methods also allow for a more precise version of the asymptotic (8) (as one might expect given the level of precision in (9)), but such improvements do not seem to be helpful for the rest of the arguments in this paper. In the t = 0 case, one can essentially obtain Dirichlet series expansions for H01(z)[or] HH00[′][(][z][)][ which allow one to also obtain bounds such] as (8) or (9) when the imaginary part of z is much smaller than log+ x. However, in the t < 0 case there does not appear to be any usable series expansions for 1 t[H][′][Instead, we will prove these] Ht[(][z][)][ or] Ht[(][z][)][ that could be used to prove][ (8)][ or][ (9)][.] estimates by computing Ht(z) to a high degree of accuracy, which we can only do when y is greater than or equal to a large multiple of log+ x in order to ensure that the series expansions we have for Ht(z) converge rapidly. 

We begin by treating the easy case t = 0, in which we can exploit the identity (1). We have the very crude bound 

**==> picture [219 x 12] intentionally omitted <==**

whenever σ ≥ 1/2 and τ ∈ R (this follows for instance from [30, Theorem 4.11]). In the region σ ≥ 1/4, we also have the Stirling approximation (see e.g. [1, 6.1.41]) 

**==> picture [336 x 36] intentionally omitted <==**

where we use the standard branch of the logarithm; in particular 

**==> picture [287 x 26] intentionally omitted <==**

As arctan[τ][π] σ σ[=] 2[sgn(][τ][)][ +][ O][(] σ+|τ|[), we have in particular that] 

**==> picture [200 x 21] intentionally omitted <==**

Inserting these bounds into (1), (2), we obtain the crude upper bound 

**==> picture [275 x 26] intentionally omitted <==**

for x ∈ R and y ≥ 0. This gives the s = 0 case of (7). As is well known, when σ ≥ 2 (say) we can improve (10) to 

**==> picture [61 x 10] intentionally omitted <==**

Brad Rodgers and Terence Tao 

10 

and so we obtain the improvement 

**==> picture [212 x 26] intentionally omitted <==**

when y ≥ C[′] log+ x (in fact in this case it would suffice to have y ≥ 4, say). This gives the s = 0 case of (8). Finally, from taking logarithmic derivatives of (1), (2) one has 

**==> picture [219 x 26] intentionally omitted <==**

where s ≔[1][iz][From taking log-derivatives of (11) using the Cauchy integral] 2[+] 2[.] formula, one has the well known asymptotic 

**==> picture [103 x 26] intentionally omitted <==**

for the digamma function[Γ] Γ[′][,][and][from][the][Dirichlet][series][expansion][ζ] ζ[′][(][s][)][=] −[�][∞] n=1 Λn([s] n)[≪][�][∞] n=2 logn[Re] n[ s][one can easily establish the bound] 

**==> picture [47 x 24] intentionally omitted <==**

in the regime C[′] log+ x ≤ y ≤ C log x. Putting all this together, one obtains (9) in this case. 

Henceforth we address the t < 0 case. We begin with the proof of the upper bound (7). Here it will be convenient to exploit the fundamental solution for the (backwards) heat equation to relate Ht with H0. Indeed, for any t < 0, we have the classical heat equation (or Gaussian) identity 

**==> picture [277 x 26] intentionally omitted <==**

for any complex numbers z, u; replacing z, r by −z, −r and averaging we conclude that 

**==> picture [212 x 26] intentionally omitted <==**

Multiplying by Φ(u), integrating u from 0 to infinity, and using Fubini’s theorem, we conclude that 

**==> picture [251 x 26] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

11 

Applying (13), the triangle inequality, and the hypothesis Λ < t ≤ 0, we conclude that 

**==> picture [316 x 56] intentionally omitted <==**

Using (1 + |r|) log+ r ≤ εr[2] + Oε(1) and y log+ r ≪ εr[2] + Oε(y[2] ) for any absolute constant ε > 0, we have 

**==> picture [265 x 24] intentionally omitted <==**

thus arriving at the bound 

**==> picture [240 x 27] intentionally omitted <==**

Since y = OC(log+ x), this gives (7). 

To prove the remaining two bounds (8), (9), it is convenient to cancel off the t = 0 case that has already been established, and reduce to showing that 

**==> picture [223 x 23] intentionally omitted <==**

and 

**==> picture [224 x 25] intentionally omitted <==**

when κ ≥ C[′] . To prove these estimates, the heat equation approach is less effective due to the significant oscillation present in H0. Instead we will use the method of steepest descent (also known as the saddle point method) to shift contours to where the phase is stationary rather than oscillating. We allow all implied constants to depend on C. We may assume that x is larger than any specified constant C[′′] (depending on C), as the case x = OC(1) follows trivially from compactness, since the zeroes of Ht for t ≥ Λ are all real, so that Ht(z) is bounded away from zero in this region of interest. 

Now suppose that z = x − iy where y = κ log+ x for some C[′] ≤ κ ≤ C; in particular C is large since C[′] is. As Φ is even, we may write (4) as 

**==> picture [122 x 24] intentionally omitted <==**

From (3) and Fubini’s theorem (which can be justified when t < 0) we conclude that 

**==> picture [299 x 29] intentionally omitted <==**

Brad Rodgers and Terence Tao 

12 

where It(b, ζ) denotes the oscillatory integral 

**==> picture [250 x 25] intentionally omitted <==**

which is an absolutely convergent integral for t < 0 whenever Re b > 0. 

We therefore need to obtain good asymptotics on It(b, ζ) for b ≥ 1 and ζ in the region 

**==> picture [272 x 12] intentionally omitted <==**

Observe that the phase tw[2] − be[4][w] + ζw has a stationary point at the origin when 4b = ζ. In general, 4b will not equal ζ; however, for any complex number w0 in the strip 

**==> picture [230 x 22] intentionally omitted <==**

we see from shifting the contour in (19) to the horizontal line {w + w0 : w ∈ R} that we have the identity 

**==> picture [258 x 13] intentionally omitted <==**

whenever b > 0 (so that be[4][w][0] has positive real part). We will thus be able to reduce to the stationary phase case 4b = ζ if we can solve the equation 

**==> picture [207 x 12] intentionally omitted <==**

in the strip (21). This we do in the following lemma[7] : 

Lemma 6. If b ≥ 1 and ζ ∈ Ω, then there exists a unique w0 = w0(b, ζ) in the strip (21) such that (23) holds. Furthermore we have the following estimates: 

- (i) Re (4be[4][w][0] ) ≥ 1. 

- (ii) (Precise asymptotic for small and medium b) If ζ = y + ix and b ≤ x exp(100[x] |[1] t[/] |[2][)][, then] 

**==> picture [266 x 28] intentionally omitted <==**

where the superscript in the O() notation indicates that these quantities are real-valued. 

> 7 One could also write w0 explicitly in terms of the Lambert W-function as w0 = − 2[ζ] t[+] 1 4[W][(][−][8] t[b][exp(][−][2] t[ζ][)), but we will not use this expression in this paper, and in fact will not explicitly] invoke any properties of the W-function in our arguments. 

The De Bruijn-Newman constant is non-negative 

13 

(iii) (Crude bound for huge b) If ζ = y + ix and b > x exp([x] |[1] t[/] |[2][)][, then][ Re][ w][0][is] negative; in fact we have 

**==> picture [82 x 22] intentionally omitted <==**

Proof. The function w0 �→ 4be[4][w][0] −2tw0 traverses the graph {a+i([π] 4[|][t][|][+][4][be][2][a][/][|][t][|][) :] a ∈ R} on the upper edge { 2[a] |t|[+][ i][ π] 8[:][a][∈][R][}][of][the][strip][(21),][while][the][lower] edge of the strip is of course mapped to the real axis. Since |t| ≤ Λ and C, C[′] are large, the region Ω lies between these two curves, and so from the argument principle (and observing that the map w0 �→ 4be[4][w][0] −2tw0 sends the line segments {−R + iβ : 0 < β < π/8} and {R + iβ : 0 < β < π/8} well to the left and right of ζ respectively for R large enough), for every ζ ∈ Ω there exists exactly one w0 in the strip (21) such that 4be[4][w][0] − 2tw0 = ζ, which is of course equivalent to (23). The uniqueness implies that the holomorphic function w0 �→ 4be[4][w][0] − 2tw0 has non-zero derivative at this value of w0. 

Now write ζ = y + ix as per (20), and write w0 = α + iβ for some α ∈ R and 0 < β < π/8. Taking real and imaginary parts in (23) we have the system of equations 

**==> picture [216 x 13] intentionally omitted <==**

and 

**==> picture [216 x 12] intentionally omitted <==**

To prove (i), suppose for contradiction that Re (4be[4][w][0] ) < 1, thus 

**==> picture [205 x 13] intentionally omitted <==**

Since t, β = O(1), we see from (25) that 4be[4][α] sin 4β ≪ x, and hence from sin[2] 4β + cos[2] 4β = 1 we have 

**==> picture [45 x 10] intentionally omitted <==**

and hence (since b ≥ 1) α ≤ 4[1][log][+][x][+][O][(1). In particular][ −][2][t][α][ ≤][|] 2[t][|][log][+][x][+][O][(1).] Inserting this into (24) and using (26) one then has 

**==> picture [89 x 23] intentionally omitted <==**

which contradicts (20) since |t| ≤ Λ and C[′] is large. 

Now we show (ii). From (25) and sin 4β ≤ 1, t, β = O(1) one has 

**==> picture [74 x 13] intentionally omitted <==**

and hence on taking logarithms (and using the fact that b ≥ 1 and x is large) 

**==> picture [217 x 26] intentionally omitted <==**

Brad Rodgers and Terence Tao 

14 

On the other hand, from squaring (24), (25) and summing we have 

**==> picture [241 x 12] intentionally omitted <==**

Crudely bounding x + 2tβ = O(x), y = O(x), b ≥ 1, and t = O(1) we conclude that 

**==> picture [61 x 10] intentionally omitted <==**

which implies that α ≤ O(log+ x). From the hypothesis b ≤ x exp(100[x] |[1] t[/] |[2][) and] (27) we also have α ≥−O(x[1][/][2] /t), thus tα ≪ x[1][/][2] . Returning to (28) and using 2tβ = O(1) and y ≪ x[1][/][2] we conclude that 

**==> picture [89 x 12] intentionally omitted <==**

so on taking square roots 

**==> picture [205 x 12] intentionally omitted <==**

and hence on taking logarithms we have the matching upper bound 

**==> picture [93 x 26] intentionally omitted <==**

to (27). In particular, 

**==> picture [138 x 74] intentionally omitted <==**

Inserting this and (29) into (24), we have 

and hence (by Taylor expansion of the arc cosine function) 

**==> picture [160 x 27] intentionally omitted <==**

## giving (ii). 

Finally, we prove (iii). From the identity (28) and crudely bounding y, tβ = O(x) we have 

**==> picture [93 x 13] intentionally omitted <==**

and hence either 

or 

**==> picture [57 x 56] intentionally omitted <==**

Under the hypothesis b > x exp([x] |[1] t[/] |[2][),][so][that][1][/][|][t][|][and][x][are][O][(][b][1][/][10][)][(say),][so] both options force −α ≥[1] 8[log][ b][ as claimed.] 

15 

The De Bruijn-Newman constant is non-negative 

We combine the above lemma with the following asymptotic. 

Lemma 7. Let b be a complex number with Re b ≥ 1. Then 

**==> picture [258 x 28] intentionally omitted <==**

using the standard branch of the square root. 

Proof. One could establish this from Laplace’s method, but we will instead use the Stirling approximation[8] (11). Writing 

**==> picture [88 x 25] intentionally omitted <==**

where µ is the Gaussian probability measure 

**==> picture [91 x 26] intentionally omitted <==**

of mean zero and variance |t|/8, and applying Fubini’s theorem, we obtain 

**==> picture [230 x 26] intentionally omitted <==**

Making the change of variables r = be[4][w] (and contour shifting or analytic ∞ continuation) and the definition Γ(s) = �0[e][−][r][r][s][−][1][dr][of the][Γ][ function,][we see] that 

**==> picture [273 x 24] intentionally omitted <==**

and hence 

**==> picture [218 x 24] intentionally omitted <==**

We divide integral into regions |ξ| ≤ 10|t|[1][/][2] |b|[1][/][2] and |ξ| > 10|t|[1][/][2] |b|[1][/][2] . By applying Stirling’s approximation, the integral over the first region becomes 

**==> picture [341 x 30] intentionally omitted <==**

> 8 We thank Alex Dobner for pointing out some issues in the original proof of this lemma, and suggesting a repaired proof which is reproduced here. 

16 

Brad Rodgers and Terence Tao 

Note we may assume |b| is sufficiently large so that |ξ| < |b|/2 in this region (the small |b| case of the lemma follows trivially from compactness), and so we have √b1+iξ[=] �1 + O � ||bξ|| �� √1b[and (][b][ +][i][ξ][) log(1][ +][i] b[ξ][)][ =][ i][ξ][ +][O] � ||ξb|[2] | �. Substituting these expressions into the integrand we get 

**==> picture [219 x 28] intentionally omitted <==**

and now the integral evaluates to 1 + O( |[1] b|[).][Thus it will su][ffi][ce to establish the] tail bound 

**==> picture [297 x 26] intentionally omitted <==**

By applying the triangle inequality and bounding the integrand with 

**==> picture [238 x 20] intentionally omitted <==**

and 

**==> picture [216 x 11] intentionally omitted <==**

we get the following upper bound: 

**==> picture [234 x 27] intentionally omitted <==**

Now again we assume |b| is large enough so that we have[π] 2[|][ξ][| −][4] |[ξ] t|[2][≤−][ξ] |t[2] |[for all] ξ in the given region, and hence the integral is bounded above by 

**==> picture [306 x 28] intentionally omitted <==**

(say), and the claim follows. 

From the above two lemmas and (22), we have the asymptotic 

**==> picture [312 x 27] intentionally omitted <==**

for any b ≥ 1 and ζ ∈ Ω, where w0 = w0(b, ζ) is the quantity in Lemma 6. 

Now we can control the sum (18). As before we assume that z = x − iy where y = κ log+ x for some C[′] ≤ κ ≤ C. From (18) one has 

**==> picture [216 x 29] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

17 

where Qt,n is the quantity 

**==> picture [236 x 13] intentionally omitted <==**

We first consider the estimation of Qn in the main case when n is not too huge, in the sense that 

**==> picture [213 x 27] intentionally omitted <==**

In this case, if we apply Lemma 6(ii) with ζ = 9 + y + ix and b = πn[2] we have that the quantity w0 = w0,t,n arising in that lemma obeys the asymptotics 

**==> picture [326 x 27] intentionally omitted <==**

which when combined with (23), gives 

**==> picture [99 x 12] intentionally omitted <==**

**==> picture [298 x 49] intentionally omitted <==**

and thus by (31) 

**==> picture [307 x 27] intentionally omitted <==**

where we have again used (23). From (34) (and using t = O(1) and y = OC(log+ x) to bound some small error terms), we can calculate the quantity Re tw[2] to be � 0[−] 4[ζ][−][tw] 2[0][+][ ζ][w][0] � 

**==> picture [377 x 25] intentionally omitted <==**

and thus on cancelling and gathering terms we obtain 

**==> picture [226 x 25] intentionally omitted <==**

where Jt = Jt(x) and Kt,n = Kt,n(x) are the positive quantities 

and 

**==> picture [258 x 63] intentionally omitted <==**

Brad Rodgers and Terence Tao 

18 

A similar computation gives 

**==> picture [226 x 26] intentionally omitted <==**

In particular we have the upper bound 

**==> picture [109 x 25] intentionally omitted <==**

for 1 ≤ n ≤ x exp(100[x] |[1] t[/] |[2][), and for][ n][ =][ 1 we have the refinement] 

**==> picture [253 x 70] intentionally omitted <==**

Using the crude bound 

we conclude that 

**==> picture [101 x 15] intentionally omitted <==**

Since y ≥ C[′] log+ x, the 2 ≤ n ≤ x exp(100[x] |[1] t[/] |[2][) terms sum to][ O][(][|][Q][t][,][1][|][/][x][), thus] 

**==> picture [156 x 35] intentionally omitted <==**

Also, from (35) we have 

**==> picture [193 x 26] intentionally omitted <==**

Thus, to finish the proof of (8) (or (16)), one just needs to show that the tail �n>x exp(100[x][1] |t[/] |[2][)][ Q][t][,][n][is negligible compared with the main term][ Q][t][,][1][=][ exp(][−][π] 8[x][+] OC(log[2] +[x][)).][Suppose][now][that][n][>][x][ exp(100][ x] |[1] t[/] |[2][).][If][we][now][apply][Lemma] 6(iii) with ζ = 9 + y + ix and b = πn[2] , and write w0 = α + iβ with 0 < β < π/8, we have that α is negative with 

**==> picture [59 x 22] intentionally omitted <==**

while from (31) and (23) (and Lemma 6(i)) we have 

**==> picture [230 x 47] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

19 

Similarly for It(πn[2] , 5 + y + ix). Since log n ≥ 100[x] |[1] t[/] |[2][, we have][ |][α][|][≥][10][ x] |[1] t[/] |[2][and] thus 

**==> picture [87 x 13] intentionally omitted <==**

In particular, n[4] exp(−|t||α|[2] ) ≪ exp(−9x[1][/][2] log n) and thus 

Qt,n ≪ exp(−8x[1][/][2] log n + OC(log[2] +[x][))] 

(say). Summing, we conclude that 

**==> picture [148 x 30] intentionally omitted <==**

(say), which is certainly O(|Q1|/x). Inserting these bounds into (18), we conclude that 

**==> picture [152 x 27] intentionally omitted <==**

which already gives (7). Sending t to 0, taking absolute values, and then dividing using (36) and (35), we obtain after cancelling all the t-independent terms that 

**==> picture [245 x 28] intentionally omitted <==**

Since the ratio[H][t][holomorphic][in][the][region][of][interest,][we][can][thus][find][a] H0[is] holomorphic branch of log H[H] 0[t][for which] 

**==> picture [214 x 27] intentionally omitted <==**

for all z = x − iy in this region. Varying x, y by O(log+ x) (adjusting the constants C, C[′] , C[′′] slightly as necessary) and using the Borel-Carath´eodory theorem and the Cauchy integral formula, we conclude that 

**==> picture [191 x 26] intentionally omitted <==**

which gives (17) after a brief calculation. 

## 3. Riemann-von Mangoldt type formulae 

For any Λ < t ≤ 0, the zeroes of Ht are all real and simple [11, Corollary 1]. For any interval I ⊂ R, let Nt(I) denote the number of zeroes of Ht in I. The classical Riemann-von Mangoldt formula (see e.g. [30, Theorem 9.4]), combined with (1), gives the asymptotic 

**==> picture [233 x 11] intentionally omitted <==**

Brad Rodgers and Terence Tao 

20 

for all T ≥ 0, where we use Ψ : R[+] → R to denote[9] the function 

**==> picture [222 x 22] intentionally omitted <==**

For future reference, we record the derivative of Ψ as 

**==> picture [210 x 22] intentionally omitted <==**

in particular Ψ is increasing for T > 4π. Applying (37) with T replaced by T + α and subtracting, we conclude from the mean value theorem that 

**==> picture [250 x 23] intentionally omitted <==**

for all T ≥ 0 and 0 ≤ α ≤ C for any fixed C, where the implied constants in the asymptotic notation are allowed to depend on C. Because we are assuming the Riemann hypothesis (and hence the Lindel¨of hypothesis), one can improve this latter bound[10] to 

**==> picture [260 x 22] intentionally omitted <==**

a result of Littlewood (see [30, Theorem 13.6]). A key input in these bounds is a lower bound on |ζ(s)| when Re(s) is somewhat large, e.g. between 2 and 3; this is easily obtained through the Dirichlet series identity ζ(1s)[=][�][∞] n=1 µn(n[s] )[that is valid] in this region. 

Define the classical location ξ j of the j[th] zero for j ≥ 1 to be the unique quantity in (1, +∞) solving[11] the equation 

**==> picture [190 x 11] intentionally omitted <==**

and extend this to negative j by setting ξ− j ≔ −ξ j. Clearly the ξ j are increasing in j. For future reference we record the following bounds on the ξ j: 

Lemma 8 (Spacing of the classical locations). 

> 9 It is traditional to also insert the lower order term − 78[here, but this term will not be of use in our] analysis and will therefore be discarded. The factors of 4π are not of particular significance and may be ignored by the reader on a first reading. 

> 10Indeed, on the Riemann hypothesis one can improve the error term to O � loglog+ log+ T+ T �; see [30, Theorem 14.13]. However, we will not need this further refinement in this paper. 

> 11 As with the quantity w0 introduced in Lemma 6, one could express ξ j explicitly in terms of the Lambert W function if desired as ξ j = 4πe exp(W( j/e)), but we will not use this relation in this paper. 

The De Bruijn-Newman constant is non-negative 

21 

(i) For any j ≥ 1, one has 

**==> picture [211 x 25] intentionally omitted <==**

j In particular, ξ j ≍ log+ j[and][ log][+][ξ][j][≍][log][+][j.] 

(ii) For any j, k ∈ Z[∗] , one has 

**==> picture [212 x 26] intentionally omitted <==**

(iii) If 1 ≤ j ≍ k, then one has the more precise approximation 

**==> picture [232 x 29] intentionally omitted <==**

Of course, the implied constant in the error term in (45) can depend on the implied constants in the hypothesis j ≍ k. 

Proof. If j ≥ 1, then from (38) one has 

**==> picture [231 x 12] intentionally omitted <==**

which implies that j[1][/][2] ≪ ξ j ≪ j (say), which implies that log+ ξ j ≍ log+ j; substituting this back into (46) yields 

**==> picture [51 x 25] intentionally omitted <==**

This in turn implies that log+ ξ j = (1 + o j→∞(1)) log+ j, and using (46) one last time gives (42). 

Now we obtain (ii). If j, k have opposing sign, then (44) follows from (43), so by symmetry we may assume that j, k are both positive. If j is much larger than k or vice versa, then the bound (44) follows from (43) and the triangle inequality, so we may now restrict attention to the case 1 ≤ j ≍ k. The estimates (44) and (45) are trivial for j = O(1), so we may assume j to be large. 

From (42) we have 

**==> picture [91 x 11] intentionally omitted <==**

and hence by the mean value theorem and (39) we have 

**==> picture [111 x 22] intentionally omitted <==**

Brad Rodgers and Terence Tao 

22 

for some T between ξk and ξ j. From (43) we see that T ≍ ξ j, and so (44) follows. Furthermore, we can conclude that 

**==> picture [163 x 27] intentionally omitted <==**

and hence 

and 

**==> picture [215 x 71] intentionally omitted <==**

giving (45). 

Applying (37) to T = x j(0) for some j ≥ 1, we conclude in particular that 

**==> picture [142 x 11] intentionally omitted <==**

From (39) and the mean value theorem[12] we conclude that 

**==> picture [205 x 11] intentionally omitted <==**

for all j ≥ 1, and hence for all j ∈ Z[∗] by symmetry. In particular, from (43) and the fact that x1(0) > 0 we conclude that 

**==> picture [103 x 25] intentionally omitted <==**

for all j ≥ 1. 

In a similar vein, if 1 ≤ j < k ≤ j + log+ j, then from applying (41) with T = x j(0) and α equal to (or slightly less than) xk(0) − x j(0), we have 

**==> picture [189 x 23] intentionally omitted <==**

and hence 

**==> picture [156 x 26] intentionally omitted <==**

Informally, this asserts that the zeroes x j(0) behave like an arithmetic progression of spacing log4+π ξ j[at spatial scales between][ o][(1) and 1.][(In fact,][when combined] 

> 12 One may wish to treat the bounded case j = O(1) separately, to avoid the minor issue that Ψ(T ) becomes decreasing for T < 1. 

The De Bruijn-Newman constant is non-negative 

23 

with (47) and (45), we see that this behavior persists for all scales between o(1) and o(ξ j).) 

In this section we use the asymptotics on Ht obtained in the previous section to establish analogous, but weaker, bounds for the zeroes x j(t) of the functions Ht, in which we lose an additional logarithm factor in the error estimates. 

Theorem 9 (Riemann-von Mangoldt type formulae). Let Λ < t ≤ 0, T > 0, and let 0 ≤ α ≤ C for some C > 0. Then one has 

**==> picture [232 x 13] intentionally omitted <==**

and 

**==> picture [274 x 25] intentionally omitted <==**

The decay rate in the oT →∞() error term is permitted to depend on C but is otherwise uniform in α. 

Repeating the previous analysis, we conclude 

Corollary 10 (Macroscopic structure of zeroes). Let Λ < t ≤ 0. Then one has 

**==> picture [215 x 11] intentionally omitted <==**

for all j ∈ Z[∗] ; in particular 

**==> picture [219 x 25] intentionally omitted <==**

for all j ≥ 1. We also have 

**==> picture [254 x 25] intentionally omitted <==**

whenever 1 ≤ j < k ≤ j + log[2] +[ξ][j][.] 

Informally, this corollary asserts that the zeroes x j(t) behave like an arithmetic progression of spacing log4+π ξ j[at spatial scales between][ o][(log][+][ξ][j][) and][ o][(][ξ][j][).] This level of spatial resolution is worse by a factor of log+ ξ j than what one can achieve for x j(0), but will still (barely) be enough for our applications. We remark that a significantly sharper estimate (with an error term of just O(1) in the analog of (48)) is available for any fixed t > 0; see[13] [14, Theorem 1.4]. 

We now turn to the proof of the two bounds in Theorem 9. 

13Added in press: even sharper estimates have recently been obtained in [21, Theorem 1.5]. 

Brad Rodgers and Terence Tao 

24 

Proof (Proof of (48)). We make use of the argument principle in exactly the same manner as in the classical proof of the Riemann-von Mangoldt formula. By perturbing T slightly if necessary, we may assume that T is not a zero of Ht. Let κ > 0 be a sufficiently large absolute constant. Then the argument principle yields 

**==> picture [124 x 25] intentionally omitted <==**

where Γ is the counterclockwise contour carved out by a straight line from iκ log+ 0 = iκ log 2 to −iκ log+ 0 = −iκ log 2, then along the curve ΓI parameterized by x − iκ log+ x for x ∈ [0, T ], then along the line ΓII from T − iκ log+ T to T , then along the vertical line conjugate to ΓII and the curve conjugate to ΓI, leading back to i log 2. As the integrand is odd, the, the integral along the line from iκ log+ 0 to −iκ log+ 0 vanishes. Using the symmetry Ht(z) = Ht(z), we thus have 

**==> picture [166 x 27] intentionally omitted <==**

From (9), (39) one sees that 

**==> picture [142 x 27] intentionally omitted <==**

for z = x − iκ log+ x on ΓI (extending Ψ to the right half-plane using the standard branch of the logarithm), and hence by the fundamental theorem of calculus 

**==> picture [275 x 42] intentionally omitted <==**

On the other hand, if we let θ be a phase so that e[i][θ] Ht(T − iκ log+ T ) is real and positive, then 

**==> picture [126 x 28] intentionally omitted <==**

where m is the number of zeroes of Re e[i][θ] Ht(z) along the contour ΓII, since the left hand side is the change in arg e[i][θ] Ht(z) as z varies over this contour, and for each increment of π in the value of arg e[i][θ] Ht(z), we must have that Re e[i][θ] Ht(z) is zero for some z. Note that the number of zeroes of Re Ht(z) along this contour is the same as the number of zeroes of 

**==> picture [176 x 14] intentionally omitted <==**

as s ranges along the line from 0 to κ log+ T . Hence m is no more than the number of zeroes m[′] of g(s) in the disc of radius κ log+ T centered at κ log+ T . 

25 

The De Bruijn-Newman constant is non-negative 

The count m[′] we can estimate with Jensen’s formula as follows. Let M be the maximum of g(s) in a disc centered at κ log+ T of radius 2κ log+ T . Using (7) and the conjugate symmetry of Ht(z), we have 

**==> picture [85 x 14] intentionally omitted <==**

Since from (8) we have g(κ log+ T ) = e[i][θ] Ht(T − iκ log+ T ) = e[−][π] 8[T][+][O][(log] +[2][T][)] , it therefore follows from Jensen’s formula (see e.g. [17, Lemma 6.1]) that 

**==> picture [56 x 13] intentionally omitted <==**

t This induces a corresponding bound on the integral of[H] Ht[′][over][ Γ][II][and therefore] establishes the claimed estimate for Nt([0, T ]). 

Proof (Proof of (49)). We will use a “limiting profile argument” (also known as a “compactness argument” or “normal families argument”), in which one extracts and then studies a limit of suitably rescaled versions of a family of analytic functions to conclude asymptotic information about these functions. We remark that this sort of argument can also be used in a similar fashion to deduce the Lindel¨of hypothesis from the Riemann hypothesis: see Theorem 1 of terrytao.wordpress.com/2015/03/01. 

Suppose for contradiction that this claim failed, then there exists a sequence Tn →∞, and bounded sequences Λ < tn ≤ 0 and 0 ≤ αn ≤ C, as well as an ε > 0, such that 

**==> picture [277 x 28] intentionally omitted <==**

for all n. By perturbing Tn slightly we may assume that Htn does not vanish at Tn or Tn + αn. 

Let κ > 0 be a sufficiently large absolute constant. By the hypothesis Λ < tn, the function Htn has no zeroes in the lower half-plane. Thus we can define holomorphic functions Fn on the lower half-plane by the formula 

**==> picture [171 x 27] intentionally omitted <==**

with the branch of the logarithm chosen so that Fn(−iκ) = 0. From (7) we see that the Fn are uniformly bounded on any compact subset of the lower half-plane. Thus, by Montel’s theorem (see [24, Sec 3.2]), we may pass to a subsequence and assume that the Fn converge locally uniformly to a holomorphic function F on the lower half-plane; since the Fn all vanish on −iκ, F does also. Then by the Cauchy integral formula, the derivatives 

**==> picture [150 x 27] intentionally omitted <==**

26 

Brad Rodgers and Terence Tao 

converge locally uniformly to F[′] . Comparing this with (9), we conclude that 

**==> picture [41 x 22] intentionally omitted <==**

whenever the imaginary part of z is sufficiently large and negative. By unique continuation, we thus have F[′] (z) = 14[for][all][z][in][the][lower][half-plane;][as][F] vanishes on −iκ, we thus have 

**==> picture [56 x 22] intentionally omitted <==**

on the lower half-plane. Since Fn converges locally uniformly to F, we conclude that 

**==> picture [329 x 26] intentionally omitted <==**

uniformly for z in a compact subset of the lower half-plane. Similarly, since Fn[′] converges locally to F, we have 

**==> picture [257 x 27] intentionally omitted <==**

uniformly for z in a compact subset of the lower half-plane. 

Let δ > 0 be a small constant. As in the proof of (48), we can use the argument principle (and a rescaling) to write 

**==> picture [343 x 28] intentionally omitted <==**

where ΓI,n, ΓII,n, ΓIII,n trace the line segments from 0 to −iδ, from −iδ to αn − iδ, and from αn − iδ to αn respectively. By (55), the contribution of the ΓII,n integral is[α][+][o][n][→∞] 4[(1)] π[+][O][(][δ][)] log[2] +[T][n][ (we allow the decay rate in the][ o][n][→∞][(1) errors to depend] on δ). Using the Jensen formula argument used to prove (48), we see that the contribution of the ΓI,n integral is bounded in magnitude by 

**==> picture [178 x 26] intentionally omitted <==**

where 

gn(s) ≔ 2[1] �e[−][i][θ][n] Htn (Tn + is log+ Tn) + e[i][θ][n] Htn(Tn − is log+ Tn)� and the phase θn is chosen so that e[i][θ][n] Htn(Tn − iδ log+ Tn) is real and positive. Applying (54) (and the functional equation Htn(z) = Htn(z)) when |Im(z)| ≥ √δ (say), and (7) (and the functional equation) otherwise, we conclude that the ΓI,n integral is equal to �on→∞(1) + O( √δ)� log[2] +[T][n][.][Similarly for the][ Γ][III][,][n][integral.] Taking δ to be sufficiently small and n sufficiently large, we contradict (53). 

The De Bruijn-Newman constant is non-negative 

27 

## 4. Dynamics of zeroes 

As remarked in the introduction, the functions Ht solve a backwards heat equation. As worked out in [11], this induces a corresponding dynamics on the zeroes x j of Ht: 

Theorem 11 (Dynamics of zeroes). For Λ < t ≤ 0, the zeroes x j(t) depend in a continuously differentiable fashion on t for each j, with the equations of motion 

**==> picture [228 x 31] intentionally omitted <==**

for k ∈ Z[∗] and Λ < t ≤ 0, where recall the tick denotes principal value summation over j ∈ Z[∗] (which will converge thanks to (50), (43)). 

Proof. This follows from [11, Lemma 2.4] (the continuity of the derivative following for instance from [11, Lemma 2.1]). 

Informally, the ODE (56) indicates that the zeroes xk(t) will repel each other as one goes forward in time. On the other hand, if the xk(t) are arranged (locally, at least) in an arithmetic progression, then the ODE (56) suggests that the zeroes will be in equilibrium. If the xk are not arranged in an arithmetic progression, and instead have some fluctuation in the spacing between zeroes, then heuristically the ODE (56) suggests that the zeroes would move away from the more densely spaced regions and towards more sparsely spaced regions, thus converging towards the equilibrium of an arithmetic progression. This is the intuition behind the convergence to local equilibrium mentioned in the introduction. 

One can estimate the speed of this local convergence to equilibrium by the following heuristic calculation. Consider the zeroes in a region [T, T + α] of space, where T > 0 is large and α is reasonably small (e.g. α = O(log+ T )). From Theorem 9 (or (50), (43)), we see that we expect about 4απ[log][ T][zeroes] in this interval, with an average spacing of log4+π T[.][Suppose for sake of informal] discussion that there is some moderate fluctuation in this spacing, for instance suppose that the left half of the interval contains about 1.5 8[α] π[log][ T][zeroes and the] right half contains only about 0.5 8[α] π[log][+][T][zeroes.][Then a back of the envelope] calculation suggests that for xk(t) near the middle of this interval, the right-hand side of (56) would be positive and have magnitude ≍[α][ log] α[+][ T] = log+ T . Since the length of the interval is α, one may then predict that the time needed to relax to equilibrium is about α/ log+ T . Since we can flow for time |Λ| ≍ 1, one would expect to attain equilibrium at the final time t = 0 if the initial length scale α of the fluctuation obeys the bound α = oT →∞(log+ T ). Happily, this upper bound is 

Brad Rodgers and Terence Tao 

28 

precisely what the asymptotic (52) gives, so we heuristically expect to (barely) be able to establish local equilibrium at time t = 0. 

Of course, one has to make this intuition more precise. Our strategy for doing so involves exploiting[14] the formal gradient flow structure of the ODE (56). Indeed, one may formally write (56) as the gradient flow 

**==> picture [118 x 11] intentionally omitted <==**

where H is the formal “Hamiltonian” 

**==> picture [147 x 29] intentionally omitted <==**

where we ignore for this non-rigorous discussion the fact that the series defining H is not absolutely convergent. The Hamiltonian is convex, so one expects the quantity 

**==> picture [165 x 26] intentionally omitted <==**

to be decreasing and convex in time, and for the state (x j(t)) j∈Z[∗] to converge to a critical point of the Hamiltonian, where 

**==> picture [224 x 25] intentionally omitted <==**

denotes the Hamiltonian interaction between x j(t) and xk(t). Indeed, a formal calculation using (56) yields the identity 

**==> picture [71 x 11] intentionally omitted <==**

where E is the “energy” 

and 

**==> picture [220 x 68] intentionally omitted <==**

> 14This strategy was loosely inspired by the work of Erd˝os, Schlein, and Yau [13] exploiting the Hamiltonian structure of Dyson Brownian motion to obtain local convergence to equilibrium, since the equations for Dyson Brownian motion resemble that in (56) (but with an additional Brownian motion term). Indeed, Dyson Brownian motion is the diffusion related to the Gibbs measure Z[1][e][−][β][H] for the Hamiltonian studied here. 

The De Bruijn-Newman constant is non-negative 

29 

denotes the “interaction energy” betwen xk(t) and xk[′] (t), and we once again ignore the issue that the series is not absolutely convergent. A further formal calculation using (56) again eventually yields 

**==> picture [353 x 35] intentionally omitted <==**

suggesting that H(t) and E(t) are decreasing and that H(t) is convex, as claimed. 

In order to deal with the divergence of the infinite series appearing above, we will need to truncate the Hamiltonian and energy before differentiating them. The following lemma records some of the identities that arise when doing such truncations: 

Lemma 12 (Identities). For brevity, we suppress explicit dependence on the time parameter t ∈ (Λ, 0]. Let K ⊂ Z[∗] be a finite set of some cardinality |K|. All summation indices such as i, j, k are assumed to lie in Z[∗] . 

(i) (Dynamics of a gap, cf. [11, Lemma 2.4]) If j, k ∈ Z[∗] are distinct, then 

**==> picture [240 x 29] intentionally omitted <==**

(ii) (Cross-energy inequality, cf. [11, Lemma 2.5]) One has 

**==> picture [145 x 28] intentionally omitted <==**

in the weak sense that 

**==> picture [229 x 30] intentionally omitted <==**

whenever Λ < t1 < t2 ≤ 0. 

(iii) (Energy identity) One has 

**==> picture [338 x 74] intentionally omitted <==**

Brad Rodgers and Terence Tao 

30 

(iv) (Virial[15] identity) One has 

**==> picture [326 x 28] intentionally omitted <==**

(v) (Hamiltonian identity) One has 

**==> picture [286 x 36] intentionally omitted <==**

A key point in the identities (iii), (iv), (v) is that if one ignores the “cross terms” involving interactions between indices in K (representing some “local subsystem” of particles) and indices outside of K (representing the “environment” that that subsystem interacts with), the right-hand side has a definite sign (negative in the case of (iii) and (v), and positive in the case of (iv)). This gives a number of useful “monotonicity formulae” as long as cross terms are under control. As discussed above, many of these various monotonicity formulae reflect the formal convexity properties of the Hamiltonian H. With more effort one can obtain a precise formula for the defect in the inequality in (ii); see [11, Lemma 2.5]. 

Proof. From (56) one has 

**==> picture [238 x 29] intentionally omitted <==**

which gives (i). Note that the series is now absolutely convergent thanks to (50), (43). 

Now we prove (ii). By monotone convergence, it suffices to show that 

**==> picture [259 x 36] intentionally omitted <==**

for all Λ < t1 ≤ t2 ≤ 0 and all sufficiently large R. By the fundamental theorem of calculus, it suffices to show that 

**==> picture [180 x 35] intentionally omitted <==**

> 15The terminology here is in analogy with the virial identity in N-body classical gravitational physics; see e.g., [27, Exercise 1.48]. 

The De Bruijn-Newman constant is non-negative 

31 

we can expand the left-hand side as 

**==> picture [105 x 36] intentionally omitted <==**

which by (i) becomes 

**==> picture [271 x 43] intentionally omitted <==**

and so it will suffice to show that 

**==> picture [177 x 43] intentionally omitted <==**

If R is large enough that [−R, R]Z[∗] contains k, we can split this sum into three parts, depneding on whether i ∈ K, i ∈ [−R, R]Z[∗] \K, or i � [−R, R]Z[∗] . The contribution of the case i ∈ K can be rewritten as 

**==> picture [163 x 37] intentionally omitted <==**

which equals 

**==> picture [124 x 36] intentionally omitted <==**

after symmetrising in k and k[′] , which is clearly non-negative. Similarly the contribution of the case i ∈ [−R, R]Z∗\K is 

**==> picture [156 x 35] intentionally omitted <==**

which is also clearly non-negative. Finally, for i � [−R, R]Z[∗] , all summands are already non-negative. This gives (ii). 

For (iii), we can similarly expand the left-hand side as 

**==> picture [102 x 28] intentionally omitted <==**

Brad Rodgers and Terence Tao 

32 

which by (i) becomes 

**==> picture [270 x 36] intentionally omitted <==**

To prove (iii), it thus suffices to establish the identity 

**==> picture [334 x 66] intentionally omitted <==**

The left-hand side expands as 

**==> picture [312 x 92] intentionally omitted <==**

**==> picture [363 x 28] intentionally omitted <==**

The denominator is a Vandermonde determinant and is totally antisymmetric in k, k[′] , k[′′] , k[′′′] . All the monomials appearing in the numerator disappear upon antisymmetrization, so the final sum vanishes. To conclude the proof of (iii), it suffices to show that 

**==> picture [314 x 61] intentionally omitted <==**

The difference between the LHS and RHS can be written as 

**==> picture [225 x 30] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

33 

The denominator is totally symmetric in k, k[′] , k[′′] , while the numerator symmetrizes to zero, giving the claim. 

Now we prove (iv). The left-hand side expands as 

**==> picture [131 x 25] intentionally omitted <==**

which by (i) becomes 

**==> picture [251 x 29] intentionally omitted <==**

It will thus suffice to show that 

**==> picture [239 x 26] intentionally omitted <==**

**==> picture [79 x 7] intentionally omitted <==**

But the left-hand side can be written as 

**==> picture [309 x 30] intentionally omitted <==**

The denominator is totally antisymmetric in k, k[′] , k[′′] . The numerator antisymmetrizes to −(xk[′′] − xk)(xk[′′] − xk[′] )(xk − xk[′] ), giving the claim. 

Finally we prove (v). The left-hand side expands as 

**==> picture [96 x 28] intentionally omitted <==**

which by (i) becomes 

**==> picture [253 x 29] intentionally omitted <==**

It thus suffices to show that the expression 

**==> picture [163 x 28] intentionally omitted <==**

vanishes. But the summand antisymmetrizes to zero, giving the claim. 

## 5. A weak bound on gaps 

In order to analyze (truncated versions) of the Hamiltonian H(t) =[�] j�k[H] jk[(][t][),] we will need some upper bounds on the individual terms H jk(t). It was shown in [11, Corollary 1] that these quantities are finite (i.e., the zeroes are simple) when Λ < t ≤ 0. It turns out that by refining the analysis in [11] (and by narrowing the range of times t to the region Λ/2 ≤ t ≤ 0), one can establish a more quantitative lower bound: 

Brad Rodgers and Terence Tao 

34 

Proposition 13 (Lower bound on gaps). For any j ∈ Z[∗] and any Λ/2 ≤ t ≤ 0, one has 

**==> picture [244 x 19] intentionally omitted <==**

The bound in (59) is probably not optimal, but for our application any bound that grows more slowly than (say) | j|[0][.][1] as j →∞ would suffice. 

To prove this proposition, we first need the following variant of a result in [11]: 

Lemma 14. Let K be a finite subset of Z[∗] of cardinality |K| ≥ 2, and let Λ/2 ≤ t ≤ 0. Then 

**==> picture [186 x 33] intentionally omitted <==**

Informally, this lemma asserts that the gaps within K cannot be too small, unless there is also a small gap between an element of K and an element outside of K. The strategy will be to iterate this observation to show that a very small gap will therefore propagate until it contradicts (52). 

Proof. Let A = A(t) and B = B(t) denote the functions 

**==> picture [132 x 60] intentionally omitted <==**

The function A(t) is continuously differentiable. The corresponding claim for B(t) is not obvious; however, the sum defining B(t) is uniformly convergent (thanks to (51)) and hence B(t) is at least continuous. From Lemma 12(ii) we have the lower bound 

**==> picture [79 x 12] intentionally omitted <==**

(cf. [11, Lemma 2.5]) in the weak sense for Λ < t[′] ≤ 0. In particular, if there exists a time Λ < t− < t such that 

**==> picture [113 x 18] intentionally omitted <==**

then we have 

**==> picture [125 x 12] intentionally omitted <==**

which rearranges as 

**==> picture [63 x 24] intentionally omitted <==**

35 

The De Bruijn-Newman constant is non-negative 

By continuity, we conclude that B(t[′] ) cannot attain or exceed the value 2B(t) anywhere in the interval (−Λ, t] ∩ (t − 8B1(t)[,][ t][), that is to say that] 

**==> picture [55 x 11] intentionally omitted <==**

whenever 

**==> picture [88 x 24] intentionally omitted <==**

by hypothesis, this is a range of size at least 

**==> picture [122 x 24] intentionally omitted <==**

On the other hand, for t[′] in the above range, we see from Lemma 12(iv) that 

**==> picture [166 x 29] intentionally omitted <==**

and hence by Gronwall’s inequality one has 

**==> picture [95 x 25] intentionally omitted <==**

giving the claim. 

Now we fix a time Λ/2 ≤ t ≤ 0, and drop the dependence on t. For any finite set K ⊂ Z[∗] with |K| ≥ 2, set δ(K) := maxk,k[′] ∈K |xk − xk[′] | to be the largest gap in K. Then 

**==> picture [133 x 25] intentionally omitted <==**

and so from the above lemma we have 

**==> picture [111 x 31] intentionally omitted <==**

In particular, if δ(K) ≤ c|K|[−][5][/][2] for a sufficiently small absolute constant c > 0, then we have 

**==> picture [95 x 32] intentionally omitted <==**

and hence by the pigeonhole principle there exists k ∈ K such that 

**==> picture [98 x 25] intentionally omitted <==**

36 

Brad Rodgers and Terence Tao 

From (52), (58) we have 

**==> picture [163 x 25] intentionally omitted <==**

We conclude that if δ(K) ≤ c|K|[−][3] for a sufficiently small c > 0, then there exists k ∈ K such that 

**==> picture [163 x 18] intentionally omitted <==**

or equivalently 

**==> picture [137 x 18] intentionally omitted <==**

Now suppose that K is a discrete interval [k−, k+]Z[∗] for some 1 < k− < k+. Then 

**==> picture [191 x 16] intentionally omitted <==**

and thus (assuming that δ(K) ≤ c|K|[−][3] ) we have 

**==> picture [209 x 13] intentionally omitted <==**

which implies that 

**==> picture [222 x 12] intentionally omitted <==**

whenever δ(K) ≤ c|K|[−][3] , where K[′] is either the interval K[′] = [k− − 1, k+]Z[∗] or K[′] = [k−, k+ + 1]Z[∗] . In either case, we call K[′] an enlargement of K. 

Now we can prove Proposition 13. By symmetry we may assume j is positive. We can also assume j is large, as the claim follows from compactness for bounded j. As before, we suppress the dependence on t. It thus suffices to show that 

**==> picture [142 x 25] intentionally omitted <==**

for large positive j. 

By iterating (60) at most log j times starting from the interval K1 ≔ [ j, j + 1]Z∗, we can find a sequence 

**==> picture [139 x 11] intentionally omitted <==**

of discrete intervals Ki = [k−,i, k+,i]Z[∗] for some 1 ≤ r ≤ log[2] +[ξ][j][ with the following] properties: 

**==> picture [347 x 12] intentionally omitted <==**

**==> picture [191 x 13] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

37 

Since |Ki| ≤ r +1 ≪ log[2] +[ξ][j][≪][log][2][j][ and][ k][+][,][i][≤][j][+][r][ ≪][j][, we have from property] (i) that 

**==> picture [98 x 13] intentionally omitted <==**

for all 1 ≤ i < r, and hence 

**==> picture [162 x 13] intentionally omitted <==**

On the other hand, from property (ii), using the bound |Kr| ≤ r + 1 ≪ log[2] ξ j in the first case and (52) and the pigeonhole principle in the second case, we have 

**==> picture [117 x 14] intentionally omitted <==**

Combining the two estimates, we obtain the claim. 

## 6. A weak bound on integrated energy 

In addition to truncations of the Hamiltonian, we will also need to control truncations of the energy[�] j�k[E] jk[(][t][).] While Proposition 13 provides some control on the summands here, it is too weak for our purposes (being of worse than polynomial growth in j, k), and we will need the following integrated bound that, while still weak, is at least of polynomial growth: 

Proposition 15 (Weak bound on integrated energy). Let J > 0. Then 

**==> picture [154 x 31] intentionally omitted <==**

We will use this bound to justify an interchange of a derivative and an infinite series summation in the next section. 

Proof. We may take J to be large, as the claim is trivial for J in the compact region J = O(1). For any discrete interval I, let QI denote the quantity 

**==> picture [114 x 31] intentionally omitted <==**

From (52) we have a crude lower bound 

**==> picture [95 x 13] intentionally omitted <==**

while from Proposition 13 we have an extremely crude upper bound 

**==> picture [160 x 13] intentionally omitted <==**

Brad Rodgers and Terence Tao 

38 

The ratio between Q[0.5J,3J]Z∗ and Q[J,2J]Z∗ is thus less than (1 + J[−][0][.][1] )[0][.][5][J][/][J][0][.][1] . By the pigeonhole principle, we can then therefore find an interval K ≔ [J−, J+]Z∗ containing [J, 2J]Z∗ and contained in [0.5J + J[0][.][1] , 3J − J[0][.][1] ]Z∗, such that 

**==> picture [213 x 12] intentionally omitted <==**

where K[′] ≔ [J− − J[0][.][1] , J+ + J[0][.][1] ]Z[∗] is a slight enlargement of K. Next, we apply Lemma 12(v) and use the fundamental theorem of calculus to obtain the identity 

**==> picture [353 x 38] intentionally omitted <==**

From Proposition 13, the left-hand side is O(J[2] log[O][(1)] J), thus 

**==> picture [302 x 38] intentionally omitted <==**

Using ab ≪ a[2] + b[2] , we thus have 

**==> picture [200 x 37] intentionally omitted <==**

Using (52), the contribution to the integral of those j outside of K[′] may be crudely bounded by O(J[2] log[O][(1)] J) (in fact one can improve this bound to O(J log[O][(1)] J) if desired, although this will not help us significantly here). The contribution of those j inside K[′] may be bounded by 

**==> picture [91 x 12] intentionally omitted <==**

thanks to (61). We conclude that 

**==> picture [76 x 12] intentionally omitted <==**

and the claim follows. 

## 7. Strong control on integrated energy 

As discussed previously, the strategy to establish convergence to local equilibrium is to study (a suitable variant of) the formal Hamiltonian 

**==> picture [93 x 25] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

39 

and its derivatives, with the intention of controlling (suitable variants of) integrated energies such as 

**==> picture [94 x 31] intentionally omitted <==**

Unfortunately, even with the bound just obtained in Proposition 13, the above expression is far from being absolutely convergent. To address this issue we need to mollify and renormalize the Hamiltonian and the energy in a number of 1 ways. We renormalize the inverse square function x �→ |x|[2][for][ x][ �][0 that appears] in the definition of the energy interactions E jk(t) by introducing the modified potential 

**==> picture [120 x 24] intentionally omitted <==**

which (for positive x) is x[1][2][minus the linearization 1][ −][2(][x][ −][1) of that function] at x = 1. As x[1][2][is convex,][ V][is non-negative, and one can verify the asymptotics] 

**==> picture [244 x 55] intentionally omitted <==**

For any distinct j, k and any Λ/2 ≤ t ≤ 0, we define the renormalization 

**==> picture [146 x 27] intentionally omitted <==**

of the interaction energy E jk(t); we observe that 

**==> picture [286 x 27] intentionally omitted <==**

For any discrete interval I ⊂ Z[∗] , we define the renormalized energy 

**==> picture [93 x 25] intentionally omitted <==**

this is clearly a non-negative quantity that is non-decreasing in I. It can also be simplified up to negligible error as follows: 

Lemma 16. If I = [I−, I+]Z∗ is a discrete interval and Λ/2 ≤ t ≤ 0, then 

**==> picture [248 x 33] intentionally omitted <==**

Brad Rodgers and Terence Tao 

40 

Proof. By symmetry and the triangle inequality we may assume without loss of generality that 0 ≤ I− ≤ I+; we may then assume that I+ is large, as the claim is trivial for I+ in the compact region I+ = O(1). By (63), it suffices to show that 

**==> picture [192 x 30] intentionally omitted <==**

We may desymmetrize the left-hand side as 

**==> picture [139 x 29] intentionally omitted <==**

By (50), it thus suffices to show that 

**==> picture [241 x 36] intentionally omitted <==**

Consider the inner sum[�] k∈I: k� j (ξk−1ξ j)[3][ .][From (44) we see that the contribution to] log[O][(1)] I+ this inner sum of those k with |k − j| ≥[1] 2[j][ (say) is][ O] � j[2] �. For the remaining range |k − j| < 2[1][j][, we can use (45) to estimate] 

**==> picture [187 x 29] intentionally omitted <==**

and so on summing we obtain 

**==> picture [271 x 34] intentionally omitted <==**

1 As k �→ k− j[is odd around][j][, the sum on the right-hand side can be estimated as] O( max(| j−I1−|,|I+− j|)[2][ ).][Using this bound we obtain (64).] 

In this section we will establish the following significant improvement to Proposition 15: 

Theorem 17. For any T > 0, one has 

**==> picture [269 x 28] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

41 

The remainder of this section is devoted to a proof of Theorem 17. The claim is trivial for T in any compact region T = O(1), so we may assume without loss of generality that T is large. Recall the notation X ⪅ Y or X = O[˜] (Y) for X ≪ Y log[O][(1)] T introduced in the notation section of the paper; this will be convenient to use in the argument that follows. (Typically, when we use this notation, we will also have some sort of power gain T[−][c] that will safely absorb all the log[O][(1)] T factors.) Let ψT : Z[∗] → R[+] be the weight function 

**==> picture [227 x 29] intentionally omitted <==**

This is a smooth positive weight that is mostly localised to the region j = O(T log T ) and fairly rapidly decaying away from this region. We introduce the smoothly truncated renormalized energy 

**==> picture [240 x 25] intentionally omitted <==**

for Λ/2 ≤ t ≤ 0. This is clearly non-negative, and from Proposition 15, (66), (62), and Fubini’s theorem we see that E[˜] T is absolutely integrable in time (in particular, it is finite for almost every Λ/2 ≤ t ≤ 0). Since the E jk are nonnegative, we see from (66) that to prove (65) it will suffice to show that 

**==> picture [237 x 28] intentionally omitted <==**

We have an analogue of Lemma 16: 

Lemma 18. For almost every Λ/2 ≤ t ≤ 0, one has 

**==> picture [244 x 35] intentionally omitted <==**

Proof. For almost every t, one sees from Proposition 15, (66), and Fubini’s theorem (and (51)) that the series 

**==> picture [226 x 30] intentionally omitted <==**

is absolutely convergent. Thus, by Fubini’s theorem and (63), it will suffice to show that 

**==> picture [209 x 30] intentionally omitted <==**

Brad Rodgers and Terence Tao 

42 

We may desymmetrize the left-hand side (again using Fubini’s theorem) as 

**==> picture [170 x 29] intentionally omitted <==**

and so it will suffice to establish the bound 

**==> picture [118 x 29] intentionally omitted <==**

for all j ∈ Z[∗] . 

As in the proof of Lemma 16, we see from (44) that the contribution of those k with |k − j| ≥[1] 2[j][ is acceptable.][For the remaining range][ |][k][ −][j][|][<] 2[1][j][, we again] use (45) to estimate 

**==> picture [185 x 28] intentionally omitted <==**

and similarly 

**==> picture [120 x 26] intentionally omitted <==**

1 and the claim follows by direct computation using the fact that k �→ k− j[is odd] around j. 

Recall that two indices j, k ∈ Z[∗] are said to be nearby, and we write j ∼T k, if one has 

**==> picture [127 x 13] intentionally omitted <==**

This is clearly a symmetric relation. 

Next, for Λ/2 ≤ t ≤ 0, we define the smoothly truncated renormalized Hamiltonian 

**==> picture [282 x 30] intentionally omitted <==**

From (66), Proposition 13, and (45) we see that the sum here is absolutely convergent for every Λ/2 ≤ t ≤ 0. We can also express it in terms of nonnegative quantities plus a small error, in a manner similar to Lemma 18, as follows. 

**==> picture [98 x 24] intentionally omitted <==**

The De Bruijn-Newman constant is non-negative 

43 

of the logarithm function x �→ log |[1] x|[;][this is][a][convex nonnegative function][on] R\{0} that vanishes precisely when |x| = 1, and obeys the asymptotics 

**==> picture [244 x 55] intentionally omitted <==**

For any Λ/2 ≤ t ≤ 0 and distinct j, k ∈ Z[∗] , we define the normalization 

**==> picture [222 x 26] intentionally omitted <==**

of the Hamiltonian interaction H jk(t); this is symmetric in j, k and non-negative, vanishing precisely when xk(t) − x j(t) = ξk − ξ j. 

Lemma 19. For every Λ/2 ≤ t ≤ 0, one has 

**==> picture [231 x 25] intentionally omitted <==**

Proof. From (71) one has 

**==> picture [239 x 27] intentionally omitted <==**

so by (69) it suffices to show that 

**==> picture [274 x 30] intentionally omitted <==**

Note from (43), (51), (45), (66) that the sum here is absolutely convergent. Desymmetrizing, it suffices to show that 

**==> picture [236 x 36] intentionally omitted <==**

The inner sum can be crudely bounded by O[˜] (1) for all j thanks to (66), (45). By (66), (50), (43), it thus suffices to show that 

**==> picture [234 x 29] intentionally omitted <==**

Brad Rodgers and Terence Tao 

44 

whenever T[0][.][5] ≤| j| ≤ T[1][.][5] (say). For j ∼T k, one has ψT (k) = ψT ( j) + O[˜] (T[−][0][.][8] ), and the contribution of the error term is acceptable by (45), so it suffices to show that 

**==> picture [234 x 29] intentionally omitted <==**

whenever | j| ≥ T[0][.][5] . But from (45) we have 

and hence 

**==> picture [251 x 72] intentionally omitted <==**

1 As k �→[log] 4π[ ξ][ j] j−k[is odd around][j][, and the set][ {][k][ :][j][ ∼][T][k][}][ is very nearly symmetric] around j, it is then easy to establish (73) as required. 

In contrast to the non-normalized interaction H jk(t), the quantity H[˜] jk(t) is well controlled when k and j are far apart: 

Lemma 20 (Long-range decay of H[˜] jk). Let j, k be distinct elements of Z[∗] , and let t be in the range Λ/2 ≤ t ≤ 0. There exists a quantity ε( j) that goes to zero as | j| →∞, such that if |k − j| ≥ ε( j)[−][1] log[2] +[ξ][j][, then] 

**==> picture [100 x 27] intentionally omitted <==**

and if ε( j) log[2] +[ξ][j][≤|][k][ −][j][| ≤][ε][(][j][)][−][1][ log][2] +[ξ][j][, one has the refinement] 

**==> picture [96 x 27] intentionally omitted <==**

Finally, in the remaining region |k − j| < ε( j) log[2] +[ξ][j][, one has the crude bound] H˜ jk(t) ≪ (log[2] +[j][) log] +[log] +[j][.] 

Proof. First suppose that |k − j| ≥[1] 2[|][j][|][ (so in particular][ |][k][ −][j][|][≍|][j][|][ +][ |][k][|][).][From] (50) one has 

xk(t) − x j(t) = ξk − ξ j + O(log+(| j| + |k|)) 

while from (44) one has 

**==> picture [104 x 25] intentionally omitted <==**

45 

The De Bruijn-Newman constant is non-negative 

and thus 

**==> picture [143 x 28] intentionally omitted <==**

and the claim then follows from (70) (noting that the case | j| + |k| = O(1) can be treated by compactness). 

Now suppose that ε( j)[−][1] log[2] +[ξ][j][≤|][k][ −][j][|][<][1] 2[|][j][|][.][By symmetry we can take] j positive; we may also assume j large, as the bounded case j = O(1) may be treated by compactness. From (50) one then has 

**==> picture [136 x 11] intentionally omitted <==**

and from (44) and one has 

**==> picture [205 x 25] intentionally omitted <==**

and hence 

**==> picture [146 x 28] intentionally omitted <==**

The claim then follows from (70). 

Next, suppose that ε( j) log[2] +[ξ][j][≤|][k][ −][j][|][≤][ε][(][j][)][−][1][ log][2] +[ξ][j][.][In this case,][from] (52) (iterated O(ε( j)[−][1] ) times) and (45) we have 

**==> picture [178 x 13] intentionally omitted <==**

while from (44) we continue to have (75), and hence 

**==> picture [173 x 28] intentionally omitted <==**

with the decay rate in the o j→∞ notation independent of the choice of function ε(). For ε( j) going to zero sufficiently slowly, the claim once again follows from (70). 

Finally, for the remaining case |k − j| < ε( j) log[2] +[ξ][j][(which][implies][x][k][(][t][)][ −] x j(t) ≪ log[2] +[j][ thanks to (52)) the claim follows from Proposition 13 and (70).] 

We call a (time-dependent) quantity moderately sized if it is of the form O(T log[3] +[T][+][E][˜][T][(][t][)), and][ negligible][ if it is of the form][ o][T][→∞][(][T][ log][3] +[T][+][E][˜][T][(][t][)).] The following lemma gives some examples of moderately sized and negligible quantities: 

Lemma 21. Let t be in the range Λ/2 ≤ t ≤ 0. 

46 

Brad Rodgers and Terence Tao 

(i) The quantity 

**==> picture [95 x 29] intentionally omitted <==**

is moderately sized. 

(ii) The quantity 

**==> picture [127 x 28] intentionally omitted <==**

is moderately sized. 

- (iii) For any absolute constants C, c > 0, the expression 

**==> picture [149 x 29] intentionally omitted <==**

is negligible. 

- (iv) For any absolute constants C, c > 0, the expression 

**==> picture [149 x 29] intentionally omitted <==**

is negligible. 

Similarly if the xi(t) are replaced by ξi throughout. 

Proof. For brevity we omit the explicit dependence on the time t. Also, all summation indices i, j, k are understood to range in Z[∗] . From (44) we see that 

**==> picture [99 x 29] intentionally omitted <==**

for all j ∈ Z[∗] , and hence 

**==> picture [163 x 28] intentionally omitted <==**

From this and Lemma 16 we conclude (i). Using 

**==> picture [166 x 26] intentionally omitted <==**

we then obtain (ii). If instead we use 

**==> picture [208 x 27] intentionally omitted <==**

we obtain (iii) and (iv). Similarly if the xi are replaced by ξi throughout. 

The De Bruijn-Newman constant is non-negative 

47 

We now have the following crucial derivative computation: 

Proposition 22. In the range Λ/2 ≤ t ≤ 0, the function HT is absolutely continuous, and the derivative ∂tH[˜] T (t) is equal to −4 E[˜] T (t) plus negligible terms for almost all t. In other words, one has 

**==> picture [265 x 16] intentionally omitted <==**

for almost every t. 

Remark 23. This may be compared with Lemma 12(v) or indeed the formal identity (57). That the right hand side is approximated in terms the renormalized energy, rather than just the energy, may be thought of heuristically as being a result of ∂tH vanishing when the zeros x j settle on an equilibrium, being spaced like the points ξ j. 

Proof. As before, we omit the explicit dependence on t, and all summation indices are understood to lie in Z[∗] . By (56) we have 

**==> picture [271 x 33] intentionally omitted <==**

If we formally insert this into (69), and desymmetrize in j and k, we would obtain the identity 

**==> picture [272 x 31] intentionally omitted <==**

However, we need to justify the interchange of the derivative and the infinite summation. First, we use the fundamental theorem of calculus to rewrite (77) in integral form as 

**==> picture [331 x 33] intentionally omitted <==**

for any Λ/2 ≤ t0 ≤ 0. Multiplying by ψT ( j)ψT (k), we conclude that 

**==> picture [316 x 68] intentionally omitted <==**

Brad Rodgers and Terence Tao 

48 

By the dominated convergence theorem, we can interchange the outer sum and the integral as soon as we can show that the expression 

**==> picture [331 x 103] intentionally omitted <==**

is finite. By symmetry in j and k, it suffices to show that 

is finite. But using (52), (50) we can crudely bound 

**==> picture [340 x 32] intentionally omitted <==**

(using the convention x0(t) = 0), so the expression (79) may in turn be crudely bounded by 

**==> picture [306 x 29] intentionally omitted <==**

and this will be finite thanks to Proposition 15 and (66). We conclude (after desymmetrizing in j and k) that 

**==> picture [319 x 30] intentionally omitted <==**

The above analysis also shows that the integrand is absolutely integrable in time. From the Lebesgue differentiation theorem, we conclude that H[˜] T is absolutely continuous and that (78) holds at almost every time t. 

To conclude the proof of the proposition, it will thus suffice to show that 

**==> picture [244 x 31] intentionally omitted <==**

is equal to E[˜] T plus negligible terms. We can split this expression as X1 + X2 + 

The De Bruijn-Newman constant is non-negative 

49 

X3 + X4, where 

**==> picture [216 x 130] intentionally omitted <==**

We first claim that X4 is negligible. From (50) we have 

xk − xi = ξk − ξi + O(log+(|i| + |k|)) 

and hence (by (44)) 

**==> picture [160 x 28] intentionally omitted <==**

which implies that 

**==> picture [196 x 30] intentionally omitted <==**

From (44) we may crudely bound this sum by O[˜] (1). By Lemma 21(iii), this shows that the contribution to X4 of those k for which |k| ≤ T[0][.][9] or |k| ≥ T[1][.][1] (say) is negligible, so we may assume T[0][.][9] ≤|k| ≤ T[1][.][1] . Let A ≥ 2 be a large constant. Using (44) we may write 

**==> picture [286 x 31] intentionally omitted <==**

For the first sum on the right-hand side, we use (45) (as in the proof of (74)) as well as (43) to conclude that 

**==> picture [139 x 27] intentionally omitted <==**

where the subscript in the OA notation means that the implied constant can depend on A. As i �→[log] 4π[ ξ][k] k1−i[is odd around][ k][, we conclude that] 

**==> picture [122 x 29] intentionally omitted <==**

50 

Brad Rodgers and Terence Tao 

Meanwhile, combining the i and −i terms and using (44), (43) we have 

**==> picture [208 x 30] intentionally omitted <==**

Sending A slowly to infinity, we conclude that 

**==> picture [134 x 30] intentionally omitted <==**

and the negligibility of X4 then follows from Lemma 21(ii). 

Now we claim that X2 is negligible. Thanks to the restrictions on i, j, k, we see that 

**==> picture [178 x 16] intentionally omitted <==**

and hence 

ψT ( j)ψT (k) = ψT (i)[2][/][3] ψT ( j)[2][/][3] ψT (k)[2][/][3] + O[˜] ((T + |k|)[−][0][.][8] ψT ( j)ψT (k)). 

The sum 

**==> picture [158 x 31] intentionally omitted <==**

symmetrises to zero, and hence 

**==> picture [197 x 29] intentionally omitted <==**

Estimating |xk−x j1||xk−xi|[≪] |xk−1x j|[2][+] |xk−1xi|[2][and][performing][the][i][or][j][summation] respectively, we conclude that 

**==> picture [149 x 28] intentionally omitted <==**

and so X2 is negligible thanks to Lemma 21(i). 

We have shown that the expression (80) is equal to X1 + X3 plus negligible terms. A similar argument (replacing xi with ξi throughout) shows that the expression 

**==> picture [244 x 31] intentionally omitted <==**

is equal to X1[′][+][ X] 3[′][plus negligible terms, where] 

**==> picture [218 x 61] intentionally omitted <==**

51 

The De Bruijn-Newman constant is non-negative 

From Lemma 18, we see that E[˜] T is equal to 

**==> picture [288 x 30] intentionally omitted <==**

up to negligible terms. From (43), (44) we have 

**==> picture [174 x 29] intentionally omitted <==**

when j � k and j ≁T k, so the final term in (82) is negligible. Thus, to complete the proof of the proposition, it will suffice to show that the expression (81) and the difference X3 − X3[′][are both negligible.] 

The expression (81) may be rearranged as 

**==> picture [165 x 33] intentionally omitted <==**

By (44), both inner sums are O[˜] (1), so the contribution of those |k| ≤ T[0][.][5] or |k| ≥ T[1][.][5] (say) are negligible. For T[0][.][5] < |k| ≤ T[1][.][5] , we see from (72) that the factor[�] j: j∼T k ξψkT−(ξj j)[is][o][T][→∞][(log][ T][),][and][from][(73),][(44),][and][the][triangle] inequality we also see that[�][′] i: i�k ξk1−ξi[=][O][(log][ T][).][Thus][(81)][is][negligible][as] required. 

Finally, we show that X3 − X3[′][is negligible. This quantity may be written as] 

**==> picture [310 x 29] intentionally omitted <==**

Observe that if |k − j| and |k − i| are both larger than or equal to T[0][.][1] , then from (50), (44) one has 

**==> picture [353 x 28] intentionally omitted <==**

and so the contribution of this case is negligible. From the triangle inequality, we see that it is not possible for |k − j| and |k − i| to both be less than T[0][.][1] , so it remains to treat the components 

**==> picture [325 x 51] intentionally omitted <==**

52 

Brad Rodgers and Terence Tao 

and 

**==> picture [347 x 40] intentionally omitted <==**

**==> picture [19 x 10] intentionally omitted <==**

Consider first (83). From the triangle inequality we have | j − k| ≫ T[0][.][2] , and hence by (50) 

**==> picture [236 x 45] intentionally omitted <==**

By Lemma 21(ii) and (44) we may thus replace in (83), leaving us with 

**==> picture [260 x 40] intentionally omitted <==**

up to negligible errors. But by (45) and the hypothesis |i − k| ≤ T[0][.][1] , one may bound 

**==> picture [170 x 39] intentionally omitted <==**

when T[0][.][9] ≤|k| ≤ T[1][.][1] , and use the weaker bound 

**==> picture [149 x 39] intentionally omitted <==**

for all other k, so this expression is also negligible by Lemma 21(ii), (iii), (iv) (noting that ψT (k) and ψT (i) are comparable). A similar argument also handles (84). 

To use Proposition 22, we need estimates that ensure E[˜] T is large when H[˜] T is large. To this end we have 

Lemma 24. Let m be a natural number, and let Λ/2 ≤ t ≤ 0. Let T > 0, and let δE˜T=(tδ) ≫(T ) go to zero as Tδ2[2][m] T log[3] +[T][where the implied constant is absolute.] →∞ sufficiently slowly. If H[˜] T (t) ≥ δmT log[3] +[T, then] 

Proof. As before, we suppress explicit dependence on t, and we may assume T to be large as the claim is trivial from compactness for T = O(1). From Lemma 19 we have (for δ decaying sufficiently slowly) that 

**==> picture [192 x 29] intentionally omitted <==**

53 

The De Bruijn-Newman constant is non-negative 

From Lemma 20 we see that 

**==> picture [163 x 27] intentionally omitted <==**

for any j ∈ Z[∗] , which implies that 

**==> picture [214 x 31] intentionally omitted <==**

if δ(T ) goes to zero slowly enough. By (69), we conclude that 

**==> picture [277 x 27] intentionally omitted <==**

We now claim that 

**==> picture [279 x 36] intentionally omitted <==**

(say). To see this, we use (70) and (45) to bound 

**==> picture [177 x 26] intentionally omitted <==**

and also ψT ( j) ≍ ψT (k) for j, k in the sum. Thus we may bound (86) by 

**==> picture [276 x 32] intentionally omitted <==**

We may directly compute 

**==> picture [169 x 28] intentionally omitted <==**

if δ = δ(T ) goes to zero slowly enough. Thus it will suffice to show that 

**==> picture [267 x 32] intentionally omitted <==**

But for any natural number n, we see from telescoping series and (50) that 

**==> picture [120 x 29] intentionally omitted <==**

54 

Brad Rodgers and Terence Tao 

whenever |h| ≪ 2[n] ; summing over |h| < ε( j) log[2] +[ξ][j][, we conclude that] 

**==> picture [150 x 41] intentionally omitted <==**

which gives (87) if δ goes to zero slowly enough. From (85) and (86) we have 

**==> picture [219 x 37] intentionally omitted <==**

But for j, k in this sum, we see from (70), (62) that 

**==> picture [229 x 28] intentionally omitted <==**

and the claim follows. 

We can now shrink H[˜] T down to a reasonable size in finite time: 

Corollary 25. One has H[˜] T (t) = O(δT log[3] +[T][)][ for][ Λ][/][4][ ≤][t][ ≤][0][.] 

Proof. We may take T to be large. From Proposition 22 and Lemma 24, we see that for any natural number m, and for almost every time t for which one has 

**==> picture [88 x 13] intentionally omitted <==**

one has 

**==> picture [111 x 13] intentionally omitted <==**

for some absolute constant c > 0. In particular, if m is larger than some large absolute constant m0, and Λ/2 ≤ t ≤ Λ/4 is such that 

**==> picture [254 x 13] intentionally omitted <==**

then it is not possible (for m0 large enough) to have H[˜] T (t[′] ) ≥ δmT log[3] T for all t ≤ t[′] ≤ t + c[−][1] 2[−][2][m] , as this would violate the fundamental theorem of calculus for absolutely continuous functions. Thus, by the intermediate value theorem, there exists t ≤ t[′] ≤ t + c[−][1] 2[−][2][m] such that 

**==> picture [174 x 13] intentionally omitted <==**

and on iterating this we conclude (for m0 large enough) that there exists t ≤ t[′′] ≤ t + 2c[−][1] 2[−][2][m][0] such that 

**==> picture [217 x 12] intentionally omitted <==**

55 

The De Bruijn-Newman constant is non-negative 

We run this argument with t set equal to Λ/2, and m the unique integer obeying (88), to conclude (for m0 large enough) that there exists Λ/2 ≤ t[′′] ≤ Λ/4 obeying (89). (Note that this conclusion is immediate if the initial value of m was already less than m0.) On the other hand, from Proposition 22 we have ∂tH[˜] T (t) ≤ O(δT log[3] T ) for almost every t[′′] ≤ t ≤ 0, if δ decays sufficiently slowly. The claim now follows from the fundamental theorem of calculus (absorbing m0 into the implied constants), recalling that H[˜] T is non-negative. 

From Proposition 22 and the fundamental theorem of calculus for absolutely continuous functions, one has 

**==> picture [284 x 28] intentionally omitted <==**

and the claim (68) now follows from Corollary 25. This concludes the proof of Theorem 17. 

## 8. Controlling the energy at time 0 

In the previous section we controlled a time average of the energy. Now, using monotonicity properties of the energy, we can in fact control energy at time zero: 

Proposition 26 (Energy bound at time zero). Let T be large. Then 

**==> picture [162 x 13] intentionally omitted <==**

Proposition 26 will be proven[16] as follows. First we locate a good initial interval I[0] = [I−[0][,][ I] +[0][]:] 

Proposition 27 (Locating a good interval). Let T be large. Then there exists an interval I[0] = [I−[0][,][ I] +[0][]][Z][∗][containing][[0][.][9][T][ log][ T][,][ 2][.][1][T][ log][ T][]][Z][∗][and][contained][in] [0.8T log T, 2.2T log T ]Z∗ such that 

**==> picture [215 x 31] intentionally omitted <==**

where ± ranges over both choices of sign +, − and n ranges over natural numbers with 1 ≤ 2[n] ≤ 10T log T. 

Recall that O[˜] (1) is any quantity which is O(log[O][(1)] T ). 

16We thank Ofer Zeitouni for pointing out an error in a previous version of this argument. 

56 

Brad Rodgers and Terence Tao 

Proof. By the pigeonhole principle, it suffices to show that 

**==> picture [328 x 31] intentionally omitted <==**

By the triangle inequality (and the definition of O[˜] ) it suffices to show that 

**==> picture [253 x 28] intentionally omitted <==**

for either choice of sign ± and any 1 ≤ 2[n] ≤ 0.1T log T . But from the Fubini– Tonelli theorem and the definition of modified energies E[˜][I] we see that 

**==> picture [306 x 28] intentionally omitted <==**

and the claim now follows from Theorem 17. 

Once the interval I[0] is located, the main step is to iterating the following claim: 

Proposition 28 (Energy propagation inequality). Let T be large, let I = [I−, I+]Z[∗] be an interval containing [T log T, 2T log T ]Z[∗] and contained in [0.5T log T, 3T log T ]Z[∗] , let I[0] be as in Lemma 27, and let Λ/4 ≤ t1 ≤ t2 ≤ 0 be such that t2 ≤ t1 + 100 log1[2] T[.] Then 

**==> picture [188 x 13] intentionally omitted <==**

**==> picture [308 x 13] intentionally omitted <==**

Let us assume Proposition 28 for the moment and finish the proof of Proposition 26. From Theorem 17 we have 

**==> picture [199 x 27] intentionally omitted <==**

and so by the pigeonhole principle, we may find Λ/4 ≤ t0 ≤ 0 such that 

**==> picture [167 x 13] intentionally omitted <==**

In particular 

**==> picture [110 x 14] intentionally omitted <==**

Applying Proposition 28 O(log[2] T ) times to get from t0 to 0 (starting from the interval I[0] and shrinking it by at most O(log[5] T ) during the entire process), we conclude that 

**==> picture [120 x 13] intentionally omitted <==**

57 

The De Bruijn-Newman constant is non-negative 

for some interval [I−, I+]Z[∗] containing [T log T, 2T log T ]Z[∗] and contained in [0.5T log T, 3T log T ]Z∗. Since E[˜][I] (0) is monotone in I, Proposition 26 follows. 

It remains to establish Proposition 28. We use an argument due to Bourgain [2, §4] that combines local conservation laws (or, in this case, local monotonicity formulae) with the pigeonhole principle. 

The first step is to locate a good subset of particles indexed by an interval close to [I−, I+] which does not gain too much energy due to interactions its environment, due to separation between these particles and the environment. From (50) and the pigeonhole principle, one can find natural numbers 

**==> picture [270 x 13] intentionally omitted <==**

such that 

**==> picture [223 x 25] intentionally omitted <==**

(say) and similarly 

**==> picture [114 x 25] intentionally omitted <==**

From Lemma 12(iv) applied to K = { j− − 1, j−} we have 

**==> picture [103 x 13] intentionally omitted <==**

for all t1 ≤ t ≤ t2. Since t2 − t1 ≤ 1[we][conclude from the fundamental] 100 log[2] T[,] theorem of calculus and (90) that 

**==> picture [221 x 24] intentionally omitted <==**

for all t1 ≤ t ≤ t2. Similarly 

**==> picture [222 x 24] intentionally omitted <==**

The basic point is that because the particles x j−, . . . , x j+ never get too close to the remaining particles x j, j < j− and x j, j > j+ in the system, the total energy of former set of particles will remain approximately conserved over short periods of time thanks to Lemma 12. More precisely, let K now denote the discrete interval K ≔ [ j−, j+]Z[∗] , and define the un-normalized energy 

**==> picture [107 x 25] intentionally omitted <==**

From Lemma 12 we have 

**==> picture [206 x 36] intentionally omitted <==**

58 

Brad Rodgers and Terence Tao 

for t1 ≤ t ≤ t2. But from (91), (92), (50) we have 

**==> picture [322 x 139] intentionally omitted <==**

**==> picture [299 x 134] intentionally omitted <==**

Inserting these bounds and integrating using the fundamental theorem of calculus, Proposition 27, and Theorem 17, , we conclude that 

**==> picture [188 x 13] intentionally omitted <==**

which by monotonicity of E[K] in K implies that 

**==> picture [188 x 13] intentionally omitted <==**

Applying Lemma 16, we conclude that 

**==> picture [270 x 37] intentionally omitted <==**

(the factor of two coming because if j, k ∈ I are not both in I[′] then at least one of the cases j ∈ I\I[′] , k ∈ I and k ∈ I\I[′] , j ∈ I occurs). But from (44) one has 

**==> picture [88 x 36] intentionally omitted <==**

and Proposition 28 follows. 

59 

The De Bruijn-Newman constant is non-negative 

## 9. Contradicting pair correlation 

It remains to see that Proposition 26 is in contradiction with results that are known to be the case for the points x j(0). Note in particular that 

**==> picture [291 x 30] intentionally omitted <==**

In this range using (43) and (45) we have ξ j+1 − ξ j ∼ 4π/ log+ T , and so Proposition 26 implies that 

**==> picture [263 x 30] intentionally omitted <==**

By Markov’s inequality (see [28, Ch. 1]), this implies that 

**==> picture [131 x 27] intentionally omitted <==**

for a fraction 1 − oT →∞(1) of j ∈ [T log T, 2T log T ]. But using the properties (62) of the function V, this implies that 

**==> picture [129 x 26] intentionally omitted <==**

or 

**==> picture [237 x 25] intentionally omitted <==**

for a fraction 1 − oT →∞(1) of j ∈ [T log T, 2T log T ]. 

In particular since the points x j(0) are twice the imaginary ordinates of nontrivial zeroes of the Riemann zeta function, this implies that the gaps between the zeroes of the zeta function are rarely much larger or smaller than the mean spacing. But this contradicts perhaps most strikingly results of Montgomery [16] who determined on the Riemann Hypothesis the pair correlation measure for the zeroes, measured against a class of band-limited functions. As noted by Montgomery his result implies that a positive proportion of zeroes have a spacing between them strictly smaller than mean spacing. The proof of this claim is not written down in [16], but Conrey, et. al. prove as their main result of [7] (using different ideas) that for any λ > .77 there exists a constant c(λ) > 0 such that at least a proportion c(λ) of j ≤ T log T satisfy 

**==> picture [108 x 25] intentionally omitted <==**

This contradicts (93) and therefore the assumption that Λ < 0. 

60 

Brad Rodgers and Terence Tao 

## References 

- [1] M. Abramowitz, I.A. Stegun, Handbook of Mathematical Functions, (Dover, New York, 1965). 

- [2] J. Bourgain, Global wellposedness of defocusing critical nonlinear Schr¨odinger equation in the radial case, J. Amer. Math. Soc. 12 (1999), no. 1, 145–171. 

- [3] K. Broughan, Equivalents of the Riemann hypothesis. Vol. 2. Analytic equivalents. Encyclopedia of Mathematics and its Applications, 165. Cambridge University Press, Cambridge, 2017. 

- [4] N. C. de Bruijn, The roots of trigonometric integrals, Duke J. Math. 17 (1950), 197–226. 

- [5] A. Chang, D. Mehrle, S. J. Miller, T. Reiter, J. Stahl, D. Yott, Newman’s conjecture in function fields, J. Numb. Thy. 157 (2015), 154–169. 

- [6] J. B. Conrey, A. Ghosh, S. M. Gonek, A note on gaps between zeros of the zeta function, Bull. London Math. Soc. 16 (1984), no. 4, 421–424. 

- [7] J. B. Conrey, A. Ghosh, D. Goldston, S. M. Gonek, D. R. Heath-Brown, On the distribution of gaps between zeros of the zeta-function, Q.J. Math, 36 (1985), 43 –51. 

- [8] G. Csordas, T. S. Norfolk, R. S. Varga, A lower bound for the de Bruijn-Newman constant Λ, Numer. Math. 52 (1988), 483–497. 

- [9] G. Csordas, A. M. Odlyzko, W. Smith, R. S. Varga, A new Lehmer pair of zeros and a new lower bound for the De Bruijn-Newman constant Lambda, Electronic Transactions on Numerical Analysis. 1 (1993), 104–111. 

- [10] G. Csordas, A. Ruttan, R.S. Varga, The Laguerre inequalities with applications to a problem associated with the Riemann hypothesis, Numer. Algorithms, 1 (1991), 305–329. 

- [11] G. Csordas, W. Smith, R. S. Varga, Lehmer pairs of zeros, the de Bruijn-Newman constant Λ, and the Riemann hypothesis, Constr. Approx. 10 (1994), no. 1, 107–129. 

- [12] A. Dobner, A New Proof of Newman’s Conjecture and a Generalization, preprint. 

- [13] L. Erd˝os, B. Schlein, H.-T. Yau, Universality of random matrices and local relaxation flow, Invent. Math. 185 (2011), no.1, 75–119. 

- [14] H. Ki, Y. O. Kim, and J. Lee, On the de Bruijn-Newman constant, Advances in Mathematics, 22 (2009), 281–306. 

- [15] D. H. Lehmer, On the roots of the Riemann zeta-function, Acta Math. 95 (1956) 291–298. [16] H. L. Montgomery, The pair correlation of zeros of the zeta function, Analytic number theory (Proc. Sympos. Pure Math., Vol. XXIV, St. Louis Univ., St. Louis, Mo., 1972), pp. 181–193. Amer. Math. Soc., Providence, R.I., 1973. 

- [17] H. L. Montgomery, R. C. Vaughan, Multiplicative number theory. I. Classical theory. Cambridge Studies in Advanced Mathematics, 97. Cambridge University Press, Cambridge, 2007. 

- [18] C. M. Newman, Fourier transforms with only real zeroes, Proc. Amer. Math. Soc. 61 (1976), 246–251. 

- [19] T. S. Norfolk, A. Ruttan, R. S. Varga, A lower bound for the de Bruijn-Newman constant Λ II., in A. A. Gonchar and E. B. Saff, editors, Progress in Approximation Theory, 403–418. Springer-Verlag, 1992. 

- [20] A. M. Odlyzko, An improved bound for the de Bruijn-Newman constant, Numerical Algorithms 25 (2000), 293–303. 

- [21] D. H. J. Polymath, Effective approximation of heat flow evolution of the Riemann ξ function, and a new upper bound for the de Bruijn-Newman constant, Res. Math. Sci. 6 (2019), no. 3, Paper No. 31, 67 pp. 

- [22] G. P´olya, Uber[¨] trigonometrische Integrale mit nur reelen Nullstellen, J. Reine Angew. Math. 58 (1927), 6–18. 

61 

The De Bruijn-Newman constant is non-negative 

- [23] Y. Saouter, X. Gourdon, P. Demichel, An improved lower bound for the de Bruijn-Newman constant, Mathematics of Computation. 80 (2011), 2281–2287. 

- [24] E.M. Stein, R. Shakarchi. Complex analysis (Vol. 2). Princeton University Press, 2010. 

- [25] J. Stopple, Notes on Low discriminants and the generalized Newman conjecture, Funct. Approx. Comment. Math., vol. 51, no. 1 (2014), pp. 23–41. 

- [26] J. Stopple, Lehmer pairs revisited, Exp. Math. 26 (2017), no. 1, 45–53. 

- [27] T. Tao, Nonlinear dispersive equations. Local and global analysis. CBMS Regional Conference Series in Mathematics, 106. Published for the Conference Board of the Mathematical Sciences, Washington, DC; by the American Mathematical Society, Providence, RI, 2006. 

- [28] T. Tao, V.H. Vu. Additive Combinatorics (Vol. 105). Cambridge University Press, 2006. 

- [29] H. J. J. te Riele, A new lower bound for the de Bruijn-Newman constant, Numer. Math., 58 (1991), 661–667. 

- [30] E. C. Titchmarsh, The Theory of the Riemann Zeta-function, Second ed. (revised by D. R. Heath-Brown), Oxford University Press, Oxford, 1986. 

