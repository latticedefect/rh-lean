# Finite extinction time for the solutions to the Ricci flow on certain three-manifolds 

Grisha Perelman[∗] 

November 26, 2024 

In our previous paper we constructed complete solutions to the Ricci flow with surgery for arbitrary initial riemannian metric on a (closed, oriented) three-manifold [P,6.1], and used the behavior of such solutions to classify threemanifolds into three types [P,8.2]. In particular, the first type consisted of those manifolds, whose prime factors are diffeomorphic copies of spherical space forms and S[2] × S[1] ; they were characterized by the property that they admit metrics, that give rise to solutions to the Ricci flow with surgery, which become extinct in finite time. While this classification was sufficient to answer topological questions, an analytical question of significant independent interest remained open, namely, whether the solution becomes extinct in finite time for every initial metric on a manifold of this type. 

In this note we prove that this is indeed the case. Our argument (in conjunction with [P,§1-5]) also gives a direct proof of the so called ”elliptization conjecture”. It turns out that it does not require any substantially new ideas: we use only a version of the least area disk argument from [H,§11] and a regularization of the curve shortening flow from [A-G]. 

## 1 Finite time extinction 

1.1 Theorem. Let M be a closed oriented three-manifold, whose prime decomposition contains no aspherical factors. Then for any initial metric on M the solution to the Ricci flow with surgery becomes extinct in finite time. 

Proof for irreducible M . Let ΛM denote the space of all contractible loops in C[1] (S[1] → M ). Given a riemannian metric g on M and c ∈ ΛM, define A(c, g) to be the infimum of the areas of all lipschitz maps from D[2] to M, whose restriction to ∂D[2] = S[1] is c. For a family Γ ⊂ ΛM let A(Γ, g) be the supremum of A(c, g) over all c ∈ Γ. Finally, for a nontrivial homotopy class α ∈ π∗(ΛM, M ) let A(α, g) be the infimum of A(Γ, g) over all Γ ∈ α. Since M is not aspherical, it follows from a classical (and elementary) result of Serre that such a nontrivial homotopy class exists. 

> ∗St.Petersburg branch of Steklov Mathematical Institute, Fontanka 27, St.Petersburg 191023, Russia. Email: perelman@pdmi.ras.ru or perelman@math.sunysb.edu 

1 

1.2 Lemma. (cf. [H,§11]) If g[t] is a smooth solution to the Ricci flow, then for any α the rate of change of the function A[t] = A(α, g[t] ) satisfies the estimate 

**==> picture [106 x 22] intentionally omitted <==**

(in the sense of the lim sup of the forward difference quotients), where Rmin[t] denotes the minimum of the scalar curvature of the metric g[t] . 

A rigorous proof of this lemma will be given in §3, but the idea is simple and can be explained here. Let us assume that at time t the value A[t] is attained by the family Γ, such that the loops c ∈ Γ where A(c, g[t] ) is close to A[t] are embedded and sufficiently smooth. For each such c consider the minimal disk Dc with boundary c and with area A(c, g[t] ). Now let the metric evolve by the Ricci flow and let the curves c evolve by the curve shortening flow (which moves every point of the curve in the direction of its curvature vector at this point) with the same time parameter. Then the rate of change of the area of Dc can be computed as 

**==> picture [129 x 25] intentionally omitted <==**

where Ric[T] is the Ricci tensor of M restricted to the tangent plane of Dc, and kg is the geodesic curvature of c with respect to Dc (cf. [A-G, Lemma 3.2]). In three dimensions the first integrand equals −[1] 2[R][ −][(][K][ −][det][II)][,][where][K][is][the] intrinsic curvature of Dc and det II, the determinant of the second fundamental form, is nonpositive, because Dc is minimal. Thus, the rate of change of the area of Dc can be estimated from above by 

**==> picture [205 x 24] intentionally omitted <==**

by the Gauss-Bonnet theorem, and the statement of the lemma follows. 

The problem with this argument is that if Γ contains curves, which are not immersed (for instance, a curve could pass an arc once in one direction and then make an about turn and pass the same arc in the opposite direction), then it is not clear how to define curve shortening flow so that it would be continuous both in the time parameter and in the family parameter. In §3 we’ll explain how to circumvent this difficulty, essentially by adding one dimension to the ambient manifold. This regularization of the curve shortening flow has been worked out by Altschuler and Grayson [A-G] (who were interested in approximating the singular curve shortening flow on the plane and obtained for that case more precise results than what we need). 

1.3 Now consider the solution to the Ricci flow with surgery. Since M is assumed irreducible, the surgeries are topologically trivial, that is one of the components of the post-surgery manifold is diffeomorphic to the pre-surgery manifold, and all the others are spheres. Moreover, by the construction of the surgery [P,4.4], the diffeomorphism from the pre-surgery manifold to the post-surgery one can be chosen to be distance non-increasing ( more precisely, (1 + ξ)-lipschitz, where ξ > 0 can be made as small as we like). It follows that 

2 

the conclusion of the lemma above holds for the solutions to the Ricci flow with surgery as well. 

Now recall that the evolution equation for the scalar curvature 

**==> picture [198 x 22] intentionally omitted <==**

1 A[t] implies the estimate Rmin[t][≥−][3] 2 t+const[.][It][follows][that][A][ˆ][t][=] t+const[satisfies] dtd[A][ˆ][t][≤−] t+const2π[,][which][implies][finite][extinction][time][since][the][right][hand][side] is non-integrable at infinity whereas A[ˆ][t] can not become negative. 

1.4 Remark. The finite time extinction result for irreducible non-aspherical manifolds already implies (in conjuction with the work in [P,§1-5] and the Kneser finiteness theorem) the so called ”elliptization conjecture”, claiming that a closed manifold with finite fundamental group is diffeomorphic to a spherical space form. The analysis of the long time behavior in [P,§6-8] is not needed in this case; moreover the argument in [P,§5] can be slightly simplified, replacing the sequences rj , κj, δ[¯] j by single values r, κ, δ,[¯] since we already have an upper bound on the extinction time in terms of the initial metric. 

In fact, we can even avoid the use of the Kneser theorem. Indeed, if we start from an initial metric on a homotopy sphere (not assumed irreducible), then at each surgery time we have (almost) distance non-increasing homotopy equivalences from the pre-surgery manifold to each of the post-surgery components, and this is enough to keep track of the nontrivial relative homotopy class of the loop space. 

1.5 Proof of theorem 1.1 for general M . The Kneser theorem implies that our solution undergoes only finitely many topologically nontrivial surgeries, so from some time T on all the surgeries are trivial. Moreover, by the Milnor uniqueness theorem, each component at time T satisfies the assumption of the theorem. Since we already know from 1.4 that there can not be any simply connected prime factors, it follows that every such component is either irreducible, or has nontrivial π2; in either case the proof in 1.1-1.3 works. 

## 2 Preliminaries on the curve shortening flow 

## In this section we rather closely follow [A-G]. 

2.1 Let M be a closed n-dimensional manifold, n ≥ 3, and let g[t] be a smooth family of riemannian metrics on M evolving by the Ricci flow on a finite time interval [t0, t1]. It is known [B] that g[t] for t > t0 are real analytic. Let c[t] be a solution to the curve shortening flow in (M, g[t] ), that is c[t] satisfies the equation d[=][H][t][(][x][)][,][where][x][is][the][parameter][on][S][1][,][and][H][t][is][the][curvature] dt[c][t][(][x][)] vector field of c[t] with respect to g[t] . It is known [G-H] that for any smoothly immersed initial curve c the solution c[t] exists on some time interval [t0, t[′] 1[)][,][ each] c[t] for t > t0 is an analytic immersed curve, and either t[′] 1[=][ t][1][,][or][the][curvature] 1 k[t] = g[t] (H[t] , H[t] ) 2 is unbounded when t → t[′] 1[.] 

3 

Denote by X[t] the tangent vector field to c[t] , and let S[t] = g[t] (X[t] , X[t] )[−] 2[1] X[t] be the unit tangent vector field; then H = ∇SS (from now on we drop the superscript t except where this omission can cause confusion). We compute 

**==> picture [263 x 21] intentionally omitted <==**

which implies 

**==> picture [230 x 12] intentionally omitted <==**

Now we can compute 

**==> picture [281 x 21] intentionally omitted <==**

where primes denote differentiation with respect to the arclength parameter s, and where dots stand for the terms containing the curvature tensor of g, which can be estimated in absolute value by const · (k[2] + k). Thus the curvature k 

**==> picture [239 x 22] intentionally omitted <==**

Now it follows from (1) and (4) that the length L and the total curvature Θ = � kds satisfy 

**==> picture [227 x 23] intentionally omitted <==**

**==> picture [229 x 23] intentionally omitted <==**

In particular, both quantities can grow at most exponentially in t (they would be non-increasing in a flat manifold). 

2.2 In general the curvature of c[t] may concentrate near certain points, creating singularities. However, if we know that this does not happen at some time t[∗] , then we can estimate the curvature and higher derivatives at times shortly thereafter. More precisely, there exist constants ǫ, C1, C2, ... (which may depend on the curvatures of the ambient space and their derivatives, but are independent of c[t] ), such that if at time t[∗] for some r > 0 the length of c[t] is at least r and the total curvature of each arc of length r does not exceed ǫ, then for every t ∈ (t[∗] , t[∗] + ǫr[2] ) the curvature k and higher derivatives satisfy the estimates k[2] = g(H, H) ≤ C0(t − t[∗] )[−][1] , g(∇SH, ∇SH) ≤ C1(t − t[∗] )[−][2] , ... This can be proved by adapting the arguments of Ecker and Huisken [E-Hu]; see also [A-G,§4]. 

2.3 Now suppose that our manifold (M, g[t] ) is a metric product (M,[¯] ¯g[t] ) × S[1] λ[,] where the second factor is the circle of constant length λ; let U denote the unit 

4 

tangent vector field to this factor. Then u = g(S, U ) satisfies the evolution equation 

**==> picture [236 x 21] intentionally omitted <==**

Assume that u was strictly positive everywhere at time t0 (in this case the curve is called a ramp). Then it will remain positive and bounded away from zero as long as the solution exists. Now combining (4) and (7) we can estimate the right hand side of the evolution equation for the ratio u[k][and][conclude][that] this ratio, and hence the curvature k, stays bounded (see [A-G,§2]). It follows that c[t] is defined on the whole interval [t0, t1]. 

2.4 Assume now that we have two ramp solutions c[t] 1[, c][t] 2[,][each][winding][once] around the S[1] λ[factor.][Let][µ][t][be][the][infimum][of][the][areas][of][the][annuli][with] boundary c[t] 1[∪][c][t] 2[.][Then] 

**==> picture [226 x 22] intentionally omitted <==**

where |Rm[t] | denotes a bound on the absolute value of sectional curvatures of g[t] . Indeed, the curves c[t] 1[and][c][t] 2[,][being][ramps,][are][embedded][and][without] substantial loss of generality we may assume them to be disjoint. In this case the results of Morrey [M] and Hildebrandt [Hi] yield an analytic minimal annulus A, immersed, except at most finitely many branch points, with prescribed boundary and with area µ. The rate of change of the area of A can be computed as 

**==> picture [223 x 57] intentionally omitted <==**

where the first inequality comes from the Gauss-Bonnet theorem, with possible contribution of the branch points, and the second one is due to the fact that a minimal surface has nonpositive extrinsic curvature with respect to any normal vector. 

2.5 The estimate (8) implies that µ[t] can grow at most exponentially; in particular, if c[t] 1[and][c][t] 2[were][very][close][at][time][t][0][,][then][they][would][be][close][for] all t ∈ [t0, t1] in the sense of minimal annulus area. In general this does not imply that the lengths of the curves are also close. However, an elementary argument shows that if ǫ > 0 is small then, given any r > 0, one can find µ,¯ depending only on r and on upper bound for sectional curvatures of the ambient space, such that if the length of c[t] 1[is][at][least][ r,][each arc][of][ c][t] 1[with][length][r][has] total curvature at most ǫ, and µ[t] ≤ µ,¯ then L(c[t] 2[)][ ≥][(1][ −][100][ǫ][)][L][(][c][t] 1[)][.] 

## 3 Proof of lemma 1.2 

3.1 In this section we prove the following statement 

5 

Let M be a closed three-manifold, and let (M, g[t] ) be a smooth solution to the Ricci flow on a finite time interval [t0, t1]. Suppose that Γ ⊂ ΛM is a compact family. Then for any ξ > 0 one can construct a continuous deformation Γ[t] , t ∈ [t0, t1], Γ[t][0] = Γ, such that for each curve c ∈ Γ either the value A(c[t][1] , g[t][1] ) is bounded from above by ξ plus the value at t = t1 of the solution to the ODE dtd[w][(][t][)][=][−][2][π][−][1] 2[R] min[t][w][(][t][)][with][the][initial][data] w(t0) = A(c[t][0] , g[t][0] ), or L(c[t][1] ) ≤ ξ; moreover, if c was a constant map, then all c[t] are constant maps. It is clear that our statement implies lemma 1.2, because a family consisting of very short loops can not represent a nontrivial relative homotopy class. 

3.2 As a first step of the proof of the statement we can replace Γ by a family, which consists of piecewise geodesic loops with some large fixed number of vertices and with each segment reparametrized in some standard way to make the parametrizations of the whole curves twice continuously differentiable. 

Now consider the manifold Mλ = M × S[1] λ[,][ 0][<][λ][<][1][,][and][for][each][c][∈][Γ] consider the smooth embedded closed curve cλ such that p1cλ(x) = c(x) and p2cλ(x) = λx mod λ, where p1 and p2 are projections of Mλ to the first and second factor respectively, and x is the parameter of the curve c on the standard circle of length one. Using 2.3 we can construct a solution c[t] λ[, t][∈][[][t][0][, t][1][]][to] the curve shortening flow with initial data cλ. The required deformation will be obtained as Γ[t] = p1Γ[t] λ[(where][Γ][t] λ[denotes][the][family][consisting][of][c][t] λ[)][for] certain sufficiently small λ > 0. We’ll verify that an appropriate λ can be found for each individual curve c, or for any finite number of them, and then show that if our λ works for all elements of a µ-net in Γ, for sufficiently small µ > 0, then it works for all elements of Γ. 

3.3 In the following estimates we shall denote by C large constants that may depend on metrics g[t] , family Γ and ξ, but are independent of λ, µ and a particular curve c. 

The first step in 3.2 implies that the lengths and total curvatures of cλ are uniformly bounded, so by 2.1 the same is true for all c[t] λ[.][ It follows that the][area] swept by c[t] λ[, t][∈][[][t][′][, t][′′][]][⊂][[][t][0][, t][1][]][is][bounded][above][by][C][(][t][′′][ −][t][′][)][,][and][therefore] we have the estimates A(p1c[t] λ[, g][t][)][ ≤][C, A][(][p][1][c][t] λ `[′′]`[, g][t] `[′′]`[)][−][A][(][p][1][c][t] λ `[′]`[, g][t] `[′]`[)][ ≤][C][(][t][′′][ −][t][′][)][.] 3.4 It follows from (5) that �tt01 � k[2] dsdt ≤ C for any c[t] λ[.][Fix][some][large] constant B, to be chosen later. Then there is a subset IB(cλ) ⊂ [t0, t1] of measure at least t1 − t0 − CB[−][1] where � k[2] ds ≤ B, hence � kds ≤ ǫ on any arc of length ≤ ǫ[2] B[−][1] . Assuming that c[t] λ[are][at][least][that][long,][we][can][apply][2.2] and construct another subset JB(cλ) ⊂ [t0, t1] of measure at least t1−t0 −CB[−][1] , consisting of finitely many intervals of measure at least C[−][1] B[−][2] each, such that for any t ∈ JB(cλ) we have pointwise estimates on c[t] λ[for][curvature][and][higher] derivatives, of the form k ≤ CB, ... 

Now fix c, B, and consider any sequence of λ → 0. Assume again that the lengths of c[t] λ[are][bounded][below][by][ǫ][2][B][−][1][,][at][least][for][t][∈][[][t][0][, t][2][]][,][where][t][2][=] t1 − B[−][1] . Then an elementary argument shows that we can find a subsequence Λc and a subset JB(c) ⊂ [t0, t2] of measure at least t1 − t0 − CB[−][1] , consisting of finitely many intervals, such that JB(c) ⊂ JB(cλ) for all λ ∈ Λc. It follows that on every interval of JB(c) the curve shortening flows c[t] λ[smoothly converge] 

6 

(as λ → 0 in some subsequence of Λc ) to a curve shortening flow in M. d Let wc(t) be the solution of the ODE dt[w][c][(][t][)][=][−][2][π][−][1] 2[R] min[t][w][c][(][t][)][with] initial data wc(t0) = A(c, g[t][0] ). Then for sufficiently small λ ∈ Λc we have A(p1c[t] λ[, g][t][)][≤][w][c][(][t][) +][1] 2[ξ][provided][that][B][>][Cξ][−][1][.][Indeed,][on][the][intervals][of] JB(c) we can estimate the change of A for the limit flow using the minimal disk argument as in 1.2, and this implies the corresponding estimate for p1c[t] λ[if] λ ∈ Λc is small enough, whereas for the intervals of the complement of JB(c) we can use the estimate in 3.3. 

On the other hand, if our assumption on the lower bound for lengths does not hold, then it follows from (5) that L(c[t] λ[2][)][ ≤][CB][−][1][≤][1] 2[ξ.] 

3.5 Now apply the previous argument to all elements of some finite µ-net ˆΓ ⊂ Γ for small µ > 0 to be determined later. We get a λ > 0 such that for each cˆ ∈ Γ either[ˆ] A(p1cˆ[t] λ[1][, g][t][1][)][ ≤][w][c][ˆ][(][t][1][)+][1] 2[ξ][or][ L][(ˆ][c][t] λ[2][)][ ≤] 2[1][ξ.][ Now for any curve][ c][ ∈][Γ] pick a curve cˆ ∈ Γ[ˆ] , µ-close to c, and apply the result of 2.4. It follows that if A(p1cˆ[t] λ[1][, g][t][1][)][ ≤][w][c][ˆ][(][t][1][) +][1] 2[ξ][and][µ][≤][C][−][1][ξ,][then][A][(][p][1][c][t] λ[1][, g][t][1][)][ ≤][w][c][(][t][1][) +][ ξ.][On] the other hand, if L(ˆc[t] λ[2][)][≤] 2[1][ξ,][then][we][can][conclude][that][L][(][c][t] λ[1][)][≤][ξ][provided] that µ > 0 is small enough in comparison with ξ and B[−][1] . Indeed, if L(c[t] λ[1][)][ > ξ,] then L(c[t] λ[)][>][3] 4[ξ][for][all][t][∈][[][t][2][, t][1][];][on][the][other][hand,][using][(5)][we][can][find][a] t ∈ [t2, t1], such that � k[2] ds ≤ CB for c[t] λ[; hence, applying 2.5, we get][ L][(ˆ][c][t] λ[)][ >][2] 3[ξ] for this t, which is incompatible with L(ˆc[t] λ[2][)][≤] 2[1][ξ.][The][proof][of][the][statement] 3.1 is complete. 

## References 

[A-G] S.Altschuler, M.Grayson Shortening space curves and flow through singularities. Jour. Diff. Geom. 35 (1992), 283-298. 

[B] S.Bando Real analyticity of solutions of Hamilton’s equation. Math. Zeit. 195 (1987), 93-97. 

[E-Hu] K.Ecker, G.Huisken Interior estimates for hypersurfaces moving by mean curvature. Invent. Math. 105 (1991), 547-569. 

[G-H] M.Gage, R.S.Hamilton The heat equation shrinking convex plane curves. Jour. Diff. Geom. 23 (1986), 69-96. 

[H] R.S.Hamilton Non-singular solutions of the Ricci flow on three-manifolds. Commun. Anal. Geom. 7 (1999), 695-729. 

[Hi] S.Hildebrandt Boundary behavior of minimal surfaces. Arch. Rat. Mech. Anal. 35 (1969), 47-82. 

[M] C.B.Morrey The problem of Plateau on a riemannian manifold. Ann. Math. 49 (1948), 807-851. 

[P] G.Perelman Ricci flow with surgery on three-manifolds. 

arXiv:math.DG/0303109 v1 

7 

