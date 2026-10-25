# **Universal optimality of the** _E_ 8 **and Leech lattices and interpolation formulas** 

By Henry Cohn, Abhinav Kumar, Stephen D. Miller, Danylo Radchenko, and Maryna Viazovska 

## **Abstract** 

We prove that the _E_ 8 root lattice and the Leech lattice are universally optimal among point configurations in Euclidean spaces of dimensions 8 and 24, respectively. In other words, they minimize energy for every potential function that is a completely monotonic function of squared distance (for example, inverse power laws or Gaussians), which is a strong form of robustness not previously known for any configuration in more than one dimension. This theorem implies their recently shown optimality as sphere packings, and broadly generalizes it to allow for long-range interactions. 

The proof uses sharp linear programming bounds for energy. To construct the optimal auxiliary functions used to attain these bounds, we prove a new interpolation theorem, which is of independent interest. It reconstructs a radial Schwartz function _f_ from the values and radial derivatives of _f_ and its Fourier transform _f_[�] at the radii ~~_√_~~ 2 _n_ for integers _n ≥_ 1 in R[8] and _n ≥_ 2 in R[24] . To prove this theorem, we construct an interpolation basis using integral transforms of quasimodular forms, generalizing Viazovska’s work on sphere packing and placing it in the context of a more conceptual theory. 

## **Contents** 

|1.|Introduction|2|
|---|---|---|
|2.|Preliminaries and background on modular forms|19|
|3.|Functional equations and the group algebra C[PSL2(Z)]|28|
|4.|Solutions of functional equations and modular form kernels|43|
|5.|Proof of the interpolation formula|63|



Miller’s research was supported by National Science Foundation grants CNS-1526333 and CNS-1815562, and Viazovska’s research was supported by Swiss National Science Foundation project 184927. The authors thank the Rutgers Office of Advanced Research Computing for their computational support and resources. 

> © 2022 by the authors. This paper may be reproduced, in its entirely, for noncommercial purposes. 

1 

2 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

6. Positivity of kernels and universal optimality 81 7. Generalizations and open questions 93 Acknowledgements 96 References 97 

## 1. **Introduction** 

What is the best way to arrange a discrete set of points in R _[d]_ ? Of course the answer depends on the objective: there are many different ways to measure the quality of a configuration for interpolation, quadrature, discretization, error correction, or other problems. A configuration that is optimal for one purpose will often be good for others, but usually not optimal for them as well. Those that optimize many different objectives simultaneously play a special role in mathematics. In this paper, we prove a broad optimality theorem for the _E_ 8 and Leech lattices, via a new interpolation formula for radial Schwartz functions. Our results help characterize the exceptional nature of these lattices. (See [22] and [18] for their definitions and basic properties.) 

1.1. _Potential energy minimization_ . One particularly fruitful family of objectives to optimize is energy under different potential functions. Given a _potential function p_ : (0 _, ∞_ ) _→_ R, we define the _potential energy_ of a finite subset _C_ of R _[d]_ to be 

**==> picture [75 x 35] intentionally omitted <==**

where _| · |_ is the Euclidean norm (note that we include each pair of points twice, which differs from the convention in physics). Our primary interest is in infinite sets _C_ , for which potential energy requires renormalization because the double sum often diverges. Define a _point configuration_ , or just _configuration_ , _C_ to be a nonempty, discrete, closed subset of R _[d]_ (i.e., every ball in R _[d]_ contains only finitely many points of _C_ ). We say _C_ has _density ρ_ if 

**==> picture [104 x 31] intentionally omitted <==**

where _Br[d]_[(0)][denotes][the][closed][ball][of][radius] _[r]_[about][0][in][R] _[d]_[.][For][such][a][set,] we can renormalize the energy by considering the average energy per particle, as follows. 

3 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_Definition_ 1.1. Let _p_ : (0 _, ∞_ ) _→_ R be any function. The _lower p-energy_ of a point configuration _C_ in R _[d]_ is 

**==> picture [238 x 40] intentionally omitted <==**

If the limit of the above quantity exists, and not just its limit inferior, then we call _Ep_ ( _C_ ) the _p-energy_ of _C_ (and say that its _p_ -energy exists). We allow the possibility that the energy may be _±∞_ . 

The simplest case is when the configuration is a _lattice_ Λ, i.e., the Z-span of a basis of R _[d]_ . In that case, it has density 

**==> picture [51 x 28] intentionally omitted <==**

and _p_ -energy 

**==> picture [67 x 27] intentionally omitted <==**

assuming this sum is absolutely convergent. More generally, a _periodic configuration_ is the union of finitely many orbits under the translation action of some lattice, i.e., the union of pairwise disjoint translates Λ + _vj_ of a lattice Λ, with 1 _≤ j ≤ N_ . Such a configuration has density 

**==> picture [51 x 28] intentionally omitted <==**

and _p_ -energy 

**==> picture [271 x 36] intentionally omitted <==**

again assuming absolute convergence. Many important configurations are periodic, but others are not, and we do not assume periodicity in our main theorems. 

Typically we take the potential function _p_ to be decreasing, and we envision the points of _C_ as particles subject to a repulsive force. Our framework is purely classical and does not incorporate quantum effects; thus, we should not think of the particles as atoms. However, classical models have other applications [5], such as describing mesoscale materials. Our goal is then to arrange these particles so as to minimize their _p_ -energy, subject to maintaining 

4 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

a fixed density.[1] More precisely, we compare with the lower _p_ -energies of other configurations: 

_Definition_ 1.2. Let _C_ be a point configuration in R _[d]_ with density _ρ_ , where _ρ >_ 0, and let _p_ : (0 _, ∞_ ) _→_ R be any function. We say that _C minimizes energy for p_ if its _p_ -energy _Ep_ ( _C_ ) exists and every configuration in R _[d]_ of density _ρ_ has lower _p_ -energy at least _Ep_ ( _C_ ). We also call _C_ a _ground state_ for _p_ . 

In certain contrived cases it is easy to determine the minimal energy. For example, if _p_ vanishes at the square roots of positive integers and is nonnegative elsewhere, then Z _[d]_ clearly minimizes _p_ -energy. However, rigorously determining ground states seems hopelessly difficult in general, because of the complexity of analyzing long-range interactions. This issue arises in physics and materials science as the _crystallization problem_ [3, 47]: how can we understand why particles so often arrange themselves periodically at low temperatures? Even the simplest mathematical models of crystallization are enormously subtle, and surprisingly little has been proved about them. 

Two important classes of potential functions are inverse power laws _r �→_ 1 _/r[s]_ with _s >_ 0 and Gaussians _r �→ e[−][αr]_[2] with _α >_ 0. Inverse power laws are special because they are homogeneous, which implies that their ground states are scale-free: if _C_ is a ground state in R _[d]_ with density 1, then _ρ[−]_[1] _[/d] C_ is a ground state with density _ρ_ . Gaussians lack this property, and the shape of their ground states may depend on density (see, for example, [16]). In applications, Gaussian potential functions are typically used to approximate effective potential functions for more complex materials. For example, for a dilute solution of polymer chains in an athermal solvent, Gaussians describe the effective interaction between the centers of mass of the polymers (see Sections 3.4 and 3.5 of [33]). Point particles with Gaussian interactions are known as the _Gaussian core model_ in physics [50]. 

Both inverse power laws and Gaussians arise naturally in number theory (see, for example, [36] and [44]). Given a lattice Λ in R _[d]_ , its _Epstein zeta_ 

> 1Fixing the density prevents the particles from minimizing energy by receding to infinity. If fixing the density seems unphysical, we could instead impose a chemical potential that penalizes decreasing the density of the configuration, to account for exchange with the external environment. That turns out to be equivalent, in the sense that one can achieve any desired density by choosing an appropriate chemical potential. Specifically, the chemical potential is a Lagrange multiplier that converts the density-constrained optimization problem to an unconstrained problem. This approach is called the _grand canonical ensemble_ , and it is typically set up for finite systems before taking a thermodynamic limit. See, for example, Section 1.2.1(c) and Theorem 3.4.6 in [41]. 

5 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_function_ is defined by 

**==> picture [97 x 31] intentionally omitted <==**

for Re( _s_ ) _> d/_ 2 (and by analytic continuation for all _s_ except for a pole at _s_ = _d/_ 2), and its _theta series_ is defined by 

**==> picture [93 x 26] intentionally omitted <==**

for Im( _z_ ) _>_ 0. Then the energy of Λ under _r �→_ 1 _/r[s]_ is _ζ_ Λ( _s/_ 2) when _s > d_ , while its energy under _r �→ e[−][αr]_[2] is ΘΛ( _iα/π_ ) _−_ 1. In other words, minimizing energy among lattices amounts to seeking extreme values for number-theoretic special functions. The restriction to lattices makes this problem much more tractable than the crystallization problem, but it remains difficult. The answer is known in certain special cases, such as sufficiently large _s_ when _d ≤_ 8 (see [42]), but the only cases in which the answer was previously known for all _s_ and _α_ were one or two dimensions [36]. 

Energy minimization also generalizes the sphere packing problem in R _[d]_ , in which we wish to maximize the minimal distance between neighboring particles while fixing the particle density. (Centering non-overlapping spheres at the particles then yields a densest sphere packing.) One simple way to see why is to pick a constant _r_ 0 and use the potential function 

**==> picture [123 x 34] intentionally omitted <==**

Then the _p_ -energy of a periodic configuration vanishes if and only if the configuration has minimal distance at least _r_ 0. More generally, we can use a steep potential function such as _r �→_ 1 _/r[s]_ with _s_ large (or, similarly, _r �→ e[−][αr]_[2] with _α_ large). As _s →∞_ , the contribution to energy from short distances becomes increasingly important, and in the limit minimizing energy requires maximizing the minimal distance. In many cases, the ground state will be slightly distorted at any finite _s_ , compared with the limit as _s →∞_ . For example, that seems to happen in five or seven dimensions [16]. However, the _E_ 6 root lattice in R[6] appears to minimize energy for all sufficiently large _s_ , provably among lattices [42] and perhaps among all configurations [16]. 

1.2. _Universal optimality_ . In contrast to the sphere packing problem, even one-dimensional energy minimization is not easy to analyze. Ventevogel and Nijboer [52] proved that the integer lattice Z in R minimizes energy for every completely monotonic function of squared distance, i.e., every function of the form _r �→ g_[�] _r_[2][�] with _g_ completely monotonic. Recall that a function _g_ : (0 _, ∞_ ) _→_ R is _completely monotonic_ if it is infinitely differentiable and satisfies the inequalities ( _−_ 1) _[k] g_[(] _[k]_[)] _≥_ 0 for all _k ≥_ 0. In other words, _g_ is 

6 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

nonnegative, weakly decreasing, convex, and so on. For example, inverse power laws are completely monotonic, as are decreasing exponential functions. By Bernstein’s theorem [48, Theorem 9.16], every completely monotonic function _g_ : (0 _, ∞_ ) _→_ R can be written as a convergent integral 

**==> picture [99 x 25] intentionally omitted <==**

for some measure _µ_ on [0 _, ∞_ ). Equivalently, the completely monotonic functions of squared distance are the cone spanned by the Gaussians and the constant function 1. For example, inverse power laws can be obtained via 

**==> picture [123 x 28] intentionally omitted <==**

with _s >_ 0. By contrast, Ventevogel and Nijboer showed that Z does not minimize energy for the potential function _r �→_ 1 _/_ (16 + _r_[4] ), which is not a completely monotonic function of squared distance. 

It follows from Bernstein’s theorem that if a periodic configuration is a ground state for every Gaussian, then the same is true for every completely monotonic function of squared distance (by monotone convergence, because the potential is an increasing limit of weighted sums of finitely many Gaussians). Following Cohn and Kumar [14], who gave a different proof of optimality in one dimension, we call such a configuration universally optimal: 

_Definition_ 1.3. Let _C_ be a point configuration in R _[d]_ with density _ρ_ , where _ρ >_ 0. We say _C_ is _universally optimal_ if it minimizes _p_ -energy whenever _p_ : (0 _, ∞_ ) _→_ R is a completely monotonic function of squared distance. 

Note that the role of density in this definition is purely bookkeeping. If _C_ is a universal optimum in R _[d]_ with density 1, then _ρ[−]_[1] _[/d] C_ is a universal optimum with density _ρ_ for any _ρ >_ 0, because the set of completely monotonic functions is invariant under rescaling the input variable. We can also reformulate universal optimality by fixing a Gaussian and varying the density: a periodic configuration _C_ in R _[d]_ with density 1 is universally optimal if and only if for every _ρ >_ 0, the configuration _ρ[−]_[1] _[/d] C_ is a ground state for _r �→ e[−][πr]_[2] . This perspective on the Gaussian core model is common in the physics literature, such as [50], because varying the density of particles governed by a fixed interaction is a common occurrence in physics, while changing how they interact is more exotic. 

It might seem more natural to use completely monotonic functions of distance, rather than squared distance, but squared distance turns out to be a better choice (for example, in allowing Gaussians). One can check that every completely monotonic function of distance is also a completely monotonic 

7 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

function of squared distance; equivalently, if _r �→ g_[�] _r_[2][�] is completely monotonic, then so is _g_ itself.[2] Thus, using squared distance strengthens the definition. 

When a configuration is universally optimal, it has an extraordinary degree of robustness: it remains optimal for a broad range of potential functions, rather than depending on the specific potential. Numerical studies of energy minimization indicate that universal optima are rare [16], and this special property highlights their importance across different fields. 

Before the present paper, no examples of universal optima in R _[d]_ with _d >_ 1 had been rigorously proved. In fact, for _d >_ 1 no proof was known of a ground state for any inverse power law or similarly natural repulsive potential function. The most noteworthy theorem we are aware of along these lines is a proof by Theil [51] of crystallization for certain Lennard-Jones-type potentials in R[2] . However, the potentials analyzed by Theil are attractive at long distances, and the proof makes essential use of this attraction. 

Despite the lack of proof, the _A_ 2 root lattice (i.e., the hexagonal lattice) is almost certainly universally optimal in R[2] . It is known to be universally optimal among lattices [36], and proving its universal optimality in full generality is an important open problem. 

The case of three dimensions is surprisingly tricky even to describe. For the potential function _r �→ e[−][πr]_[2] , the appropriately scaled face-centered cubic lattice is widely conjectured to be optimal among lattices of density _ρ_ as long as _ρ ≤_ 1, while the body-centered cubic lattice is conjectured to be optimal when _ρ ≥_ 1. At density 1, they have the same energy by Poisson summation, because they are dual to each other. However, one can sometimes lower the energy by moving beyond lattices: Stillinger [50] applied Maxwell’s double tangent construction to obtain a small neighborhood around density 1, namely (0 _._ 99899854 _. . . ,_ 1 _._ 00100312 _. . ._ ), in which phase coexistence between these lattices improves upon both of them by a small amount. Specifically, at density 1 phase coexistence lowers the energy by approximately 0 _._ 0004%, in a way that seemingly cannot be achieved exactly by any periodic configuration. Thus, the behavior of the Gaussian core model in three dimensions is more complex than one might expect from the case of lattices. Even guessing the ground states on the basis of simulations is far from straightforward, and proofs seem to be well beyond present-day mathematics. 

In contrast, we completely resolve the cases of eight and twenty-four dimensions, as conjectured in [14]: 

> 2That is, if _p_ is completely monotonic on (0 _, ∞_ ), then so is _r �→ p_[�] _r_ 1 _/_ 2[�] . More generally, if _p_ and _q[′]_ are both completely monotonic functions, then so is the composition _p ◦ q_ . The reason is that if one computes the _k_ -th derivative ( _p ◦ q_ )[(] _[k]_[)] , for example using Fa`a di Bruno’s formula, then each term has sign ( _−_ 1) _[k]_ , as desired. 

8 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

Theorem 1.4. _The E_ 8 _root lattice and the Leech lattice are universally optimal in_ R[8] _and_ R[24] , _respectively_ . _Furthermore_ , _they are unique among periodic configurations_ , _in the following sense_ . _Let C be E_ 8 _or the Leech lattice_ , _and let C[′] be any periodic configuration in the same dimension with the same density_ . _If there exists a completely monotonic function of squared distance p such that Ep_ ( _C[′]_ ) = _Ep_ ( _C_ ) _< ∞_ , _then C[′] is isometric to C_ . 

Of course, the uniqueness assertion cannot hold among all configurations, because removing a single particle changes neither the density nor the energy. Uniqueness also trivially fails when _p_ decays slowly enough that _Ep_ ( _C_ ) = _∞_ , because universal optimality then implies that _Ep_ ( _C[′]_ ) = _∞_ for every _C[′]_ . One could attempt to renormalize a divergent potential (analogously to the analytic continuation of the Epstein zeta function), but we will not address that possibility. See [26] and [44] for more information about renormalization. 

Even for lattices, Theorem 1.4 has numerous consequences, including extreme values of the theta and Epstein zeta functions. For another application, consider a flat torus _T_ = R _[d] /_ Λ, where Λ is a lattice in R _[d]_ . The _height_ of _T_ is a regularization of _−_ log det ∆ _T_ , where ∆ _T_ is the Laplacian on _T_ (see [6] or [44]). If _T_ has volume 1, then the height is a constant depending only on _d_ plus 

**==> picture [182 x 27] intentionally omitted <==**

by Theorem 2.3 in [6]. Thus, if Λ is universally optimal, then _T_ minimizes height among all flat _d_ -dimensional tori of fixed volume. The minimal height was previously known only when _d_ = 1 (trivial), _d_ = 2 (due to Osgood, Phillips, and Sarnak [39]), and _d_ = 3 (due to Sarnak and Str¨ombergsson [44]), to which we can now add _d_ = 8 and _d_ = 24, as conjectured in [44]: 

Corollary 1.5. _Let d be_ 8 _or_ 24, _and let_ Λ _d be E_ 8 _or the Leech lattice_ , _accordingly_ . _Among all lattices_ Λ _in_ R _[d] with determinant_ 1, _the minimum value of ζ_ Λ( _s_ ) _for each s ∈_ (0 _, ∞_ ) _\{d/_ 2 _} is achieved when_ Λ = Λ _d_ , _as is the minimum value of_ ΘΛ( _it_ ) _for each t >_ 0. _Furthermore_ , R _[d] /_ Λ _d has the smallest height among all d-dimensional flat tori of volume_ 1. _For each of these optimization problems_ , Λ _d is the unique optimal lattice with determinant_ 1, _up to isometry_ . 

Optimality and uniqueness for _ζ_ Λ( _s_ ) with _s > d/_ 2 and for ΘΛ( _it_ ) follow from Theorem 1.4, as does optimality for the height. To deal with 0 _< s < d/_ 2 and to prove uniqueness (as well as optimality) for the height, we can use the formula 

**==> picture [273 x 56] intentionally omitted <==**

9 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

(see, for example, equation (42) in [44]) to reduce to the case of Θ( _it_ ), because Λ _[∗]_[Λ] _[d]_[.][Note][also][that][Corollary][1.5][and][the][functional][equation][for][the] _d_[=] Epstein zeta function imply that _ζ_ Λ( _s_ ) is minimized at Λ = Λ _d_ when _s <_ 0 and _⌊s⌋_ is even, and maximized when _s <_ 0 and _⌊s⌋_ is odd. 

Although this corollary was not previously known, it is in principle more tractable than Theorem 1.4, because the lattice hypothesis reduces these assertions to optimization problems in a fixed, albeit large, number of variables. 

1.3. _Linear programming bounds_ . Our impetus for proving Theorem 1.4 was Viazovska’s solution of the sphere packing problem in eight dimensions [53], as well as our extension to twenty-four dimensions [15]. These papers proved conjectures of Cohn and Elkies [12] about the existence of certain special functions, which imply sphere packing optimality via linear programming bounds. The underlying analytic techniques are by no means limited to sphere packing, and they intrinsically take into account long-range interactions. In particular, by combining the approach of Cohn and Elkies with techniques originated by Yudin [56], Cohn and Kumar [14] extended this framework of linear programming bounds to potential energy minimization in Euclidean space. To prove Theorem 1.4, we prove Conjecture 9.4 in [14] for eight and twenty-four dimensions. (The case of two dimensions remains open.) As a corollary of our construction, we also obtain the values at the origin of the optimal auxiliary functions in these bounds, which agree with Conjecture 6.1 in [17]. 

Recall that linear programming bounds work as follows (see [9, 10] for further background). A _Schwartz function f_ : R _[d] →_ C is an infinitely differentiable function such that for all _c >_ 0, the function _f_ ( _x_ ) and all its partial derivatives of all orders decay as _O_[�] _|x|[−][c]_[�] as _|x| →∞_ . We normalize the Fourier transform by 

**==> picture [136 x 26] intentionally omitted <==**

where _⟨·, ·⟩_ denotes the standard inner product on R _[d]_ . Then linear programming bounds for energy amount to the following proposition: 

Proposition 1.6. _Let p_ : (0 _, ∞_ ) _→_ [0 _, ∞_ ) _be any function_ , _and suppose f_ : R _[d] →_ R _is a Schwartz function_ . _If f_ ( _x_ ) _≤ p_[�] _|x|_[�] _for all x ∈_ R _[d] \ {_ 0 _} and_ � _f_ ( _y_ ) _≥_ 0 _for all y ∈_ R _[d]_ , _then every point configuration in_ R _[d] with density ρ has lower p-energy at least ρf_[�] (0) _− f_ (0). 

In other words, we can certify a lower bound for _p_ -energy by exhibiting an auxiliary function _f_ satisfying specific inequalities. There is no reason to believe a sharp lower bound can necessarily be certified in this way. Indeed, in most cases the certifiable bounds seem to be strictly less than the true 

10 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

ground state energy, and the gap between them can be large when the potential function is steep. For example, for configurations of density 1 in R[3] under the Gaussian potential function _r �→ e[−][αr]_[2] , the best linear programming bound known (obtained by applying the constructions from [1] to potential energy) is roughly 3.59% less than the lowest energy known when _α_ = _π_ , and 15.4% less when _α_ = 2 _π_ . Nevertheless, this technique suffices to prove Theorem 1.4. 

Cohn and Kumar [14, Proposition 9.3] proved Proposition 1.6 for the special case of periodic configurations _C_ . Since the proof is short and motivates much of what we do in this paper, we include it here. The proof uses the Poisson summation formula 

**==> picture [210 x 31] intentionally omitted <==**

which holds when _f_ : R _[d] →_ C is a Schwartz function, _v ∈_ R _[d]_ , Λ is a lattice in R _[d]_ , and 

**==> picture [188 x 14] intentionally omitted <==**

## is its _dual lattice_ . 

_Proof of Proposition_ 1.6 _for periodic configurations_ . Because _C_ is periodic, we can write it as the disjoint union of Λ + _vj_ for 1 _≤ j ≤ N_ , where Λ is a lattice and _v_ 1 _, . . . , vN ∈_ R _[d]_ . Then the inequality between _f_ and _p_ and the formula (1.1) for energy yield the lower bound 

**==> picture [209 x 119] intentionally omitted <==**

(We can apply (1.1) because _p ≥_ 0: if the sum diverges, then _Ep_ ( _C_ ) = _∞_ anyway.) Applying Poisson summation to this lower bound and using the nonnegativity of _f_[�] and the equation _N_ = _ρ_ vol[�] R _[d] /_ Λ[�] then shows that 

as desired. 

**==> picture [315 x 78] intentionally omitted <==**

11 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

This proof works only for periodic configurations, but Proposition 1.6 makes no such assumption. The general case was proved by Cohn and de CourcyIreland in [11, Proposition 2.2]. 

Proposition 1.6 shows how to obtain a lower bound for _p_ -energy from an auxiliary function _f_ satisfying certain inequalities, but it says nothing about how to construct _f_ . Optimizing the choice of _f_ to maximize the resulting bound is an unsolved problem in general. Without loss of generality, we can assume that _f_ is a radial function (i.e., _f_ ( _x_ ) depends only on _|x|_ ), because all the constraints are invariant under rotation and we can therefore radially symmetrize _f_ by averaging all its rotations. We are faced with an optimization problem over functions of just one radial variable, but this problem too seems to be intractable in general. 

Fortunately, one can characterize when the bound is sharp for a periodic configuration. For simplicity, consider a lattice Λ. Examining the loss in the inequalities in the proof given above shows that _f_ proves a sharp bound for _Ep_ (Λ) if and only if both 

**==> picture [290 x 32] intentionally omitted <==**

Furthermore,� equality must hold to second order, because _f_ ( _x_ ) _≤ p_ ( _|x|_ ) and _f_ ( _y_ ) _≥_ 0 for all _x_ and _y_ . Equivalently, if _f_ is radial, then the radial derivatives of _f_ and _f_[�] satisfy 

**==> picture [294 x 33] intentionally omitted <==**

We will see that these conditions suffice to determine _f_ in 8 or 24 dimensions. 

1.4. _Interpolation_ . For the analogous problem of energy minimization in compact spaces studied in [14], conditions (1.2) and (1.3) make it simple to construct the optimal auxiliary functions for most of the universal optima that are known. The point configurations are finite sets, and thus we have only finitely many equality constraints for _f_ to achieve a sharp bound. To construct _f_ , one can simply take the lowest-degree polynomial that satisfies these constraints. It is far from obvious that this construction works, i.e., that _f_ satisfies the needed inequalities elsewhere, but at least describing this choice of _f_ is straightforward. The description amounts to polynomial interpolation (more precisely, Hermite interpolation, since one must interpolate both values and derivatives). 

In Euclidean space, describing the optimal auxiliary functions is far more subtle. It again amounts to an interpolation problem, this time for radial Schwartz functions. The interpolation points are known explicitly for R[8] and 

12 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

R[24] : the nonzero vectors in _E_ 8 have lengths _√_ 2 _n_ for integers _n ≥_ 1, and those in the Leech lattice have lengths _√_ 2 _n_ for _n ≥_ 2. What is required is to control the values and radial derivatives of _f_ and _f_[�] at these infinitely many points. However, simultaneously controlling _f_ and _f_[�] is not easy, and we quickly run up against uncertainty principles [13]. The feasibility of interpolation depends on the exact points at which we are interpolating, and we do not know how to resolve these questions in general. 

The fundamental mystery is how polynomial interpolation generalizes to infinite-dimensional function spaces. One important case that has been thoroughly analyzed is Shannon sampling, which amounts to interpolating the values of a band-limited function (i.e., an entire function of exponential type) at linearly spaced points; see [27] for an account of this theory. Shannon sampling suffices to prove that Z is universally optimal [14, p. 142], but it cannot handle any higher-dimensional cases. 

To construct the optimal auxiliary functions in R[8] and R[24] , we prove a new interpolation theorem for radial Schwartz functions. Let _S_ rad(R _[d]_ ) denote the set of radial Schwartz functions from R _[d]_ to C. For _f ∈S_ rad(R _[d]_ ), we abuse notation by applying _f_ directly to radial distances (i.e., if _r ∈_ [0 _, ∞_ ), then _f_ ( _r_ ) denotes the common value of _f_ ( _x_ ) when _|x|_ = _r_ ), and we let _f[′]_ denote the radial derivative. As above, _f_[�] denotes the _d_ -dimensional Fourier transform of _f_ , which is again a radial function, and _f_[�] _[′]_ denotes the radial derivative of _f_[�] . 

Theorem 1.7. _Let_ ( _d, n_ 0) _be_ (8 _,_ 1) _or_ (24 _,_ 2). _Then every f ∈S_ rad(R _[d]_ ) _is uniquely determined by the values f_[�] _[√]_ 2 _n_[�] , _f[′]_[�] _[√]_ 2 _n_[�] , _f_[�][�] _[√]_ 2 _n_[�] , _and f_[�] _[′]_[�] _[√]_ 2 _n_[�] _for integers n ≥ n_ 0. _Specifically_ , _there exists an interpolation basis an, bn,_ � _an,_[�] _bn ∈ S_ rad(R _[d]_ ) _for n ≥ n_ 0 _such that for every f ∈S_ rad(R _[d]_ ) _and x ∈_ R _[d]_ , 

**==> picture [308 x 69] intentionally omitted <==**

_where these series converge absolutely_ . 

One could likely weaken the decay and smoothness conditions on _f_ , along the lines of Proposition 4 in [40], but determining the best possible conditions seems 

Theorem 1.7 tells us that in R[8] or R[24] , the optimal auxiliary function _f_ for a potential function _p_ is uniquely determined by the necessary conditions (1.2) and (1.3), assuming it is a Schwartz function. Specifically, _f_ satisfies the 

13 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

conditions 

**==> picture [252 x 35] intentionally omitted <==**

for _n ≥ n_ 0, and (1.4) then gives a formula for _f_ in terms of the interpolation basis, which we will explicitly construct as part of the proof of Theorem 1.7. The same is also true for the auxiliary functions for sphere packing constructed in [53] and [15]: 

Corollary 1.8. _In_ R[8] _and_ R[24] , _the optimal auxiliary functions for the linear programming bounds for sphere packing or Gaussian potential energy minimization are unique among radial Schwartz functions_ . 

Theorem 1.7 was conjectured by Viazovska as part of the strategy for her solution of the sphere packing problem in R[8] . Note that the interpolation formula is not at all obvious, or even particularly plausible. The lack of plausibility accounts for why it had not previously been conjectured, despite the analogy with energy minimization in compact spaces. 

The proof of the interpolation formula develops the techniques introduced by Viazovska in [53] into a broader theory. Radchenko and Viazovska took a significant step in this direction by proving an interpolation formula for single roots in one dimension [40], but extending it to double roots introduces further 

Theorem 1.7 extends naturally to characterize exactly which sequences can occur as _f_[�] _[√]_ 2 _n_[�] , _f[′]_[�] _[√]_ 2 _n_[�] , _f_[�][�] _[√]_ 2 _n_[�] , and _f_[�] _[′]_[�] _[√]_ 2 _n_[�] for _n ≥ n_ 0, with _f_ a radial Schwartz function. The only restriction on these sequences is on their decay rate. To state the result precisely, let _S_ (N) be the space of rapidly decreasing sequences of complex numbers. In other words, ( _xn_ ) _n≥_ 1 _∈S_ (N) if and only if lim _n→∞ n[k] xn_ = 0 for all natural numbers _k_ . 

Theorem 1.9. _Let_ ( _d, n_ 0) _be_ (8 _,_ 1) _or_ (24 _,_ 2). _Then the map sending f ∈S_ rad(R _[d]_ ) _to_ 

**==> picture [311 x 18] intentionally omitted <==**

_is an isomorphism from S_ rad(R _[d]_ ) _to S_ (N)[4] , _whose inverse is given by_ (1.4). _In other words_ , _the inverse isomorphism maps_ 

**==> picture [201 x 18] intentionally omitted <==**

_to the function_ 

**==> picture [235 x 32] intentionally omitted <==**

14 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

One consequence of this theorem is that there are no systematic linear relations between the values _f_[�] _[√]_ 2 _n_[�] , _f[′]_[�] _[√]_ 2 _n_[�] , _f_[�][�] _[√]_ 2 _n_[�] , and _f_[�] _[′]_[�] _[√]_ 2 _n_[�] for _n ≥ n_ 0 (i.e., relations that hold for all _f ∈S_ rad(R _[d]_ )). By contrast, Poisson summation over _E_ 8 or the Leech lattice gives such a relation between _f_[�] _[√]_ 2 _n_[�] and _f_[�][�] _[√]_ 2 _n_[�] for _n ≥_ 0. 

Another consequence is that the values and derivatives of the interpolation basis functions and their Fourier transforms at the interpolation points are all 0 except for a single 1, which cycles through all these possibilities. It follows from the inverse isomorphism in Theorem 1.9 that in terms of the Kronecker delta, 

**==> picture [357 x 78] intentionally omitted <==**

for integers _m, n ≥ n_ 0. (By contrast, Theorem 1.7 allows the possibility that our interpolation basis could be redundant.) These equations uniquely determine the functions _an_ , _bn_ , � _an_ , and[�] _bn_ , by the interpolation theorem itself. � Furthermore, it follows that _an_ = � _an_ and[�] _bn_ =[�] _bn_ . 

� The function _b_ 1 is characterized by _b_ 1� _√_ 2 _n_[�] = 0,[�] _b_ 1� _√_ 2 _n_[�] = 0, and _b_ 1 _[′]_[�] _[√]_ 2 _n_[�] = 0 for _n ≥ n_ 0, while _b_ 1 _[′]_[�] _[√]_ 2 _n_[�] = 0 for _n > n_ 0 and _b_ 1 _[′]_[�] _[√]_ 2 _n_ 0� = 1. Up to a constant factor, these equations are the same conditions satisfied by the sphere packing auxiliary functions constructed in [53] for _d_ = 8 and [15] for _d_ = 24. Thus the constructions in those papers are subsumed as a special case of the interpolation basis. 

The interpolation theorem amounts to constructing certain radial analogues of Fourier quasicrystals. Define a _radial Fourier quasicrystal_ to be a radial tempered distribution _T_ on R _[d]_ such that both _T_ and _T_[�] are supported on discrete sets of radii, where _T_[�] is characterized as usual by 

**==> picture [168 x 25] intentionally omitted <==**

for _f ∈S_ rad(R _[d]_ ). To reformulate the interpolation theorem in these terms, let _δr_ denote a spherical delta function with mass 1 on the sphere of radius _r_ about the origin, or equivalently let 

**==> picture [114 x 25] intentionally omitted <==**

15 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

for _f ∈S_ rad(R _[d]_ ), and define _µr_ by 

**==> picture [118 x 26] intentionally omitted <==**

for _f ∈S_ rad(R _[d]_ ). (Note that _µr_ is also supported on the sphere of radius _r_ about the origin.) If we set 

**==> picture [218 x 32] intentionally omitted <==**

then 

**==> picture [196 x 32] intentionally omitted <==**

by Theorem 1.7. Thus, _Tx_ is a radial Fourier quasicrystal. 

Dyson [21] highlighted the importance of classifying Fourier quasicrystals in R[1] , and radial Fourier quasicrystals are a natural generalization of this problem. In the non-radial case, Fourier quasicrystals satisfying certain positivity and uniformity hypotheses can be completely described using Poisson summation [32], but even a conjectural classification remains elusive in general. 

1.5. _Proof techniques_ . In light of Theorem 1.7 and its interpolation basis, we can write down the only possible auxiliary function _f_ that could prove a sharp bound for _E_ 8 or the Leech lattice under a potential _p_ (with _d_ = 8 or 24, accordingly), at least among radial Schwartz functions: 

**==> picture [301 x 32] intentionally omitted <==**

The proof of Theorem 1.4 then amounts to checking that _f_ ( _x_ ) _≤ p_[�] _|x|_[�] for all _x ∈_ R _[d] \ {_ 0 _}_ and _f_[�] ( _y_ ) _≥_ 0 for all _y ∈_ R _[d]_ . (Once we prove these inequalities, the necessary conditions for a sharp bound become sufficient as well.) As noted above, it suffices to prove the theorem when _p_ is a Gaussian, i.e., _p_ ( _r_ ) = _e[−][αr]_[2] for some constant _α >_ 0. 

Thus, our primary technical contribution is to construct the interpolation basis. To do so, we analyze the generating functions 

**==> picture [317 x 26] intentionally omitted <==**

and 

**==> picture [321 x 29] intentionally omitted <==**

where _x ∈_ R _[d]_ and _τ_ is in the upper half-plane H = _{z ∈_ C : Im( _z_ ) _>_ 0 _}_ . These generating functions determine the basis, as we show in (3.6) and (3.7), and in 

16 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

Section 5.4 we prove integral formulas for the basis functions, which generalize the formulas for _b_ 1 from the sphere packing papers [53, 15]. 

One motivation for the seemingly extraneous factors of 2 _πiτ √_ 2 _n_ in these generating functions is that they match (1.5) with _τ_ = _iα/π_ and _p_ ( _r_ ) = _e[−][αr]_[2] = _e[πiτr]_[2] , because 

**==> picture [272 x 15] intentionally omitted <==**

In other words, the auxiliary function _f_ from (1.5) for this Gaussian potential function is given by _f_ ( _x_ ) = _F_ ( _τ, x_ ) = _F_ ( _iα/π, x_ ). 

We can write the interpolation formula for a complex Gaussian _x �→ e[πiτ][|][x][|]_[2] in terms of _F_ and _F_[‹] . Specifically, the Fourier transform of _x �→ e[πiτ][|][x][|]_[2] as a function on R _[d]_ is _x �→_ ( _i/τ_ ) _[d/]_[2] _e[πi]_[(] _[−]_[1] _[/τ]_[)] _[|][x][|]_[2] , and hence the interpolation formula (1.4) for _x �→ e[πiτ][|][x][|]_[2] amounts to the identity 

**==> picture [280 x 16] intentionally omitted <==**

In Section 3.1, we will show using a density argument in _S_ rad(R _[d]_ ) that it suffices to prove the interpolation theorem for complex Gaussians of the form _x �→ e[πiτ][|][x][|]_[2] with _τ ∈_ H. Thus, constructing the interpolation basis amounts to solving the functional equation (1.8) using functions _F_ and _F_[‹] with expansions of the form (1.6) and (1.7). 

These expansions for _F_ and _F_[‹] are not quite Fourier expansions in _τ_ , because they contain terms proportional to _τe_[2] _[πiτn]_ . In particular, they are not periodic in _τ_ , but they are annihilated by the second-order difference operator. In other words, 

**==> picture [282 x 12] intentionally omitted <==**

and 

**==> picture [284 x 16] intentionally omitted <==**

Subject to suitable smoothness and growth conditions, proving the interpolation theorem amounts to constructing functions _F_ and _F_[‹] satisfying the functional equations (1.8), (1.9), and (1.10), as we will show in Theorem 3.1. 

To solve these functional equations, we use Laplace transforms of quasimodular forms. This approach was introduced by Viazovska in her solution of the sphere packing problem in eight dimensions [53], and we make heavy use of her techniques. In [53], only modular forms of level at most 2 and the quasimodular form _E_ 2 were needed. However, these functions turn out to be insufficient to construct our interpolation basis, and we must augment them with a logarithm of the Hauptmodul _λ_ for Γ(2). Using this enlarged set of functions, we can describe _F_ and _F_[‹] explicitly. The proof of the interpolation theorem then amounts to verifying analyticity, growth bounds, and functional equations for our formulas. 

17 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Once we have obtained these formulas, only one step remains in the proof of Theorem 1.4. Let _p_ be a Gaussian potential function, and define the auxiliary function _f_ by (1.5). To complete the proof of Theorem 1.4, we must show that _f_ ( _x_ ) _≤ p_[�] _|x|_[�] for all _x ∈_ R _[d] \{_ 0 _}_ and _f_[�] ( _y_ ) _≥_ 0 for all _y ∈_ R _[d]_ . These inequalities look rather different, but we will see that they are actually equivalent to each other, thanks to a duality transformation introduced in Section 6 of [17]. We show in Section 6.1 that the underlying inequality (Proposition 6.1) follows from the positivity of the kernel in the Laplace transform, as well as a truncated version of the kernel when _d_ = 24. Unfortunately we have no conceptual proof of this positivity, but we are able to prove it by combining various analytic methods, including interval arithmetic computations. This inequality then completes the proof of universal optimality. 

1.6. _Origins of the argument_ . The way we present the proof in this paper differs substantially from how we initially arrived at the ideas. Before we turn to the body of the paper, we will briefly outline our original approach here, to show how it is rooted in the papers [53] and [15]. 

We began with the Ansatz that there were basis functions _an_ , _bn_ , � _an_ , and[�] _bn_ for which Theorems 1.7 and 1.9 held. We then tried to construct these functions using the techniques of [53] and [15], by splitting them into eigenfunctions for the Fourier transform and constructing each eigenfunction as an integral transform _T_ ( _ϕ_ ) of a corresponding function _ϕ_ . Specifically, 

**==> picture [220 x 26] intentionally omitted <==**

for sufficiently large _|x|_ , and we extend it to small _|x|_ by analytic continuation. To ensure that _T_ ( _ϕ_ ) is an eigenfunction of the Fourier transform, the kernel _ϕ_ must satisfy certain quasimodularity hypotheses. Obtaining eigenfunctions with the desired behavior at the radii _√_ 2 _m_ amounts to controlling the asymptotic behavior of _ϕ_ ( _it_ ) as _t →∞_ up to an additive _o_ (1) term (i.e., specifying the non-decaying terms in its _q_ -expansion). 

In each case we examined with eigenvalue +1, we could construct a suitable kernel _ϕ_ by using modular forms for SL2(Z) and the quasimodular form _E_ 2, just as in [53] and [15]. However, we were unable to construct the _−_ 1 eigenfunctions using only modular forms of level 2, as we had hoped based on the earlier papers. These modular forms sufficed to solve the sphere packing problem in dimensions 8 and 24, but there were simply not enough of them to construct the putative interpolation basis. Instead, we found a natural generalization of the proof technique that would require a special function satisfying certain transformation laws, which we will state as (2.17) below. This function would play a role analogous to that of _E_ 2. 

18 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

We managed to obtain such a function as an integral, after which we recognized it as a logarithm _L_ of the Hauptmodul _λ_ . Using this expanded set of functions, we seemed to be able to obtain any given interpolation basis function we wanted (by constructing both the +1 and the _−_ 1 eigenfunction components), but the kernel _ϕ_ grew more complicated as the index _n_ of the basis function increased, and the general pattern remained unclear. Ad hoc constructions of individual basis functions did not supply enough information for us to understand the basis as a whole. 

� To try to clarify the pattern, we sought generating functions _K_ ( _τ, z_ ) and _K_ ( _τ, z_ ) along the lines of (1.6) and (1.7) for the kernels, rather than the interpolation basis functions. For example, 

**==> picture [270 x 26] intentionally omitted <==**

where the kernels _ϕn_ and _ψn_ satisfy _T_ ( _ϕn_ ) = _an_ and _T_ ( _ψn_ ) = _bn_ . Duke and Jenkins [20] had analyzed generating functions for a similar but simpler scenario, and we adapted their techniques. We guessed by analogy with their work that our generating functions would have denominator ∆( _τ_ )∆( _z_ )[2] ( _j_ ( _τ_ ) _− j_ ( _z_ )) and numerators given by linear combinations of 1, _E_ 2, and _L_ with modular forms of certain weights in _τ_ and _z_ as coefficients. In other words, the numerators could be parametrized by finitely many undetermined coefficients. We then solved for the numerators by computing enough kernels to determine them uniquely. Once we had arrived at explicit formulas for the generating functions, we proved using techniques inspired by [20] that the formulas were correct, i.e., that the resulting interpolation basis functions had the desired values and radial derivatives at the radii _√_ 2 _m_ . 

These generating functions provided a construction of the interpolation basis, but we still did not know that this basis sufficed to reconstruct every radial Schwartz function. To analyze the basis further, we had to deal with analytic difficulties. For example, one might naively hope to obtain the interpolation basis generating function _F_ ( _τ, x_ ) from the kernel generating function _K_ ( _τ, z_ ) when _|x|_ is sufficiently large via 

**==> picture [230 x 27] intentionally omitted <==**

by interchanging the integral transform with the sum in the generating function. However, the integral and sum cannot be interchanged, and this formula is incorrect. Instead, the right side needs an extra _e[πiτ][|][x][|]_[2] term. These sorts of analytic issues arise frequently in the study of _F_ and _K_ , because _z �→K_ ( _τ, z_ ) has poles at many of the points in the SL2(Z)-orbit of _τ_ (where the _j_ ( _τ_ ) _− j_ ( _z_ ) factor in the denominator vanishes). Understanding these poles and their residues turns out to be crucial for our proof of the interpolation theorem. 

19 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

As we developed this theory further, our focus shifted to the generating functions _F_ and _F_[‹] and their functional equations, and our original derivation of the kernel generating functions was no longer needed. In the present paper, the kernel generating functions are analyzed differently in Section 4, and it is only after completing the proof of the interpolation theorem that we show they fulfill their original purpose in Section 5.4. Instead of starting with the kernel generating function, we begin instead by analyzing the functional equations for _F_ and _F_[‹] , before relating them to kernels constructed using modular forms. 

1.7. _Organization of the paper_ . We begin by collecting background information about modular forms, elliptic integrals, and radial Schwartz functions in Section 2. Sections 3 and 4 are the heart of the paper. Section 3 shows how to reduce the interpolation theorem to the existence of generating functions with certain properties, and Section 4 describes the generating functions explicitly as integral transforms of kernels obtained by carefully analyzing an action of PSL2(Z). It is not obvious that this construction has all the necessary properties, and Section 5 completes the proof of the interpolation theorem by verifying analytic continuation and growth bounds. Proving universal optimality requires additional inequalities, which are established in Section 6. Finally, we discuss generalizations and open problems in Section 7. 

## 2. **Preliminaries and background on modular forms** 

Much of the machinery of our proof rests on properties of classical modular forms, in particular their growth rates and transformation laws. This section summarizes those features which are used later in the paper, as well as background about elliptic integrals and radial Schwartz functions. For more information about modular forms, see [8, 28, 46, 57]. 

2.1. _Modular and quasimodular forms_ . Let H denote the complex upper half-plane _{z ∈_ C : Im( _z_ ) _>_ 0 _}_ . The group SL2(R) acts on H by fractional linear transformations 

**==> picture [102 x 31] intentionally omitted <==**

For any integer _k_ and _γ_ =[�] _[a] c d[b]_ � _∈_ SL2(R), define the slash operator on functions _f_ : H _→_ C by the rule[3] 

**==> picture [270 x 25] intentionally omitted <==**

> 3 When necessary, we will abuse notation by using a superscript on the slash notation 

> _[−]_[1] to disambiguate which variable it applies to. For example, we write _f_ ( _τ, z_ ) _|_ 2 _[z]_[(][ 0] 1 0[)][or] ( _f |_ 2 _[z]_[(][ 0] 1 _[−]_ 0[1][))(] _[τ, z]_[)][for] _[z][−]_[2] _[f]_[(] _[τ,][ −]_[1] _[/z]_[).] 

20 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

We define the _factor of automorphy j_ ( _γ, z_ ) by 

**==> picture [225 x 12] intentionally omitted <==**

note that it satisfies the identity _j_ ( _γ_ 1 _γ_ 2 _, z_ ) = _j_ ( _γ_ 1 _, γ_ 2 _z_ ) _j_ ( _γ_ 2 _, z_ ), which implies that _f |k_ ( _γ_ 1 _γ_ 2) = ( _f |kγ_ 1) _|kγ_ 2. 

Let Γ be a discrete subgroup of SL2(R) such that the quotient Γ _\_ H has finite volume. Recall that a holomorphic _modular form_ of weight _k_ for Γ is a holomorphic function _f_ : H _→_ C such that _f |kγ_ = _f_ for all _γ ∈_ Γ, and that furthermore satisfies a polynomial boundedness condition at each cusp (see [8, 28, 46] for details). The space of holomorphic modular forms of weight _k_ for Γ will be denoted _Mk_ (Γ). It contains the subspace _Sk_ (Γ) of weight _k cusp forms_ for Γ; these are the modular forms that vanish at all the cusps of Γ _\_ H. On the other hand, we may relax the definition to allow modular functions that are holomorphic on H but merely meromorphic at the cusps (equivalently, they satisfy an exponential growth bound near the cusps). This defines the space _M_[!] _k_[(Γ)][of] _[weakly][holomorphic]_[modular][forms,][which][is][infinite-dimensional] whenever Γ has a cusp. 

When Γ is a congruence subgroup of SL2(Z), i.e., one that contains 

**==> picture [234 x 31] intentionally omitted <==**

for some _N_ , the boundedness condition defining _Mk_ (Γ) is simply that _|_ ( _f |kγ_ )( _z_ ) _|_ is bounded as Im( _z_ ) _→∞_ , for every _γ ∈_ SL2(Z). Similarly, _Sk_ (Γ) is defined by the condition that ( _f |kγ_ )( _z_ ) _→_ 0 as Im( _z_ ) _→∞_ , while _M_[!] _k_[(Γ)][is][defined] by the condition that _|_ ( _f |kγ_ )( _z_ ) _|_ is bounded above by a polynomial in _e_[Im(] _[z]_[)] . Since SL2(Z) is generated by 

**==> picture [274 x 30] intentionally omitted <==**

we will often indicate the action of SL2(Z) on a modular form for a congruence subgroup by giving the action of the slash operators corresponding to _S_ and _T_ . 

The element _−I ∈_ SL2(R) acts trivially on H, and thus the action of SL2(R) descends to an action of PSL2(R) = SL2(R) _/{±I}_ . We write Γ to denote the image of a subgroup Γ of SL2(R) in PSL2(R). The group PSL2(Z) = SL2(Z) has an elegant presentation in terms of the generators _S_ and _T_ , namely PSL2(Z) = _⟨S, T | S_[2] = ( _ST_ )[3] = _I⟩_ , and its subgroup Γ(2) of index 6 is freely generated by _T_[2] and _ST_[2] _S_ (with cusps 0, 1, and _∞_ ). 

We next describe the structure of the graded rings 

**==> picture [98 x 25] intentionally omitted <==**

21 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

and 

**==> picture [96 x 25] intentionally omitted <==**

for the cases of interest in this paper, which are the congruence subgroups Γ = Γ( _N_ ) for _N_ = 1 _,_ 2. In these cases, the weight _k_ of any nonzero modular form is necessarily even because _−I ∈_ Γ. 

2.1.1. _Modular forms for_ Γ(1) = SL2(Z). Here all modular forms can be described in terms of the Eisenstein series 

**==> picture [173 x 78] intentionally omitted <==**

for even integers _k ≥_ 4, where _Bk_ is the _k_ -th Bernoulli number and _σℓ_ ( _n_ ) = � _d|n[d][ℓ]_[is][the] _[ℓ]_[-th][power][divisor][sum][function.][The][ring] _[M]_[(][SL][2][(][Z][))][is][the][free] polynomial ring over C with generators 

**==> picture [162 x 68] intentionally omitted <==**

where we use the customary shorthand _q_ = _e_[2] _[πiz]_ . In particular, 

**==> picture [360 x 31] intentionally omitted <==**

for even integers _k ≥_ 0, and the identities _E_ 8 = _E_ 4[2][,] _[E]_[10][=] _[E]_[4] _[E]_[6][and] _[E]_[14][=] _E_ 4[2] _[E]_[6][hold][because][the][modular][forms][of][weight][8,][10,][or][14][form][a][one-] dimensional space. Let 

**==> picture [202 x 31] intentionally omitted <==**

denote Ramanujan’s cusp form of weight 12. The product formula shows that ∆does not vanish on H and satisfies the decay estimate 

**==> picture [107 x 15] intentionally omitted <==**

for _y ≥_ 1, uniformly in _x ∈_ R. In particular, ∆ _[−]_[1] is a weakly holomorphic modular form for SL2(Z). Furthermore, since ∆vanishes to first order at the unique cusp of SL2(Z), we can use it to cancel the pole of any form 

22 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

_f ∈M_[!] (SL2(Z)): if _f_ has weight _k_ and a pole of order _r_ at the cusp, then ∆ _[r] f ∈Mk_ +12 _r_ (SL2(Z)). It follows that 

**==> picture [146 x 14] intentionally omitted <==**

For example, the modular _j_ -invariant defined by 

**==> picture [323 x 28] intentionally omitted <==**

is in _M_[!] 0[(][SL][2][(][Z][)),][and its derivative,][which is in] _[ M]_[!] 2[(][SL][2][(][Z][)),][can be expressed] as 

**==> picture [261 x 27] intentionally omitted <==**

since both sides share the same leading asymptotics as Im( _z_ ) _→∞_ and _j[′]_ ∆ lies in the one-dimensional space _M_ 14(SL2(Z)). 

An important role in this paper (as well as in [53, 15]) is played by the _quasimodular_ form 

**==> picture [283 x 31] intentionally omitted <==**

which just barely fails to be modular: 

**==> picture [325 x 24] intentionally omitted <==**

General quasimodular forms for congruence subgroups are polynomials in _E_ 2 with modular form coefficients; they may also be obtained by differentiating modular forms. More precisely, a holomorphic function _f_ : H _→_ C is a quasimodular form for Γ( _N_ ) of weight _k_ and depth at most _p_ if it is an element of[�] _[p]_[In][other][words,][depth] _[p]_[corresponds][to][a][degree] _[p] j_ =0 _[E]_ 2 _[j][M][k][−]_[2] _[j]_[(Γ(] _[N]_[)).] polynomial in _E_ 2 or to taking the _p_ -th derivative of a modular form (see [7], [30], and [57, Prop. 20]).[4] 

## 2.1.2. _Modular forms for_ Γ(2). Recall the _Jacobi theta functions_ 

**==> picture [190 x 90] intentionally omitted <==**

> 4For a more intrinsic definition of quasimodular form, which applies to non-congruence subgroups of SL2(R) as well, see [57, Section 5.3]. 

23 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

(with their historical numbering), which arise in the classical theory of theta functions. We define 

**==> picture [240 x 51] intentionally omitted <==**

These functions are modular forms of weight 2 for Γ(2), they satisfy the _Jacobi identity_ 

**==> picture [216 x 12] intentionally omitted <==**

and _M_ (Γ(2)) is the polynomial ring generated by _V_ and _W_ . As was the case for Γ = Γ(1), multiplication by powers of ∆removes singularities at cusps while increasing the weight. Thus any element of _M_[!] (Γ(2)) is again the quotient of an element of _M_ (Γ(2)) by some power of ∆, with the behavior at cusps determined by the numerator and the power of ∆. (In fact, _M_[!] (Γ) = _M_ (Γ)[∆ _[−]_[1] ] for any congruence subgroup Γ, because ∆is in _M_ (Γ) and vanishes at all cusps.) 

The modular forms _U_ , _V_ , and _W_ transform under SL2(Z) as follows: 

**==> picture [286 x 29] intentionally omitted <==**

These formulas specify how modular forms for Γ(2) transform under the larger group SL2(Z). Conversely, every modular form for SL2(Z) is a modular form for Γ(2) and thus can be written in terms of _U_ , _V_ , and _W_ . For example, 

**==> picture [283 x 76] intentionally omitted <==**

It will also be convenient to use the holomorphic square root of ∆defined by 

**==> picture [78 x 24] intentionally omitted <==**

which is a modular form of weight 6 for Γ(2). 

Eichler and Zagier [24, Remark after Theorem 8.4] showed as part of a general result that the algebra _M_ (Γ(2)) is a six-dimensional free module over _M_ 1 := _M_ (Γ(1)). Their proof shows that 

(2.13) _M_ (Γ(2)) = _M_ 1 _⊕ U M_ 1 _⊕ V M_ 1 _⊕ U_[2] _M_ 1 _⊕ V_[2] _M_ 1 _⊕ UV W M_ 1 _,_ 

with the only subtlety being to show that the modular form _UV W_ of weight six does not lie in the direct sum of the first five factors. For comparison, _UV_ lies in _M_ 1 _⊕U_[2] _M_ 1 _⊕V_[2] _M_ 1, because _UV_ = _U_[2] + _V_[2] _−E_ 4 by (2.10) and (2.12). As _M_ 1 

24 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

is itself the free polynomial ring in _U_[2] + _V_[2] + _W_[2] and ( _U_ + _V_ )( _U_ + _W_ )( _W − V_ ), the decomposition (2.13) can also be deduced from the theory of symmetric polynomials. This decomposition will be used in Section 4.2 in the solution of some functional equations. 

2.1.3. _The modular function λ and its logarithm_ . The modular function _λ_ = _V/U_ mapping H to C _\ {_ 0 _,_ 1 _}_ is a Hauptmodul for the modular curve _X_ (2) = Γ(2) _\_ (H _∪_ P[1] (Q)) (that is, a generator of its function field over C). For example, it is related to the Hauptmodul _j_ for Γ(1) from (2.5) by 

**==> picture [106 x 27] intentionally omitted <==**

The function _λ_ takes the values 0, 1, and _∞_ at the cusps _∞_ , 0, and _−_ 1, respectively, and its restriction _λ_ ( _it_ ) to the positive imaginary axis decreases from 1 to 0 as _t_ increases from 0 to _∞_ . If we let 

**==> picture [286 x 14] intentionally omitted <==**

then these functions also satisfy the properties 

**==> picture [337 x 27] intentionally omitted <==**

for _z ∈_ H. 

The nonvanishing of _λ_ and _λS_ on H allows us to define 

**==> picture [262 x 27] intentionally omitted <==**

where the contours are chosen to approach the singularities 0 or _∞_ on vertical lines. These functions satisfy 

**==> picture [298 x 11] intentionally omitted <==**

for _t >_ 0, and as such are holomorphic functions for which _e[L]_ = _λ_ and _e[L][S]_ = _λS_ ; however, they are not in general the principal branches of the logarithms of _λ_ or _λS_ . We note the asymptotics 

**==> picture [291 x 45] intentionally omitted <==**

as _q →_ 0, where _q[n/]_[2] = _e_[2] _[πinz/]_[2] . 

The functions _L_ and _LS_ have the transformation properties 

**==> picture [279 x 29] intentionally omitted <==**

25 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Indeed, the last pair of assertions follows directly from the definitions and holomorphy. The first two assertions, which read 

**==> picture [282 x 12] intentionally omitted <==**

are proved by showing that the derivatives of both sides are equal (using the derivatives of the identities in (2.15)) and by comparing the asymptotics (2.16) to determine the constant of integration. 

2.2. _Elliptic integrals_ . We normalize the _complete elliptic integral of the first kind_ by 

**==> picture [139 x 31] intentionally omitted <==**

and _of the second kind_ by 

**==> picture [152 x 29] intentionally omitted <==**

Note that many references, such as [38, Chapter 19], define _K_ and _E_ in terms of the elliptic modulus _k_ , so that the complete elliptic integrals are what we call _k �→ K_ ( _k_[2] ) and _k �→ E_ ( _k_[2] ). Our normalization is less principled from the perspective of elliptic function theory, but it has the advantage of simplifying various expressions that occur later in our paper. 

These elliptic integrals satisfy a plethora of beautiful identities, a few of which we list below. First, _E_ and _K_ are related by 

**==> picture [260 x 27] intentionally omitted <==**

(Here, _K[′]_ denotes the derivative of _K_ . In the elliptic function literature, _K[′]_ is often used instead to denote the elliptic integral with respect to the complementary modulus _k[′]_ = _√_ 1 _− k_[2] .) Legendre proved the identity 

**==> picture [273 x 21] intentionally omitted <==**

(see [35, pp. 68–69]). The two identities above can be combined to obtain 

**==> picture [307 x 23] intentionally omitted <==**

In other words, the Wronskian of _K_ and _m �→ K_ (1 _− m_ ) has a simple form. 

Elliptic integrals are also related to the modular forms of Section 2.1 via classical identities dating back to Jacobi. For _z ∈_ H on the imaginary axis, the key identity is the inversion formula 

**==> picture [110 x 13] intentionally omitted <==**

26 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

(see [54, §21.61 and §22.301] or [45, Theorem 5.8]). It follows that for such _z_ , 

**==> picture [108 x 14] intentionally omitted <==**

**==> picture [267 x 32] intentionally omitted <==**

because _U_ = Θ[4] 3[,] _[λ]_[=] _[V/U]_[,][and] _[U]_[=] _[V]_[+] _[ W]_[.][Using][(2.14)][and][Jacobi’s] transformation law 

**==> picture [116 x 14] intentionally omitted <==**

(which follows immediately from Poisson summation), we obtain 

**==> picture [234 x 26] intentionally omitted <==**

Differentiation combined with (2.19) yields the identity 

**==> picture [180 x 14] intentionally omitted <==**

Finally, we can use (2.7), (2.12), (2.18), and (2.20) to write 

**==> picture [332 x 21] intentionally omitted <==**

In Section 6 we will use equations (2.12), (2.20), (2.21), and (2.22) to write the restriction of elements of _M_[!] (Γ(2)) (and related quasimodular expressions) to the imaginary axis in terms of elliptic integrals of _λ_ . 

The elliptic integrals _E_ and _K_ are holomorphic in the open unit disk. Their behavior near 1 is governed by 

(2.23) _E_ (1 _−z_ ) = _A_ 1( _z_ )+ _A_ 2( _z_ ) log( _z_ ) and _K_ (1 _−z_ ) = _A_ 3( _z_ )+ _A_ 4( _z_ ) log( _z_ ) _,_ 

where each _Aj_ is a holomorphic function on the open unit disk with real Taylor coefficients about the origin (see [38, Section 19.12] for explicit formulas). Furthermore, _A_ 1 and _A_ 3 have nonnegative coefficients, while _A_ 2 and _A_ 4 have nonpositive coefficients. 

2.3. _Radial Schwartz functions_ . For a smooth function _f_ on R _[d]_ , define the _Schwartz seminorms_ by 

**==> picture [124 x 22] intentionally omitted <==**

for _α, β ∈_ Z _[d] ≥_ 0[,][where][we][use][the][multi-index][notation] 

**==> picture [252 x 28] intentionally omitted <==**

By definition, _f_ is a Schwartz function if and only if _∥f ∥α,β < ∞_ for all _α_ and _β_ , and these seminorms define the Schwartz space topology on _S_ (R _[d]_ ). The radial Schwartz space _S_ rad(R _[d]_ ) is the subspace of radial functions in _S_ (R _[d]_ ), with the induced topology. 

27 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Lemma 2.1. _A Schwartz function f on_ R _[d] is radial if and only if there exists an even Schwartz function f_ 0 _on_ R _such that f_ ( _x_ ) = _f_ 0� _|x|_ � _for all x ∈_ R _[d]_ . _Furthermore_ , _the map f_ 0 _�→ f is an isomorphism of topological vector spaces from S_ rad(R[1] ) _to S_ rad(R _[d]_ ). 

Of course _S_ rad(R[1] ) consists of the even functions in _S_ (R[1] ). For a proof of Lemma 2.1 (in fact, of a slightly stronger result), see [25, Section 3]. 

For our purposes, the significance of Lemma 2.1 is that we can restrict our attention to radial derivatives when dealing with radial Schwartz functions. Let _D_ denote the radial derivative, defined by _Df_ ( _x_ ) = _f_ 0 _[′]_ � _|x|_ �, and define the _radial seminorms_ by 

**==> picture [128 x 22] intentionally omitted <==**

for _k, ℓ ∈_ Z _≥_ 0. (Note that _S_ rad(R _[d]_ ) is not closed under _D_ , because the derivative of an even function is odd, but _D[ℓ] f_ ( _x_ ) is nevertheless well defined.) Then Lemma 2.1 tells us that a smooth, radial function _f_ is a Schwartz function if and only if _∥f ∥_[rad] _k,ℓ[<][ ∞]_[for][all] _[k]_[and] _[ℓ]_[,][and][these][seminorms][characterize][the] topology of _S_ rad(R _[d]_ ). 

We will also need the first part of the following lemma, which we prove using the techniques from [40, Section 6]. See also Lemma 2 and Remark 4 in [29] for a more general density result. 

Lemma 2.2. _The complex Gaussians x �→ e[πiτ][|][x][|]_[2] _with τ ∈_ H _span a dense subspace of S_ rad(R _[d]_ ). _In fact_ , _for any y >_ 0, _the same is true if we use only complex Gaussians with_ Im( _τ_ ) = _y_ . 

_Proof_ . Compactly supported functions are dense in _S_ rad(R _[d]_ ), as is easily shown by multiplying by a suitable bump function. Thus it will suffice to show that compactly supported, smooth, radial functions can be approximated arbitrarily well by linear combinations of complex Gaussians with Im( _τ_ ) = _y_ . Removing a factor of _e[πy][|][x][|]_[2] shows that every compactly supported, smooth, radial _f_ on R _[d]_ can be written as 

**==> picture [106 x 15] intentionally omitted <==**

where _g_ is a smooth, compactly supported function on R. Let _g_ � be its onedimensional Fourier transform 

Then 

**==> picture [250 x 77] intentionally omitted <==**

28 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

by Fourier inversion, and hence 

**==> picture [170 x 28] intentionally omitted <==**

The functions 

**==> picture [251 x 28] intentionally omitted <==**

are Schwartz functions that converge to _f_ in _S_ rad(R _[d]_ ) as _T →∞_ , because _g_ � is rapidly decreasing and we can therefore control the radial Schwartz seminorms of the error term 

**==> picture [156 x 28] intentionally omitted <==**

Furthermore, for each _T_ , equally spaced Riemann sums for (2.24) converge to this function in _S_ rad(R _[d]_ ), by the usual error estimate in terms of the derivative. These Riemann sums are linear combinations of complex Gaussians with _τ_ = 2 _t_ + _iy_ for different values of _t_ in R, as desired. □ 

## 3. **Functional equations and the group algebra** C[ **PSL** 2(Z)] 

3.1. _From interpolation to functional equations and back_ . As mentioned in (1.6) and (1.7), we consider the generating functions 

**==> picture [317 x 26] intentionally omitted <==**

and 

**==> picture [318 x 28] intentionally omitted <==**

for the interpolation basis, where _x ∈_ R _[d]_ and _τ_ is in the upper half-plane H = _{z ∈_ C : Im( _z_ ) _>_ 0 _}_ . In equations (1.8)–(1.10), we derived functional equations for _F_ and _F_[‹] from the existence of an interpolation basis. We now show that the converse holds as well: the existence of a well-behaved solution to the functional equations (1.8)–(1.10) implies an interpolation theorem, regardless of the dimension. 

Theorem 3.1. _Suppose there exist smooth functions F, F_[‹] : H _×_ R _[d] →_ C _such that_ 

- (1) _F_ ( _τ, x_ ) _and F_[‹] ( _τ, x_ ) _are holomorphic in τ_ , 

- (2) _F_ ( _τ, x_ ) _and F_[‹] ( _τ, x_ ) _are radial in x_ , 

- (3) _for all nonnegative integers k and ℓ_ , _the radial derivative Dx with respect to x satisfies the uniform bounds_ 

**==> picture [213 x 15] intentionally omitted <==**

29 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_and_ 

**==> picture [213 x 18] intentionally omitted <==**

_for some nonnegative constants αk,ℓ_ , _βk,ℓ_ , _γk,ℓ_ , _and δk,ℓ_ , (4) _in the special case_ ( _k, ℓ_ ) = (0 _,_ 0), 

**==> picture [199 x 17] intentionally omitted <==**

_for −_ 1 _≤_ Re( _τ_ ) _≤_ 1 _and x ∈_ R _[d]_ , _with β_ 0 _,_ 0 _>_ 0, _and_ 

(5) _F and F_[‹] _satisfy the functional equations_ (1.8) _–_ (1.10), _i_ . _e_ ., 

**==> picture [222 x 52] intentionally omitted <==**

_Then F and F_[‹] _have expansions of the form_ (3.1) _and_ (3.2) _with n_ 0 = 1, _for some radial Schwartz functions an, bn,_ � _an,_[�] _bn_ . _Moreover_ , _for every radial Schwartz function f_ : R _[d] →_ R, _the interpolation formula_ 

**==> picture [234 x 68] intentionally omitted <==**

_holds_ , _and the right side converges absolutely_ . _Finally_ , _for fixed k and ℓ_ , _the radial seminorms_ 

**==> picture [186 x 50] intentionally omitted <==**

_all grow at most polynomially in n_ . _Furthermore_ , _a_ 1 = � _a_ 1 = _b_ 1 =[�] _b_ 1 = 0 _if and only if F_ ( _τ, x_ ) _and F_[‹] ( _τ, x_ ) _are o_[�] _e[−]_[2] _[π]_[ Im(] _[τ]_[)][�] _as_ Im( _τ_ ) _→∞ in the strip −_ 1 _≤_ Re( _τ_ ) _≤_ 1 _with x fixed_ . 

This last statement concerns starting the interpolation formula at _n_ 0 = 2, which Theorem 1.7 asserts is the case for _d_ = 24. The separate condition (4) is important for ruling out a contribution from _n_ = 0 in the interpolation formula; the restriction to the strip _−_ 1 _≤_ Re( _τ_ ) _≤_ 1 is because generic solutions to the recurrences in part (5) grow linearly in Re( _τ_ ) (see (3.5)). 

_Proof_ . We begin by obtaining the expansion of _F_ . The difference 

**==> picture [100 x 12] intentionally omitted <==**

30 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

is holomorphic in _τ_ and invariant under _τ �→ τ_ + 1, by the functional equation 

**==> picture [196 x 12] intentionally omitted <==**

Thus, for each _x_ there is a holomorphic function _gx_ on the punctured disk _{z ∈_ C : 0 _< |z| <_ 1 _}_ such that 

**==> picture [160 x 14] intentionally omitted <==**

because _τ �→ e_[2] _[πiτ]_ is a covering map from H to the punctured disk. Furthermore, it follows from part (4) of the hypotheses that 

**==> picture [68 x 16] intentionally omitted <==**

and thus _gx_ extends to a holomorphic function that vanishes at 0. By taking the Taylor series of _gx_ about 0, we obtain coefficients _bn_ ( _x_ ) for _n ≥_ 1 such that 

**==> picture [302 x 26] intentionally omitted <==**

To obtain _an_ ( _x_ ), we remove the _bn_ ( _x_ ) terms and instead look at 

**==> picture [166 x 15] intentionally omitted <==**

which is again holomorphic in _τ_ and invariant under _τ �→ τ_ +1. The parenthetical expression decays exponentially as Im( _τ_ ) _→∞_ by (3.3), so the bound in part (4) again yields coefficients _an_ ( _x_ ) for _n ≥_ 1 such that 

**==> picture [313 x 26] intentionally omitted <==**

Thus, 

**==> picture [315 x 26] intentionally omitted <==**

Because of the symmetry of the hypotheses, the case of _F_[‹] works exactly the same way, with coefficients � _an_ ( _x_ ) and[�] _bn_ ( _x_ ). The assertion at the end of the theorem statement about when _a_ 1 = � _a_ 1 = _b_ 1 =[�] _b_ 1 = 0 is then an immediate consequence of formula (3.5) and its counterpart for _F_[‹] . 

To check that the coefficients are radial Schwartz functions, we note that for any _y >_ 0, 

**==> picture [345 x 29] intentionally omitted <==**

and 

**==> picture [321 x 29] intentionally omitted <==**

31 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

by orthogonality using (3.4) and (3.3). We can take radial derivatives in _x_ under the integral sign, because all the derivatives are continuous. If we do so and apply part (3) of the hypotheses, we find that the radial seminorms 

**==> picture [198 x 23] intentionally omitted <==**

are all finite, for any _k_ , _ℓ_ , and _n_ . Thus, _an_ and _bn_ are Schwartz functions (see Lemma 2.1). Furthermore, if we take _y_ = 1 _/n_ and integrate over the straight line from _−_ 1 + _iy_ to _iy_ , we find that these radial seminorms of _an_ and _bn_ grow at most polynomially in _n_ for each _k_ and _ℓ_ . By symmetry, the same holds for � _an_ and[�] _bn_ as well. 

These estimates imply that the sum 

**==> picture [200 x 68] intentionally omitted <==**

converges absolutely whenever _f_ is a radial Schwartz function, and that this formula defines a continuous linear functional on _S_ rad(R _[d]_ ). 

All that remains is to prove the interpolation formula. Fix _x_ 0 _∈_ R _[d]_ , and define the functional Λ on _S_ rad(R _[d]_ ) by 

**==> picture [241 x 84] intentionally omitted <==**

so that the interpolation formula for _x_ 0 is equivalent to Λ = 0. Because Λ is continuous, it suffices to prove that Λ( _f_ ) vanishes when _f_ is a complex Gaussian, i.e., _f_ ( _x_ ) = _e[πiτ][|][x][|]_[2] with _τ ∈_ H, by Lemma 2.2. This condition amounts to the function equation 

**==> picture [201 x 17] intentionally omitted <==**

because _f_[�] ( _x_ ) = ( _i/τ_ ) _[d/]_[2] _e[πi]_[(] _[−]_[1] _[/τ]_[)] _[|][x][|]_[2] . Thus, the interpolation formula holds for all radial Schwartz functions, as desired. □ 

Theorem 3.1 reduces Theorem 1.7 to constructing _F_ and _F_[‹] , but the only hint it gives for how to do so is the functional equations they must satisfy. The rest of Sections 3 and 4 consists of a detailed study of these functional equations, in terms of the right action of PSL2(Z) via the slash operator _|[τ] d/_ 2[in] 

32 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

the _τ_ variable (assuming _d/_ 2 is an even integer). Using the standard generators _S_ and _T_ from (2.3), the equation 

**==> picture [183 x 17] intentionally omitted <==**

expresses _F_ in terms of _F_[‹] _|[τ] d/_ 2 _[S]_[and][vice][versa][(because] _[S]_[2][=] _[ I]_[).][It][therefore] suffices to construct _F_ , from which we can obtain _F_[‹] . The remaining functional equations are best stated in terms of the linear extension of the slash operator action (2.1) of PSL2(Z) to the group algebra 

**==> picture [78 x 12] intentionally omitted <==**

of finite formal linear combinations of elements of PSL2(Z). The equation 

**==> picture [192 x 12] intentionally omitted <==**

says _F_ is annihilated by the element ( _T − I_ )[2] = _T_[2] _−_ 2 _T_ + _I_ of _R_ , while 

**==> picture [192 x 17] intentionally omitted <==**

specifies the action of _S_ ( _T − I_ )[2] on _F_ (see (4.5) below). Thus, the functional equations specify the action of the right ideal _I_ = ( _T − I_ )[2] _· R_ + _S_ ( _T − I_ )[2] _· R_ on _F_ . This ideal does not amount to all of _R_ , and in fact dimC( _R/I_ ) = 6, as we will see in Proposition 3.9. (For simplicity we write _R/I_ rather than _I\R_ , despite the fact that _I_ is a right ideal.) To make further progress, we must understand the structure of _I_ and the action of PSL2(Z) on the six-dimensional vector space _R/I_ . 

3.2. _A six-dimensional representation of_ SL2(Z). Many of our arguments use facts about a particular six-dimensional representation _σ_ of SL2(Z), which we collect here for later reference. We will see in (3.18) that this representation describes the action of PSL2(Z) on _R/I_ . 

Recall that PSL2(Z) has the subgroup Γ(2) of index 6, which is freely generated by _T_[2] =[�][1] 0[2] 1 � and _ST_ 2 _S_ = � _−_ 21 _−_ 01 �. The following lemma gives some standard bounds on the length of a word in these generators by the size of the matrix, in a way which will be useful for later applications such as Proposition 4.2. It follows from work of Eichler [23], but we give a direct proof. The idea of column domination that appears in part (1) dates back at least to Markov’s 1954 book on algorithms [34, Chapter VI §10 2.5]. 

Let _∥γ∥_ Frob = (Tr( _γγ[t]_ ))[1] _[/]_[2] denote the Frobenius norm of _γ ∈_ SL2(R), i.e., 

**==> picture [167 x 36] intentionally omitted <==**

We apply this norm also to elements of PSL2(R), because _∥γ∥_ Frob = _∥−γ∥_ Frob. Recall that it is submultiplicative: _∥γγ[′] ∥_ Frob _≤∥γ∥_ Frob _∥γ[′] ∥_ Frob for all _γ_ and _γ[′]_ . 

33 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Lemma 3.2. _Let γ_ 1 = _T_[2] _and γ_ 2 = _ST_[2] _S_ , _so that every element γ ∈_ Γ(2) _⊆_ PSL2(Z) _has a unique expression as a finite reduced word γ_ 1 _[e]_[1] _[γ]_ 2 _[f]_[1] _[γ]_ 1 _[e]_[2] _[· · ·]_[ ,] _with each ei, fi ∈_ Z _\ {_ 0 _} except perhaps e_ 1 = 0. 

- (1) ( _Column domination property_ ) _The second column of γ has strictly greater Euclidean norm than the first column if and only if γ’s reduced word ends in a nonzero power of γ_ 1 = _T_[2] . 

- (2) _The Frobenius norm of γ satisfies_ 

**==> picture [316 x 14] intentionally omitted <==**

- (3) _The initial subwords_ 

**==> picture [256 x 16] intentionally omitted <==**

_of the reduced word of γ have strictly increasing Frobenius norms_ . 

Of course the column vectors of an element of PSL2(Z) are defined only modulo multiplication by _±_ 1, but that suffices for their norms to be well defined. The bounds in part (2) are not sharp, but they will suffice for our purposes. 

> _[b] d −c Proof_ . Note that conjugating by _S_ maps[�] _[a] c d_ � to Ä _−b a_ ä, which interchanges the column norms as well as the generators _γ_ 1 = _T_[2] and _γ_ 2 = _ST_[2] _S_ . Because of this symmetry, part (1) implies that the first column of _γ_ has strictly greater Euclidean norm than the second column if and only if _γ_ ’s reduced word ends in a nonzero power of _γ_ 2 = _ST_[2] _S_ , and that only the identity element of Γ(2) has columns of the same Euclidean norm. We will prove these three statements together by induction on the total number of factors _γ_ 1 _[e][i]_[or] _[γ]_ 2 _[f][i]_[in] _γ_ ’s reduced word. The base case of powers _γ_ 1 _[e]_[1][and] _[γ]_ 2 _[f]_[1] is straightforward. For the inductive step, by symmetry we reduce to the case where _γ_ has the form 

**==> picture [193 x 31] intentionally omitted <==**

where[�] _[a] c d[b]_ � _∈_ PSL2(Z) is not the identity element, _e_ is a nonzero integer, and _a_[2] + _c_[2] _> b_[2] + _d_[2] by the inductive assumption. The Euclidean norm squared of _γ_ ’s second column is 

**==> picture [212 x 14] intentionally omitted <==**

and we must show that _h_ ( _e_ ) _> a_[2] + _c_[2] when _e ̸_ = 0. Because _h_ ( _e_ ) is quadratic in _e_ and _h_ (0) _< a_[2] + _c_[2] , it suffices to show that _h_ ( _±_ 1) _> a_[2] + _c_[2] . Indeed, 

**==> picture [245 x 37] intentionally omitted <==**

as desired, where the first inequality follows from the Cauchy-Schwarz inequality. This proves part (1). 

34 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

The upper bound in part (2) follows from the submultiplicativity of the Frobenius norm. The lower bound follows from part (3), because there are _|e_ 1 _|_ + _|f_ 1 _|_ + _|e_ 2 _|_ + _· · ·_ initial subwords. Finally, part (3) follows from part (1) and the fact that _h_ ( _e_ ) increases for _e ≥_ 1 and decreases for _e ≤−_ 1 (it is a quadratic function of _e_ whose minimum occurs between _e_ = _−_ 1 and _e_ = 1). □ 

We next introduce some representations of SL2(Z). First, we define the three-dimensional representation _ρ_ 3 : SL2(Z) _→_ GL3(Z) by the formula 

**==> picture [24 x 12] intentionally omitted <==**

**==> picture [194 x 42] intentionally omitted <==**

it is the restriction of a three-dimensional representation[5] of SL2(R) to SL2(Z). We define _ρ_ 2 : SL2(Z) _→_ GL2(Z) by its action on the generators, 

**==> picture [356 x 31] intentionally omitted <==**

its image is a dihedral group of order 6 and its kernel is Γ(2), so _ρ_ 2 is just a faithful representation of the dihedral group SL2(Z) _/_ Γ(2). Finally, define the function _⃗v_ : SL2(Z) _→_ Z[2] by _⃗v_ ( _S_ ) = (0 _,_ 0) and _⃗v_ ( _T_ ) = (1 _, −_ 1) (thought of as row vectors), and then in general by the cocycle formula 

**==> picture [253 x 13] intentionally omitted <==**

to check that this cocycle is well defined, we can define it via (3.9) on the free group generated by _S_ and _T_ , and then check that it annihilates _S_[2] and ( _ST_ )[3] , so that it factors though PSL2(Z). Then 

**==> picture [134 x 41] intentionally omitted <==**

defines a six-dimensional representation of SL2(Z). 

Many of our later calculations use a conjugate _σ_ of _ρ_ defined by 

**==> picture [232 x 15] intentionally omitted <==**

where 

**==> picture [158 x 47] intentionally omitted <==**

> 5There is a unique irreducible, continuous representation of SL2(R) of each finite dimension, up to isomorphism. 

35 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

which is characterized by its values 

**==> picture [306 x 47] intentionally omitted <==**

on the generators (2.3). See the paragraph after the proof of Proposition 3.9 for more discussion of the role of _σ_ in this paper and its relationship with _ρ_ . The next result shows that the (integral) matrix entries of _ρ_ ( _γ_ ) and _σ_ ( _γ_ ) do not grow quickly in terms of those of _γ_ . 

Lemma 3.3. _There exist absolute constants C, N >_ 0 _such that each matrix a b a b entry of ρ and of σ is bounded by C_ ( _a_[2] + _b_[2] + _c_[2] + _d_[2] ) _[N] in c d c d_ Ç å Ç å _absolute value_ . 

The boundedness assertion in this lemma depends on the realization of the abstract group SL2(Z) in integer matrices. In particular, it implies that the restrictions of _ρ_ or _σ_ to free subgroups of SL2(Z) satisfy the same bound, a fact that is false for general representations of these subgroups. For example, the entries of _σ_ ( _T_ ) _[n]_ grow only polynomially in _n_ , while exponential growth can occur for other representations of the subgroup _⟨T ⟩_ . 

_Proof_ . The assertions for these two conjugate representations are equivalent. The representation _ρ_ 3 satisfies this boundedness condition by virtue of its explicit algebraic formula in (3.8), while _ρ_ 2 has a finite image. Thus it suffices to verify that _⃗v_ ( _γ_ ) with _γ_ =[�] _[a] c d[b]_ � satisfies the claimed bound. Furthermore, formula (3.9) with _γ ∈_ Γ(2) and _γ[′]_ one of the six coset representatives for Γ(2) shows that it suffices to prove this last bound for _γ ∈_ Γ(2). Because Γ(2) is the kernel of _ρ_ 2, formula (3.9) restricted to Γ(2) shows that _⃗v_ is a homomorphism from Γ(2) to Z _⊕_ Z. Writing _γ_ as _γ_ 1 _[e]_[1] _[γ]_ 2 _[f]_[1] _[γ]_ 1 _[e]_[2] _[· · ·]_[as][in][the][statement][of][Lemma][3.2,][we] see that the entries of _⃗v_ ( _γ_ ) are bounded in absolute value by a constant multiple of _|e_ 1 _|_ + _|f_ 1 _|_ + _|e_ 2 _|_ + _· · ·_ , and the result follows from part (2) of Lemma 3.2. □ 

3.3. _The group algebra R_ = C[PSL2(Z)]. In constructing a solution to the identities (1.8)–(1.10), it is convenient to use the slash operator action of _R_ = C[PSL2(Z)]. Then (1.8)–(1.10) state that 

**==> picture [363 x 20] intentionally omitted <==**

where _I_ denotes the identity element while _S_ and _T_ are defined by (2.3). 

This subsection is devoted to studying some properties of _R_ that are used later in the paper, in particular quotients of the translation action of PSL2(Z) on _R_ . Recall that PSL2(Z) is the free product of the subgroups _{I, S}_ and 

36 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

_{I, ST, STST }_ . If we write 

**==> picture [106 x 11] intentionally omitted <==**

then every element _γ_ of Γ = PSL2(Z) = _⟨x, y | x_[2] = _y_[3] = 1 _⟩_ has a unique reduced expression as a product _w_ 1 _w_ 2 _· · · wℓ_ , where _ℓ_ = _ℓ_ ( _γ_ ) is the length of the product, each _wj_ is either _x_ , _y_ , or _y_[2] , and the only allowable consecutive pairs _wj_ and _wj_ +1 are 

**==> picture [216 x 14] intentionally omitted <==**

We extend the notion of length to _R_ = C[Γ] by defining _ℓ_ ([�] _γ∈_ Γ _[c][γ][γ]_[)][to][be][the] maximum of all _ℓ_ ( _γ_ ) for which _cγ_ = 0 (otherwise, _ℓ_ (0) = _−∞_ ). 

The order two element _x_ = _S_ acts by left multiplication on _R_ , which can be diagonalized into _±_ 1 eigenspaces using the decomposition 

**==> picture [237 x 24] intentionally omitted <==**

for _r ∈ R_ . In particular, 

(3.13) _{r ∈ R_ : ( _S ± I_ ) _r_ = 0 _}_ = ( _S ∓ I_ ) _R._ 

Similarly we obtain 

**==> picture [279 x 14] intentionally omitted <==**

from the idempotent decomposition 

**==> picture [154 x 35] intentionally omitted <==**

into three distinct eigenspaces for left multiplication by _y_ . 

The equation ( _T − I_ ) _v_ = _w_ is a discretization of the derivative from singlevariable calculus, and it can be solved using a discretization of the integral as follows. 

Lemma 3.4. _Let w_ =[�] _γ∈_ Γ _[c][γ][γ][with][c][γ][∈]_[C][.] _[Then][there][exists][a][solution] v ∈ R to_ 

**==> picture [124 x 12] intentionally omitted <==**

_if and only if_[�] _n∈_ Z _[c]_[(] _[xy]_[)] _[n][γ]_[= 0] _[for][all][γ]_[,] _[in][which][case][the][unique][solution][in] R is v_ =[�] _γ∈_ Γ _[d][γ][γ][with][d][γ]_[=][ �] _n>_ 0 _[c]_[(] _[xy]_[)] _[n][γ]_[.] 

_Proof_ . Suppose _v_ =[�] _γ∈_ Γ _[d][γ][γ]_[.][Then (] _[xy][ −]_[1)] _[v]_[=] _[ w]_[means] _[ c][γ]_[=] _[ d]_[(] _[xy]_[)] _[−]_[1] _[γ][−] dγ_ for all _γ_ , and hence[�] _n∈_ Z _[c]_[(] _[xy]_[)] _[n][γ]_[=][0][via][telescoping.] Conversely, if � _n∈_ Z _[c]_[(] _[xy]_[)] _[n][γ]_[=][0][for][all] _[γ]_[,][then][only][finitely][many][of][the][numbers] _[d][γ]_[:=] � _n>_ 0 _[c]_[(] _[xy]_[)] _[n][γ]_[are][nonzero,][and][they][satisfy] _[d]_[(] _[xy]_[)] _[−]_[1] _[γ][−][d][γ]_[=] _[ c][γ]_[,][as][desired.][To] see that the solution is unique, note that ( _xy −_ 1) _v_ = 0 implies _dγ_ = _d_ ( _xy_ ) _−_ 1 _γ_ for all _γ_ , which can happen only when _v_ = 0 because the coefficients have finite support. □ 

37 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Corollary 3.5. _Suppose w_ =[�] _γ[c][γ][γ][and][there][exists][γ][∈]_[Γ] _[such][that] c_ ( _xy_ ) _nγ_ = 0 _for exactly one n ∈_ Z. _Then w ∈/_ ( _T − I_ ) _R_ . 

Lemma 3.6. _The set of all v ∈ R for which there exist w ∈ R satisfying_ 

**==> picture [100 x 12] intentionally omitted <==**

_is the right ideal_ ( _y_[2] _− y_ + 1)( _x_ + 1) _R_ . _In other words_ , 

**==> picture [264 x 14] intentionally omitted <==**

_Proof_ . Because _xy −_ 1 = ( _x_ +1) _y −_ ( _y_ +1), we see that ( _xy −_ 1) _v ∈_ ( _x_ +1) _R_ if and only if ( _y_ +1) _v ∈_ ( _x_ +1) _R_ . However, _y_ +1 is invertible in the ring _R_ , with multiplicative inverse ( _y_[2] _− y_ + 1) _/_ 2, because _y_[3] = 1. Thus, ( _y_ + 1) _v ∈_ ( _x_ + 1) _R_ is equivalent to _v ∈_ ( _y_[2] _− y_ + 1)( _x_ + 1) _R_ , as desired. □ 

Lemma 3.7. _The set of all v ∈ R for which there exist w ∈ R satisfying_ 

**==> picture [100 x 12] intentionally omitted <==**

_is the right ideal_ ( _y_[2] + _y_ + 1) _R_ . 

_Proof_ . The identity ( _xy −_ 1)( _y_[2] + _y_ +1) = ( _x−_ 1)( _y_[2] + _y_ +1) shows that any element of that ideal provides a solution. Conversely, if ( _xy −_ 1) _v_ = ( _x −_ 1) _w_ , then multiplying by _x_ shows that 

**==> picture [202 x 12] intentionally omitted <==**

and hence ( _y −_ 1) _v ∈_ ( _x −_ 1) _R_ . We will show that ( _x −_ 1) _R ∩_ ( _y −_ 1) _R_ = _{_ 0 _}_ , from which it follows that ( _y −_ 1) _v_ = 0 and thus _v ∈_ ( _y_[2] + _y_ + 1) _R_ by (3.14), as needs to be shown. If ( _y −_ 1) _v ∈_ ( _x −_ 1) _R_ , we may write _yv − v_ = _xu − u_ , for some _u_ =[�] _γ[c][γ][γ]_[for which] _[ c][γ]_[= 0 if] _[ γ]_[’s reduced word begins with] _[ x]_[ (such] _[ γ]_[can] be replaced by _−xγ_ , which does not start with _x_ , because ( _x −_ 1)( _−x_ ) = _x −_ 1). Multiplying both sides by _y_[2] + _y_ + 1 on the left annihilates ( _y −_ 1) _v_ and yields _y_[2] _xu_ + _yxu_ = _y_[2] _u_ + _yu − xu_ + _u_ . If _u_ is nonzero, then the right side of this equation has length at most _ℓ_ ( _u_ ) + 1, while the left side has terms having length _ℓ_ ( _u_ ) + 2 which cannot cancel each other. Thus _u_ = 0, proving that ( _x − I_ ) _R ∩_ ( _y − I_ ) _R_ = _{_ 0 _}_ . □ 

**==> picture [319 x 110] intentionally omitted <==**

38 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

of _R_ . (We treat _±_ 1 and _±_ synonymously in subscripts.) As mentioned at the end of Section 3.1, _I_ consists of the elements of _R_ whose action on the generating function _F_ is determined by the functional equations from Theorem 3.1. The ideals _I±_ play the same role when we decompose _F_ into eigenfunctions for _S_ (see also part (3) of Proposition 3.9), while the ideals _I_[�] _±_ are characterized by Proposition 3.11 and will be used to describe the residues of the kernels constructed in Theorem 4.3. Note in particular that _I ⊆I±_ , because _S_ ( _T − I_ )[2] = ( _S ± I_ )( _T − I_ )[2] _∓_ ( _T − I_ )[2] , and _I_ + _∩I−_ = _I_ , because _Sr ≡±r_ (mod _I_ ) for _r ∈I±_ , so _r ≡−r_ (mod _I_ ) for _r ∈I_ + _∩I−_ . 

Proposition 3.8. _The sums defining the ideals I_ , _I_ +, _and I− are all direct sums_ ( _i_ . _e_ ., _these ideals are free modules of rank_ 2 _over R_ ). 

_Proof_ . To deal with _I_ , suppose that ( _T − I_ )[2] _r_ = _S_ ( _T − I_ )[2] _r[′]_ for some _r, r[′] ∈ R_ . Multiply both sides by _S_ and combine to obtain the identity ( _I −εS_ )( _T −I_ )[2] ( _r_ + _εr[′]_ ) = 0 for _ε_ = _±_ 1. By (3.13), this shows ( _T −I_ )[2] ( _r_ + _εr[′]_ ) _∈_ ( _S_ + _εI_ ) _R_ . From this we see that the assertion for _I_ follows from those for _I±_ . 

First consider _I_ + and _u, w ∈ R_ for which ( _T − I_ )[2] _u_ = ( _S_ + _I_ ) _w_ . By Lemma 3.6, ( _T − I_ ) _u ∈_ ( _y_[2] _− y_ +1)( _x_ +1) _R_ , where _x_ = _S_ and _y_ = _ST_ as above. We will prove that there is no _u_ for which ( _T − I_ ) _u_ is a nonzero member of this ideal, using Corollary 3.5. Suppose ( _T − I_ ) _u_ = ( _y_[2] _− y_ + 1)( _x_ + 1) _r_ for some _r ∈ R_ . Without loss of generality, we may assume _r_ = _r_ 0 + _yr_ 1 + _y_[2] _r_ 2, where _r_ 0 _∈_ C and the reduced words occurring in _r_ 1 or _r_ 2 all start with _x_ or are the identity. (The nontrivial part of this assertion is that we can take _r_ 0 _∈_ C, which holds because we can use the identity ( _x_ + 1) _x_ = _x_ + 1 to incorporate any other terms from _r_ 0 to C, _r_ 1, or _r_ 2.) Then ( _y_[2] _− y_ + 1)( _x_ + 1) _r_ equals 

**==> picture [352 x 32] intentionally omitted <==**

Assume now that _r_ 1 and _r_ 2 are not both zero and that _ℓ_ ( _r_ 2) _≥ ℓ_ ( _r_ 1), so that _ℓ_ (( _T − I_ ) _u_ ) _≤ ℓ_ ( _r_ 2) + 3. Choose _γ ∈_ PSL2(Z) occurring in _r_ 2 with _ℓ_ ( _γ_ ) = _ℓ_ ( _r_ 2). The group elements ( _xy_ ) _[n] yxy_[2] _γ_ = ( _y_[2] _x_ ) _[−][n] yxy_[2] _γ_ have length 2 _n_ + 2 + _ℓ_ ( _r_ 2) (if _n ≥_ 1) or _−_ 2 _n_ + 3 + _ℓ_ ( _r_ 2) (if _n ≤_ 0), and so cannot occur in ( _T − I_ ) _u_ unless _n_ = 0, when they occur in exactly one place, namely in _−yxy_[2] _r_ 2 (they do not occur in the three terms in the second line because those have length at most _ℓ_ ( _r_ 2) + 1). Corollary 3.5 then proves there is no solution in this case. The same argument applies if _ℓ_ ( _r_ 1) _> ℓ_ ( _r_ 2): if _γ_ occurs in _r_ 1 with _ℓ_ ( _γ_ ) = _ℓ_ ( _r_ 1), then the group elements ( _xy_ ) _[n] yxyγ_ occur only in _−yxyr_ 1 and with _n_ = 0. Thus _r_ 1 = _r_ 2 = 0, and unless _r_ 0 = 0 we may renormalize to set _r_ 0 = 1 and obtain ( _T − I_ ) _u_ = _y_[2] _x − yx_ + _x_ + _y_[2] _− y_ +1. Now _yx_ is the only term in this expression of the form ( _xy_ ) _[n] yx_ , and we again obtain a contradiction from Corollary 3.5. 

39 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

The case of _I−_ is slightly simpler: here ( _T − I_ )[2] _u_ = ( _S − I_ ) _w_ implies ( _T − I_ ) _u ∈_ ( _y_[2] + _y_ + 1) _R_ by Lemma 3.7. Suppose ( _T − I_ ) _u_ = ( _y_[2] + _y_ + 1) _r_ with _r ∈ R_ . This time there is no loss in generality in assuming _r_ = _r_ 0 + _xr_ 1, where _r_ 0 _∈_ C and _r_ 1 does not begin with _x_ , because _y_[2] + _y_ + 1 annihilates both _y −_ 1 and _y_[2] _−_ 1. Now 

**==> picture [256 x 13] intentionally omitted <==**

The terms occurring in ( _xy_ ) _[n] yxr_ 1 occur in this expression only if _n_ = 0, and thus Corollary 3.5 applies unless possibly _r_ 1 = 0. If _r_ 1 = 0, then the term ( _xy_ ) _[n] y_ occurs only for _n_ = 0, and so we conclude that ( _T − I_ ) _u_ = 0, as desired. □ 

Proposition 3.9. _The ideals I_ , _I_ +, _and I− of R have the following properties_ : 

**==> picture [108 x 12] intentionally omitted <==**

**==> picture [347 x 32] intentionally omitted <==**

**==> picture [278 x 26] intentionally omitted <==**

_Proof_ . Consider the six-dimensional representation _σ_ of PSL2(Z) defined in (3.10). By linearity _σ_ further extends to an algebra homomorphism from _R_ = C[PSL2(Z)] to C[6] _[×]_[6] , whose first row vanishes on _I_ because the first rows of both _σ_ ( _S_ ( _T − I_ )[2] ) and _σ_ (( _T − I_ )[2] ) vanish. 

We begin by proving that _M_ 1 _, . . . , M_ 6 span _R/I_ . If _M[⃗]_ denotes the column vector ( _M_ 1 _, . . . , M_ 6) _∈ R_[6] , then the calculations 

**==> picture [351 x 145] intentionally omitted <==**

show that 

**==> picture [235 x 14] intentionally omitted <==**

for every _γ ∈_ PSL2(Z), because we inductively obtain 

**==> picture [232 x 15] intentionally omitted <==**

40 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

(In fact, (3.18) is the motivation for our definition of _σ_ .) It follows that _γ_ , which is the first entry of _M[⃗] · γ_ , is a linear combination of _M_ 1 _, . . . , M_ 6 plus an element of _I_ . 

To show that _M_ 1 _, . . . , M_ 6 are linearly independent in _R/I_ , we begin by checking that _σ_ ( _Mi_ ) has first row entries that are all 0 except for a 1 in the _i_ -th position. Because the first row of _σ_ ( _r_ ) vanishes for all _r ∈I_ , no nontrivial linear combination of _M_ 1 _, . . . , M_ 6 can lie in _I_ , which completes the proof of part (1). (Note also that examining the first row of _σ_ gives a convenient algorithm for reducing elements of PSL2(Z) modulo _I_ .) 

Next we prove part (2). First, we observe that left multiplication by _S_ preserves each of _I_ and _I±_ ; for _I_ this preservation follows immediately from the definition of _I_ , and for _I±_ it follows from the calculations in the paragraph containing (3.15). Because _I_ , _T_ , _TS_ , _S_ , _ST_ , and _STS_ span _R/I_ , and _S_ acts on the left by _∓_ 1 modulo _I±_ , we see that _I_ , _T_ , and _TS_ span _R/I±_ . Now let _π_ : _R →_ ( _R/I_ +) _⊕_ ( _R/I−_ ) be the direct sum of the projections modulo these ideals. Because _I_ + _∩I−_ = _I_ , the kernel of _π_ is _I_ , and thus _R/I_ maps injectively to ( _R/I_ +) _⊕_ ( _R/I−_ ). We have seen that _R/I±_ are both at most three-dimensional, while _R/I_ is six-dimensional by part (1). Thus, dimC _R/I±_ = 3, and _I_ , _T_ , and _TS_ form a basis. 

All that remains is to prove part (3). Since ( _S − εI_ )( _S_ + _εI_ ) = 0 and ( _S − εI_ )( _T − I_ )[2] _r_ = _S_ ( _T − I_ )[2] _r_ + ( _T − I_ )[2] ( _−εr_ ) lies in _I_ for all _r ∈ R_ , it is clear that left multiplication by _S − εI_ maps _Iε_ to _I_ . To show the reverse inclusion, suppose that 

**==> picture [200 x 14] intentionally omitted <==**

for some _r, r_ 1 _, r_ 2 _∈ R_ , and hence after multiplying both sides by _S_ , 

**==> picture [198 x 14] intentionally omitted <==**

Combining, we see that 2( _S − εI_ ) _r_ = ( _S − εI_ )( _T − I_ )[2] ( _r_ 2 _− εr_ 1) and hence ( _S−εI_ )[�] 2 _r−_ ( _T −I_ )[2] ( _r_ 2 _−εr_ 1)[�] = 0. By (3.13), 2 _r−_ ( _T −I_ )[2] ( _r_ 2 _−εr_ 1) _∈_ ( _S_ + _εI_ ) _R_ , which implies _r ∈Iε_ . □ 

Note that (3.18) gives us a natural interpretation of _σ_ in terms of the right action of PSL2(Z) on the six-dimensional vector space _R/I_ . From this perspective, the conjugacy between _σ_ and _ρ_ in Section 3.2 means _R/I_ must decompose into the direct sum of two three-dimensional right _R_ -modules. These submodules are the subspaces _I±/I_ of _R/I_ , which are spanned by _I ± S_ , ( _I ± S_ ) _T_ , and ( _I ± S_ ) _TS_ . Here, _I−/I_ corresponds to _ρ_ 3, while _I_ + _/I_ has a two-dimensional submodule corresponding to _ρ_ 2, namely ( _I_ + _∩I_ aug) _/I_ , where _I_ aug is the augmentation ideal of _R_ . (Recall that the augmentation ideal is the two-sided ideal generated by _γ − I_ with _γ ∈_ PSL2(Z). It follows immediately from the definitions of _I±_ that _I− ⊆I_ aug, while _I_ + _̸⊆I_ aug.) Choosing a basis 

41 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

compatible with the above structure led us to the representation _ρ_ and the intertwining operator _gρσ_ introduced in Section 3.2. Note that the reason why _I_ + _/I_ has a two-dimensional submodule rather than a two-dimensional quotient is that _σ_ is a left representation, while we have a right action of _R_ on _R/I_ . This discrepancy is unfortunate, but avoiding it would require breaking convention by either using right representations or replacing the slash operator with a left action. 

Since _I_ = ( _T − I_ )[2] _· R_ + _S_ ( _T − I_ )[2] _· R_ is free as a right _R_ -module, for each _r ∈ R_ there exist unique column vectors _N[⃗]_ 1( _r_ ) _, N[⃗]_ 2( _r_ ) _∈ R_[6] such that 

**==> picture [316 x 14] intentionally omitted <==**

It follows that 

**==> picture [271 x 14] intentionally omitted <==**

for _i_ = 1 _,_ 2 and _r_ 1 _, r_ 2 _∈ R_ , with the cocycle relation (3.20) describing the composition law for multiple applications of (3.19). Repeated applications of (3.20) result in the more general formula 

**==> picture [29 x 11] intentionally omitted <==**

**==> picture [236 x 73] intentionally omitted <==**

for more than two factors. 

Lemma 3.10. _There exist positive constants C and N such that for all γ ∈_ PSL2(Z), _the entries of N[⃗] i_ ( _γ_ ) _have the form_[�] _δ∈_ PSL2(Z) _[n][δ][δ]_[,] _[ with]_[ �] _δ[|][n][δ][| ≤] C∥γ∥[N]_ Frob _[and][∥][δ][∥]_[Frob] _[≤][C][∥][γ][∥]_[Frob] _[whenever][n][δ]_[= 0.] 

_Proof_ . Formula (3.20) reduces the claim to _γ ∈_ Γ(2), as can be seen by taking _r_ 2 _∈_ Γ(2) and _r_ 1 one of the six coset representatives of Γ(2). Lemma 3.3 shows the existence of constants _C_ 0 _, N_ 0 _>_ 0 such that the matrix entries of _σ_ ( _γ_ ) are bounded by _C_ 0 _∥γ∥[N]_ Frob[0][in][absolute][value.][Factor] _[γ]_[=] _[γ]_ 1 _[e]_[1] _[γ]_ 2 _[f]_[1] _[γ]_ 1 _[e]_[2] _[· · ·]_[ ,] with _γ_ 1 = _T_[2] and _γ_ 2 = _ST_[2] _S_ as in Lemma 3.2, and refine the factorization to _γ_ = _r_ 1 _. . . rn_ with _ri ∈{γ_ 1 _[±]_[1] _[, γ]_ 2 _[±]_[1] _[}]_[and] _[n]_[ =] _[ |][e]_[1] _[|]_[ +] _[ |][f]_[1] _[|]_[ +] _[ |][e]_[2] _[|]_[ +] _[ · · · ≤∥][γ][∥]_[2] Frob by part (2) of Lemma 3.2. By part (3) of Lemma 3.2, _∥r_ 1 _r_ 2 _· · · ri∥_ Frob is an increasing function of _i_ , while _∥riri_ +1 _· · · rn∥_ Frob is decreasing. Then (3.21) expresses _N[⃗] i_ ( _γ_ ) as a combination of _n_ terms, each of which satisfies the asserted bounds. □ 

Like all group rings, _R_ is equipped with the anti-involution _ι_ that sends � _γ[c][γ][γ]_[to][�] _γ[c][γ][γ][−]_[1][.] 

42 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

Proposition 3.11. _Define linear functionals φ±_ : _R/I± →_ C _on the basis vectors from Proposition_ 3.9 _by setting_ 

(3.22) _φ±_ ( _I_ ) = 0 _, φ±_ ( _T_ ) = 1 _, and φ±_ ( _TS_ ) = 0 _._ 

_Then_ 

� _I±_ = _{r ∈ R_ : _φ±_ ( _r[′] · ι_ ( _r_ )) = 0 for all _r[′] ∈ R}, and I, S, T are a basis of R/I_[�] _±_ . 

The motivation for the maps _φ±_ is that they describe the residues in part (3) of Theorem 4.3, and therefore they play a key role in the contour shifts in Section 5. 

_Proof_ . Let _ε_ = _±_ 1, let _r_ 1 = _T −_ 2 _I_ + _T[−]_[1] _−_ 2 _εS_ and _r_ 2 = _I − εSTS_ = _I − εT[−]_[1] _ST[−]_[1] be the generators of _I_[�] _ε_ from its definition (3.15), and let 

**==> picture [214 x 13] intentionally omitted <==**

which we will show equals _I_[�] _ε_ . 

To prove that _I_[�] _ε ⊆ Jε_ , note first that _Jε_ is a right ideal. It will therefore suffice to show that _φε_ annihilates _ι_ ( _ri_ ), _Tι_ ( _ri_ ), and _TSι_ ( _ri_ ) for _i_ = 1 _,_ 2, because _I_ , _T_ , and _TS_ span _R/Iε_ by part (2) of Proposition 3.9. We check in succession that 

**==> picture [242 x 181] intentionally omitted <==**

It is then straightforward to verify by direct calculation than _φε_ evaluates to zero on _ι_ ( _ri_ ), _Tι_ ( _ri_ ), and _TSι_ ( _ri_ ), because _ι_ ( _r_ 1) = _r_ 1 and _ι_ ( _r_ 2) = _I − εST[−]_[1] _S_ = _I − εTST_ . Thus, _I_[�] _ε ⊆ Jε_ . 

To complete the proof, we will show that dim( _R/I_[�] _ε_ ) _≤_ dim( _R/Jε_ ). We first note that the map _ψ_ : _R →_ HomC( _R/Iε,_ C) taking _r_ to _r[′] �→ φε_ ( _r[′] · ι_ ( _r_ )) has kernel _Jε_ by definition and is surjective, because the linear functionals _ψ_ ( _I_ ), 

43 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_ψ_ ( _S_ ), and _ψ_ ( _T_ ) satisfy 

**==> picture [248 x 47] intentionally omitted <==**

and hence span the three-dimensional space of linear functionals. Therefore _R/Jε_ is a three-dimensional vector space, and it suffices to show that _I_ , _S_ , and _T_ span _R/I_[�] _ε_ . 

To prove that _I_ , _S_ , and _T_ span _R/I_[�] _ε_ , we begin by reducing _ST_ , _ST[−]_[1] , _TS_ , _T[−]_[1] , and _T_[2] to linear combinations of _I_ , _S_ , and _T_ modulo _I_[�] _ε_ via 

**==> picture [228 x 242] intentionally omitted <==**

Using these relations, we can reduce any _γ ∈_ Γ (and therefore any _r ∈ R_ ) to a linear combination of _I_ , _S_ , and _T_ modulo _I_[�] _ε_ , by starting from the left of the reduced word representing _γ_ . □ 

## 4. **Solutions of functional equations and modular form kernels** 

4.1. _The action of R on holomorphic functions and integral kernels_ . We begin by recalling a commonly used class of functions on the upper half-plane H, which appears in the literature dating at least as far back as 1974 in work of Knopp [31]: those satisfying a bound of the form 

(4.1) _|F_ ( _τ_ ) _| ≤ α_[�] Im( _τ_ ) _[−][β]_ + _|τ |[γ]_[�] 

for some _α, β, γ ≥_ 0. Such a bound has already appeared in part (3) of Theorem 3.1, and it is satisfied by any power series in _e[πiτ]_ whose coefficients 

44 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

grow more slowly than some polynomial (e.g., the classical modular forms _Ek_ and theta functions from Section 2.1). Conversely, the boundedness condition in the definition of modular form is automatic for functions satisfying (4.1). Recall also that a function _F_ has _moderate growth_ on the symmetric space H if 

(4.2) _|F_ ( _g · i_ ) _| ≤ C∥g∥[N]_ 

> _[b]_ for some _C, N ≥_ 0, where _g · i_ = _[ai] ci_ +[+] _d[b]_[denotes][the][action][of] _[g]_[=][ �] _[a] c d_ � _∈_ SL2(R) on _i ∈_ H (with _i_[2] = _−_ 1) and _∥· ∥_ is some fixed matrix norm on SL2(R), such as the Frobenius norm. This notion is independent of the choice of matrix norm. In fact, moderate growth is equivalent to (4.1). First, note that the notion of moderate growth does not depend on the choice of _g_ : if _g · i_ = _g[′] · i_ with _g, g[′] ∈_ SL2(R), then _g[−]_[1] _g[′] ∈_ SO2(R) and hence _∥g∥_ Frob = _∥g[′] ∥_ Frob. Now to see the equivalence between the two bounds, write _τ_ = _x_ + _iy_ and let 

> _[x] gτ_ = _y[−]_[1] _[/]_[2] ( _[y]_ 0 1[).][Then] _[g][τ][·][ i]_[ =] _[ τ]_[and] 

**==> picture [184 x 53] intentionally omitted <==**

Thus, moderate growth implies (4.1). For the other direction, we must bound _y[−]_[1] and _x_[2] + _y_[2] by polynomials in _∥gτ ∥_[2] Frob[.][To][do][so,][we][note][that] 

**==> picture [338 x 80] intentionally omitted <==**

and hence 

as desired. 

When _S_ is a subset of H, we accordingly use the term _moderate growth on S_ to describe functions satisfying the bound (4.1) for _τ ∈S_ . Following Knopp’s notation, let 

(4.3) _P_ = _{F_ : H _→_ C : _F_ is holomorphic and satisfies (4.1) for all _τ ∈_ H _}_ 

denote the space of holomorphic functions having moderate growth on the full upper half-plane. In terms of the unit disk model of the hyperbolic plane, _P_ corresponds to holomorphic functions on _{z ∈_ C : _|z| <_ 1 _}_ that are bounded in absolute value by _C_ (1 _−|z|_ ) _[−][N]_ for some constants _C, N ≥_ 0. 

Lemma 4.1. _Let F be a holomorphic function on_ H, _and S ⊆_ H. _If_ 

**==> picture [98 x 14] intentionally omitted <==**

45 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_for all g ∈_ SL2(R) _such that g · i ∈S_ , _then_ 

**==> picture [272 x 35] intentionally omitted <==**

In particular, _P_ is preserved by the slash operation (2.1). It is consequently a representation space for SL2(Z), and for PSL2(Z) and thus _R_ = C[PSL2(Z)] when _k_ is even (so that _±γ_ act the same for _γ ∈_ SL2(Z); see [8, Section 1.1.6]). 

_Proof_ . The factor of automorphy _j_ ( _g, z_ ) = _cz_ + _d_ for a matrix _g_ =[�] _[a] c d[b]_ � _∈_ SL2(R) and point _z ∈_ H satisfies the bounds _∥g∥[−]_ Frob[1] _[≤|][j]_[(] _[g, i]_[)] _[| ≤∥][g][∥]_[Frob][.][The] upper bound is trivial, while the lower bound follows from _∥g∥_[2] Frob _[> a]_[2][ +] _[ b]_[2] _[≥]_ ( _c_[2] + _d_[2] ) _[−]_[1] , where the last inequality ( _a_[2] + _b_[2] )( _c_[2] + _d_[2] ) _≥_ 1 = ( _ad − bc_ )[2] is itself a consequence of the Cauchy-Schwarz inequality. Note that the same inequality also shows that _∥g∥_ Frob _≥ √_ 2. Let _gτ_ be some element of SL2(R) for which _gτ · i_ = _τ_ . The identity _j_ ( _g_ 1 _g_ 2 _, z_ ) = _j_ ( _g_ 1 _, g_ 2 _z_ ) _j_ ( _g_ 2 _, z_ ) shows that _j_ ( _γ, τ_ ) = _j_ ( _γgτ , i_ ) _/j_ ( _gτ , i_ ), and thus 

(4.4) _|j_ ( _γ, τ_ ) _|, |j_ ( _γ, τ_ ) _|[−]_[1] _≤∥gτ ∥_ Frob _∥γgτ ∥_ Frob _≤∥γ∥_ Frob _∥gτ ∥_[2] Frob 

for all _γ ∈_ SL2(R) and _τ ∈_ H. Now the desired bound follows from the definition ( _F |kγ_ )( _z_ ) = _j_ ( _γ, z_ ) _[−][k] F_ ( _γ · z_ ) 

of the slash operation. □ 

We now algebraically reformulate the system (3.11) in terms of this action on _P_ . For simplicity we assume _d_ is a multiple of 4, so that PSL2(Z) can act with weight _d/_ 2. Then if we let _F_[‹] = _i[−][d/]_[2] ( _e[πiτ][|][x][|]_[2] _− F_ ) _|[τ] d/_ 2 _[S]_[,][system][(3.11)] becomes 

**==> picture [353 x 18] intentionally omitted <==**

Since _I_ = ( _T − I_ )[2] _· R_ + _S_ ( _T − I_ )[2] _· R_ , these equations govern the slash operator action of _I_ on _F_ in the _τ_ variable. After we solve for _F_ in this section, bounds on _F_ (e.g., to show membership in _P_ ) will be shown in Section 5. Let 

**==> picture [339 x 26] intentionally omitted <==**

and 

(4.7) _F_ = _{z ∈_ H : Re( _z_ ) _∈_ (0 _,_ 1) _, |z| >_ 1 _, |z −_ 1 _| >_ 1 _}_ 

be the fundamental domains for Γ(2) and SL2(Z), respectively, which are shown in Figure 4.1 and satisfy 

**==> picture [302 x 14] intentionally omitted <==**

The following proposition shows that functions with symmetry properties generalizing (4.5) are determined by their behavior on the closure _D_ of _D_ in H. 

46 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

**==> picture [332 x 239] intentionally omitted <==**

**----- Start of picture text -----**<br>
T [−] [1] τ =  τ − 1 τ<br>T [−] [2] D T [2] D<br>Sτ =  − [1] TSτ = [τ] [−] [1]<br>τ τ<br>STSτ = 1 −τ τ ST [−] [1] τ = 1 − 1 τ<br>ST [2] SD ST [−] [2] SD<br>− 1 0 1<br>**----- End of picture text -----**<br>


Figure 4.1. The fundamental domain _D_ for Γ(2) defined in (4.6) is shaded, with the fundamental domain _F_ for SL2(Z) defined in (4.7) shaded darker (note that _F ⊆D_ ). The six marked points in the interior of _D_ are the images of a point _τ ∈F_ . 

Proposition 4.2. _Let k be an even integer_ , _and let h_ 1 _, h_ 2 : H _→_ C _be continuous functions_ . _Then the following hold_ : 

   - (1) ( _Analytic continuation_ ) _Suppose h_ 1 _and h_ 2 _are holomorphic_ . _Let O ⊆_ H _denote an open neighborhood of D_ , _and let f_ : _O →_ C _be a holomorphic function satisfying the transformation laws_ 

- (4.9) _f |k_ ( _T − I_ )[2] = _h_ 1 _and f |kS_ ( _T − I_ )[2] = _h_ 2 

      - _whenever both sides are defined_ ( _that is_ , _on O ∩ T[−]_[1] _O ∩ T[−]_[2] _O for the first equation_ , _and on SO ∩ T[−]_[1] _SO ∩ T[−]_[2] _SO for the second equation_ ). _Then f extends to a holomorphic function on_ H _satisfying_ (4.9). 

   - (2) ( _Propagation of the moderate growth bound_ ) _Suppose f_ : H _→_ C _is a continuous function that satisfies the transformation laws_ (4.9) _on_ H _and grows moderately on D_ ; _i_ . _e_ ., _there exist nonnegative constants Cf and N such that f_ 

- (4.10) _|f_ ( _g · i_ ) _| ≤ Cf ∥g∥[N]_ Frob _[f]_ 

      - _for g · i ∈D_ ( _see_ (4.2)). _Suppose also that h_ 1 _and h_ 2 _have moderate growth_ , _and let Ch_ 1 , _Ch_ 2 , _Nh_ 1 , _and Nh_ 2 _be nonnegative constants such_ 

47 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_that_ 

**==> picture [315 x 17] intentionally omitted <==**

_for g ∈_ SL2(R). _Then f has the following moderate growth bound on all of_ H: _for some constants C, N ≥_ 0 _depending only on Nf_ , _Nh_ 1 , _Nh_ 2 , _and k_ , 

**==> picture [373 x 46] intentionally omitted <==**

The fact that the bound (4.12) depends linearly on _Cf_ , _Ch_ 1, and _Ch_ 2 will be used to obtain uniform moderate growth bounds in Section 5. 

_Proof_ . For expositional reasons we begin with the proof of part (2). When we refer to a “constant” in this proof, we mean that it can depend only on _Nf_ , _Nh_ 1, _Nh_ 2, and _k_ , and not on _Cf_ , _Ch_ 1, or _Ch_ 2. By increasing the exponents if necessary, we may assume _Nh_ 1 = _Nh_ 2 = _Nf_ . Since _f_ is continuous the moderate growth bound (4.10) holds over the closure _D_ . Recall the matrices _Mi ∈_ SL2(Z) from (3.16): 

**==> picture [248 x 12] intentionally omitted <==**

It follows from the assumptions and (4.8) that (4.10) holds on _M_ 1 _F_ = _F_ , _M_ 3 _F_ = _TSF_ , _M_ 4 _F_ = _SF_ , and _M_ 6 _F_ = _STSF_ (i.e., whenever _g · i_ is in these sets). Our first step is to check such an inequality on _M_ 2 _F_ = _T F_ and _M_ 5 _F_ = _ST F_ . 

We can analyze the growth of _f_ on _T F_ as follows, using _f_ ’s moderate growth on _F ∪ T[−]_[1] _F ⊆D_ and the functional equations (4.9). By Lemma 4.1, the moderate growth of _f_ on _T[−]_[1] _F_ implies that _f |kT[−]_[1] has moderate growth on _F_ , with suitably adjusted constants as in the lemma, and the moderate growth of _h_ 1 from (4.11) implies that _h_ 1 _|kT[−]_[1] also has moderate growth. Now we write _f |kT_ = _f |k_ �2 _I − T −_ 1� + _h_ 1 _|kT −_ 1 by (4.9), to deduce that _f |kT_ has moderate growth on _F_ ; hence _f_ has moderate growth on _T F_ by Lemma 4.1 again. Written out more explicitly, _|f_ ( _g · i_ ) _| ≤_ ( _c_ 1 _Cf_ + _c_ 2 _Ch_ 1) _∥g∥[N]_ Frob _[f]_[+4] _[|][k][|]_ on _M_ 2 _F_ = _T F_ , for some constants _c_ 1 _, c_ 2 _>_ 0. Likewise, the moderate growth on _SF_ and _ST[−]_[1] _F_ implies a bound of the form _|f_ ( _g·i_ ) _| ≤_ ( _c[′]_ 1 _[C][f]_[ +] _[c][′]_ 2 _[C][h]_ 2[)] _[∥][g][∥][N]_ Frob _[f]_[+4] _[|][k][|]_ on _M_ 5 _F_ = ( _ST_[2] ) _T[−]_[1] _F_ = _ST F_ , for some constants _c[′]_ 1 _[, c][′]_ 2 _[>]_[0.][Thus,][by] Lemma 4.1, there exist constants _C_ 1 _, N_ 1 _≥_ 0 such that 

(4.13) _|_ ( _f |kMj_ )( _g · i_ ) _| ≤ C_ 1( _Cf_ + _Ch_ 1 + _Ch_ 2) _∥g∥[N]_ Frob[1] for _g · i ∈ F_ and each _j ≤_ 6. 

For _τ ∈_ H choose _γ_ =[�] _[a] c d[b]_ � _∈_ SL2(Z) such that _w_ := _γ−_ 1 _·τ ∈ F_ . Consider (3.19) with _r_ = _γ_ , so that _γ_ = _I · γ_ is the first entry of _σ_ ( _γ_ ) _M[⃗]_ + ( _T − I_ )[2] _·_ 

48 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

_⃗N_ 1( _γ_ )+ _S_ ( _T − I_ )[2] _· ⃗N_ 2( _γ_ ). We next bound ( _f |kγ_ )( _w_ ) by expanding it according to this last decomposition. Write the matrix entries of _σ_ ( _γ_ ) as _σ_ ( _γ_ ) _ij_ , and the first vector entries of _N[⃗]_ 1( _γ_ ) and _N[⃗]_ 2( _γ_ ) as[�] _δ∈_ PSL2(Z) _[n][δ][δ]_[and][�] _δ∈_ PSL2(Z) _[n][′] δ[δ]_[,] respectively (bounds on these quantities are given in Lemmas 3.3 and 3.10). Let _gτ_ and _gw_ = _γ[−]_[1] _gτ_ be matrices in SL2(R) which map _i_ to _τ_ and _w_ , respectively. Then 

**==> picture [360 x 79] intentionally omitted <==**

Invoking (4.10) and (4.11), along with Lemma 4.1 and (4.13), yields the bound 

**==> picture [362 x 73] intentionally omitted <==**

for some constants _C_ 2 _, N_ 2 _≥_ 0. The estimates from Lemmas 3.3 and 3.10 show that the sums are at most _C_ 3 _∥γ∥[N]_ Frob[3] _[∥][g][w][∥][N]_ Frob[3][for][some][constants] _[C]_[3] _[, N]_[3] _[≥]_[0.] The factor of automorphy _cw_ + _d_ = _j_ ( _γ, w_ ) has a bound of the same form in (4.4), and thus 

**==> picture [213 x 14] intentionally omitted <==**

for some constants _C_ 4 _, N_ 4 _≥_ 0. 

We now claim that for _z_ in the standard “keyhole” fundamental domain _{z ∈_ H : _|z| ≥_ 1 _, −_[1] 2 _[≤]_[Re(] _[z]_[)] _[ ≤]_[1] 2 _[}]_[,] (4.15) _∥gz∥_ Frob _≤∥δgz∥_ Frob 

for all _δ ∈_ SL2(Z), where _gz_ is some matrix in SL2(R) with _gz · i_ = _z_ (this defines _gz_ uniquely up to right multiplication by an element of SO2(R), so the quantities on both sides of inequality are independent of such a choice). Indeed, writing _z_ = _x_ + _iy_ and _δ_ = ( _[p] r[q] s_[)][,][we][may][take] _[g] z_[=] _[ y][−]_[1] _[/]_[2][ (] _[ y]_ 0 _[x]_ 1[)][,][compute][the] norms squared, and reduce the claim to showing that 

**==> picture [324 x 14] intentionally omitted <==**

for all _δ ∈_ SL2(Z). Using the defining inequalities on _z_ , the expression on the left is at least _p_[2] _−|pq|_ + _q_[2] + _r_[2] _−|rs|_ + _s_[2] _−_ 2, which is nonnegative because the rows of _δ_ are nonzero and the integral quadratic form _m_[2] _− mn_ + _n_[2] takes positive integer values on integer pairs ( _m, n_ ) _̸_ = (0 _,_ 0). 

49 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Half of the fundamental domain _F_ lies in the keyhole fundamental domain, while the other half lies in its translate by _T_ . Therefore (4.15) and the submultiplicativity of the Frobenius norm imply that there exists a positive constant _C[′′]_ such that 

**==> picture [115 x 13] intentionally omitted <==**

for all _δ ∈_ SL2(Z). (Specifically, if _w_ is not in the keyhole fundamental domain, then _gw_ = _Tgz_ with _z_ in it. In that case _∥δgw∥_ Frob = _∥δTgz∥_ Frob _≥∥gz∥_ Frob _≥ ∥T ∥[−]_ Frob[1] _[∥][g][w][∥]_[Frob][,][so][we][can][take] _[C][′′]_[=] _[∥][T][∥]_[Frob][=] _√_ 3.) Now we can use the inequality 

_∥γ∥_ Frob _≤∥gτ ∥_ Frob _∥gw[−]_[1] _[∥]_[Frob][=] _[ ∥][g][τ][∥]_[Frob] _[∥][g][w][∥]_[Frob] _[≤][C][′′][∥][g][τ][∥]_[2] Frob (the second step using the fact _∥gw∥_ Frob = _∥gw[−]_[1] _[∥]_[Frob][for] _[ g][w][∈]_[SL][2][(][R][)) to deduce] that 

**==> picture [214 x 35] intentionally omitted <==**

which completes the proof of part (2). 

We now turn to the proof of part (1), which shares similar ingredients but instead works with a different basis for _R/I_ , namely the entries of the column vector 

**==> picture [298 x 15] intentionally omitted <==**

coming from (4.8) (i.e., specifying the translates of _F_ that tile _D_ ). Checking that _M[⃗][′]_ consists of a basis amounts to observing that _T[−]_[1] _≡_ 2 _I − T_ (mod _I_ ) and _ST[−]_[1] _≡_ 2 _S − ST_ (mod _I_ ). 

As was the case in (3.19), there exist a representation _σ[′]_ : PSL2(Z) _→_ GL6(Z) and maps _N[⃗] i[′]_[:][PSL][2][(][Z][)] _[ →][R]_[6][such][that] 

**==> picture [335 x 15] intentionally omitted <==**

for all _γ ∈_ PSL2(Z), and such that these maps satisfy the analogous cocycle relation to (3.20). In particular, _M[⃗][′]_ is an integral change of basis from _M[⃗]_ modulo _I_[6] , and thus _σ[′]_ is the corresponding conjugate of _σ_ . 

By shrinking _O_ if necessary, we assume that its only Γ(2)-translates which intersect it are _T_[2] _O_ , _T[−]_[2] _O_ , _ST_[2] _SO_ , and _ST[−]_[2] _SO_ (coming from the boundaries of _D_ ). There exists an open neighborhood _OF_ of _F_ such that[�] _j≤_ 6 _[M] j[′][O][F][⊆O]_[;] in particular, _f |kMj[′]_[is][defined][on] _[O][F]_[for][each] _[j][≤]_[6.][By][shrinking] _[O][F]_[if] necessary, we may assume that _γOF_ intersects _OF_ with _γ ∈_ PSL2(Z) only when _γF_ and _F_ share a boundary point. Accordingly, let 

**==> picture [176 x 31] intentionally omitted <==**

50 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

Consider a pair _τ, τ[′] ∈OF_ such that _τ[′]_ = _ωτ_ for some _ω ∈_ Ω. We claim for each _i ≤_ 6 that 

**==> picture [311 x 43] intentionally omitted <==**

where _σij[′]_[(] _[ω]_[)][denote][the][matrix][entries][of] _[σ][′]_[(] _[ω]_[),][and] _[N]_ 1 _[′] i_[(] _[ω]_[)][and] _[N]_ 2 _[′] i_[(] _[ω]_[)][denote] the vector entries of _N[⃗]_ 1 _[′]_[(] _[ω]_[)][and] _[⃗N]_ 2 _[′]_[(] _[ω]_[),][respectively.][This][claim][would][follow] immediately from (4.16) if we knew we could apply the functional equations (4.9), and so all we must do is to verify the hypotheses of (4.9), namely that _γτ ∈O ∩ T[−]_[1] _O ∩ T[−]_[2] _O_ for every term _γ_ that occurs in _N_ 1 _[′] i_[(] _[ω]_[),][and] _γτ ∈ SO ∩ T[−]_[1] _SO ∩ T[−]_[2] _SO_ for every term _γ_ in _N_ 2 _[′] i_[(] _[ω]_[).][To][begin,][we][write] (4.16) as 

**==> picture [340 x 26] intentionally omitted <==**

Similarly to (3.17), it is straightforward to check for each possible choice of _i_ and _ω_ that either _N_ 1 _[′] i_[(] _[ω]_[) =] _[ N]_ 2 _[′] i_[(] _[ω]_[) = 0,][in][which][case][the][hypotheses][of][(4.9)] hold vacuously and (4.17) follows, or one of _N_ 1 _[′] i_[(] _[ω]_[)][and] _[N]_ 2 _[′] i_[(] _[ω]_[)][is][zero][and] the other is a group element _γ ∈_ PSL2(Z). In other words, the right side of (4.18) is of the form ( _T − I_ )[2] _γ_ or _S_ ( _T − I_ )[2] _γ_ with _γ ∈_ PSL2(Z) whenever is it nonzero. Since _Mi[′][ωτ]_[=] _[ M] i[′][τ][ ′][∈O]_[and] _[M] j[′][τ][∈O]_[for][all] _[i]_[and] _[j]_[,][all][the][terms] on the left side of (4.18) map _τ_ to points in _O_ ; therefore _τ_ is mapped to _O_ by all of _T_[2] _γ, Tγ, γ_ or _ST_[2] _γ, STγ, Sγ_ (depending on which form the right side has). This assertion is the hypothesis needed for (4.9) to apply at the point _γτ_ , and (4.17) follows by applying the slash operator to _f_ . 

Having shown (4.17), we now extend _f_ to arbitrary _w ∈_ H by imitating (4.14) (but with slightly different notation). Namely, we write _w_ as _γτ_ with _τ ∈OF_ and _γ ∈_ PSL2(Z), and we define _f_ ( _w_ ) by 

**==> picture [360 x 46] intentionally omitted <==**

where as usual _j_ ( _γ, τ_ ) is the factor of automorphy from (2.2). That _f_ ( _w_ ) is well defined follows from (4.17) and the cocycle relation for _σ[′]_ , _N[⃗]_ 1 _[′]_[,][and] _[⃗N]_ 2 _[′]_ analogous to (3.20). Specifically, suppose that _w_ = _γτ_ = _γ[′] τ[′]_ , with _τ, τ[′] ∈OF_ and _γ, γ[′] ∈_ PSL2(Z). Then _τ[′]_ = _ωτ_ for some _ω ∈_ Ω, and hence _γ_ = _γ[′] ω_ . Starting with the definition of _j_ ( _γ, τ_ ) _[−][k] f_ ( _w_ ) given above, we expand the right 

51 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

side using _σ[′]_ ( _γ_ ) = _σ[′]_ ( _γ[′]_ ) _σ[′]_ ( _ω_ ) and the cocycle relations to obtain 

**==> picture [349 x 57] intentionally omitted <==**

Applying (4.17) to the expression in parentheses shows that _j_ ( _γ, τ_ ) _[−][k] f_ ( _w_ ) equals 

**==> picture [308 x 26] intentionally omitted <==**

or equivalently 

**==> picture [324 x 34] intentionally omitted <==**

by the definition of the slash operator _|kω_ . Finally, using _ωτ_ = _τ[′]_ and _j_ ( _γ, τ_ ) = _j_ ( _γ[′] , τ[′]_ ) _j_ ( _ω, τ_ ) yields 

**==> picture [372 x 25] intentionally omitted <==**

which is the definition of _f_ ( _w_ ) as we would obtain by using _τ[′]_ and _γ[′]_ . Therefore _f_ ( _w_ ) is well defined. 

We have now defined a holomorphic function on H agreeing with _f_ on the open neighborhood[�] _i≤_ 6 _[M] j[′][O][F]_[of] _[D]_[(and][thus][also][the][original][neighborhood] _O_ ). Since the holomorphic identity (4.9) holds for the original function, it must hold for the extension as well. □ 

Equation (4.5) recasts the interpolation formula (1.4) from Theorem 1.7 in terms of properties of the function _F_ : H _×_ R _[d] →_ R. To construct _F_ , we make the Ansatz that _F_[‹] _|[τ] d/_ 2 _[S]_[can][(essentially)][be][written][as][a][Laplace][transform,] which is equivalent to a contour integral construction introduced by Viazovska in her work on sphere packing [53] and motivated by cycle integrals of modular forms appearing in [19]. Specifically, we will construct an integral kernel _K_ on H _×_ H such that 

**==> picture [337 x 27] intentionally omitted <==**

at least for _|x|_ sufficiently large and _τ_ inside the fundamental domain _F_ for the action of SL2(Z) on H defined in (4.7). Such a formula requires initially restricting _τ_ , because the kernel _K_ ( _τ, z_ ) will have poles; see part (1) of Theorem 4.3. This is the reason we have taken the fundamental domain _F_ to be different from the usual keyhole fundamental domain for SL2(Z) _\_ H, so that in particular _F_ does not intersect the imaginary axis _z_ = _it_ . 

52 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

It is natural here to decompose the proposed kernel into eigenfunctions of _|[τ] d/_ 2 _[S]_[as] _[K]_[ =][1] 2[(] _[K]_[+][ +] _[ K][−]_[)][using][(3.12),][where] 

**==> picture [262 x 14] intentionally omitted <==**

Note that _K±_ has eigenvalue _∓_ 1 under _|[τ] d/_ 2 _[S]_[,][not] _[±]_[1.][However,][the][notation][is] consistent with our use of signs elsewhere, such as in part (2) of the next theorem. This labeling reflects the fact that _K±_ contributes to the decomposition of _F_ into eigenfunctions of the Fourier transform with eigenvalue _±_ 1. In terms of the relationship _F_[‹] = ( _e[πiτ][|][x][|]_[2] _− F_ ) _|[τ] d/_ 2 _[S]_[between] _F_[‹] and _F_ when _d_ is a multiple of 8, the right side contains _−F |[τ] d/_ 2 _[S]_[,][which][introduces][an][extra][minus][sign.] 

The next result, which is proved in Section 4.4, shows the existence of a kernel _K_ that will be used to construct the solution _F_ of the functional equations (4.5) via (4.19) and later extensions of this formula. 

Theorem 4.3. _For dimensions d_ = 8 _and_ 24 _there exist unique meromorphic functions K_ = _K_[(] _[d]_[)] _and K±_ = _K±_[(] _[d]_[)] _for d_ = 8 _and_ 24 ( _related by_ (4.20)) _on_ H _×_ H _satisfying the following properties_ . 

- (1) _For fixed z ∈_ H _the poles of K_ ( _τ, z_ ) _and K±_ ( _τ, z_ ) _as functions of τ are all simple and contained in the_ SL2(Z) _-orbit of z_ . 

- (2) _The kernel K satisfies the functional equations_ 

**==> picture [282 x 16] intentionally omitted <==**

_that is_ , _K|[τ] d/_ 2 _[r]_[= 0] _[for][all][r][∈I]_[.] _[Also]_[,] _[K]_[+] _[and][K][−][satisfy][the][functional] equations_ 

**==> picture [291 x 37] intentionally omitted <==**

- (3) _For z ∈_ H _and r ∈ R_ , _the residues of K and K± as functions of τ satisfy_ 

**==> picture [134 x 24] intentionally omitted <==**

_and_ 

**==> picture [151 x 23] intentionally omitted <==**

**==> picture [227 x 12] intentionally omitted <==**

**==> picture [266 x 29] intentionally omitted <==**

**==> picture [289 x 31] intentionally omitted <==**

( _Note that φ and φ± are defined modulo I and I± thanks to part_ (2) _above_ , _so it suffices to define them on the bases from Proposition_ 3.9.) 

53 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

(4) _The functions_ 

**==> picture [152 x 16] intentionally omitted <==**

_and_ 

**==> picture [162 x 16] intentionally omitted <==**

_are in the class P both as functions of τ and z_ . _Furthermore_ , _for z fixed the kernels satisfy the bounds_ 

**==> picture [334 x 35] intentionally omitted <==**

It is not difficult to check that the functional equations for _K±_ in part (2) are equivalent to those for _K_ , and the same is true for the residue calculations in part (3). We have stated both cases for completeness. 

Our first step in proving Theorem 4.3 is to solve the functional equations satisfied by _K±_ . Part (2) of the theorem asserts that _K±_ ( _τ, z_ ) _|[τ] d/_ 2 _[r]_[= 0][for][all] _r ∈I±_ , and we will see in Proposition 4.10 that _K±_ ( _τ, z_ ) _|[z]_ 2 _−d/_ 2 _[r]_[=][0][for][all] _r ∈ I_[�] _±_ . Furthermore, part (4) reduces the problem to the case of functions in _P_ , with the factors of ∆( _τ_ ) and ∆( _z_ ) changing the weights of the actions in _τ_ and _z_ . 

4.2. _Functions in P annihilated by I± and I_[�] _±_ . Given a right ideal _J_ of _R_ = C[PSL2(Z)] and an even integer _k_ , let 

Ann _k_ ( _J, P_ ) = _{f ∈P_ : _f |kr_ = 0 for all _r ∈ J}._ 

The following four propositions describe Ann _k_ ( _J, P_ ) for _J_ = _I±_ = ( _S ± I_ ) _· R_ + ( _T − I_ )[2] _· R_ and _I_[�] _±_ = ( _T −_ 2 _I_ + _T[−]_[1] _∓_ 2 _S_ ) _· R_ + ( _I ∓ STS_ ) _· R_ from (3.15). 

Proposition 4.4. _Let k be an even integer_ . _The space_ Ann _k_ ( _I_ + _, P_ ), _i_ . _e_ ., _the solutions f ∈P to the system_ 

(4.22) _f |k_ ( _T − I_ )[2] = 0 _and f |k_ ( _S_ + _I_ ) = 0 _,_ 

_is equal to_ 

(4.23) _ϕ_ 2 _Mk−_ 2(SL2(Z)) + _ϕ_ 0 _Mk_ (SL2(Z)) + _ϕ−_ 2 _Mk_ +2(SL2(Z)) _, where_ 

**==> picture [368 x 43] intentionally omitted <==**

_Proof_ . Suppose that _f ∈P_ is a solution to (4.22). The vector space spanned by _f_ , _f |kT_ , and _f |kTS_ is preserved by the action of _R_ , because _I, T, TS_ are a basis of _R/I_ + by part (2) of Proposition 3.9, and the remainder of the proof will consist of a careful study of this action. 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

54 

Set 

**==> picture [289 x 218] intentionally omitted <==**

Denote the above matrix by _M_ ( _τ_ ), and the column vectors by _H_ ( _τ_ ) and _G_ ( _τ_ ), so that _H_ ( _τ_ ) = _M_ ( _τ_ ) _G_ ( _τ_ ), and denote the matrices from (4.24) for the actions of _|kT_ and _|kS_ on _G_ by _TG_ and _SG_ , respectively. Then 

**==> picture [324 x 40] intentionally omitted <==**

and 

**==> picture [310 x 41] intentionally omitted <==**

In other words, 

**==> picture [361 x 50] intentionally omitted <==**

Therefore, _h_ 2 _∈Mk−_ 2(SL2(Z)) because of this invariance and since it has moderate growth (it is an element of _P_ ). It follows from (2.8) and the transformation properties of _h_ 1 that _h_ 1 _−[πi]_ 3 _[h]_[2] _[E]_[2] _[∈M][k]_[(][SL][2][(][Z][));][in][particular,] _[h]_[1][is] a quasimodular form of weight _k_ and depth at most 1 for SL2(Z). Similarly, _h_ 0 _−[πi]_ 6 _[h]_[1] _[E]_[2] _[ −][π]_ 36[2] _[h]_[2] _[E]_ 2[2] _[∈M][k]_[+2][(][SL][2][(][Z][)),][and] _[h]_[0][is][therefore][a][quasimodular] form of weight _k_ + 2 and depth at most 2 for SL2(Z). 

Thus we have shown the existence of modular forms _f_ 0 _∈Mk_ +2(SL2(Z)), _f_ 1 _∈Mk_ (SL2(Z)), and _f_ 2 _∈Mk−_ 2(SL2(Z)) such that _h_ 0 = _f_ 0 + _f_ 1 _E_ 2 + _f_ 2 _E_ 2[2][.] 

55 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Expanding and comparing with the last transformation law for _h_ 0 _|k_ +2 _S_ in (4.26), we deduce from the periodicity of _h_ 0, _h_ 1, and _h_ 2 that _h_ 1 = _−_[6] _π[i]_[(] _[f]_[1][ + 2] _[f]_[2] _[E]_[2][)] and _h_ 2 = _− π_[36][2] _[f]_[2][,][and][thus] 

**==> picture [212 x 23] intentionally omitted <==**

Hence _f_ lies in (4.23), and it is straightforward to verify that all elements of (4.23) satisfy the conditions in (4.22). Finally, the dimension assertion follows directly from (2.4). □ 

Proposition 4.5. _Let k be an even integer_ . _The space_ Ann _k_ ( _I−, P_ ), _i_ . _e_ ., _the space of solutions f ∈P to the system_ 

**==> picture [280 x 13] intentionally omitted <==**

_is equal to_ 

(4.28) _ψ_ 4 _Mk−_ 4(SL2(Z)) + _ψ_ 2 _Mk−_ 2(SL2(Z)) + _ψ_ 0 _Mk_ (SL2(Z)) _,_ 

_where_ 

**==> picture [353 x 29] intentionally omitted <==**

_ξ_ 4 = _U_[2] + _W_[2] _−_ 2 _V_[2] _and ξ_ 2 = _U_ + _W defined in terms of the theta functions in_ (2.9). _In particular_ , _the dimension of the space of solutions equals_ max[�] 0 _, ⌈[k][−]_ 4[2] _[⌉]_[+ 1][�][.] 

_Proof_ . As with the proof of Proposition 4.4, it is straightforward to use (2.11) and (2.17) to verify that all elements of (4.28) satisfy (4.27), as well as to deduce the dimension formula from (2.4). Thus we will show that any solution _f ∈P_ to (4.27) lies in (4.28). Set _h_ 0 := _f_ , _h_ 1 := _f |k_ ( _T − I_ ) _S_ , and _h_ 2 := _f |k_ ( _T − I_ ), from which it follows that 

**==> picture [372 x 40] intentionally omitted <==**

From this we see that _h_ 2 _|kT_ and _h_ 2 _|k_ ( _ST_[2] _S_ ) equal _h_ 2. Since _f ∈P_ , _h_ 2( _τ_ ) = _f_ ( _τ_ + 1) _− f_ ( _τ_ ) grows at most polynomially as Im( _τ_ ) _→∞_ , and the same is true for _h_ 2 _|kS_ = _h_ 1. Hence _h_ 2 _∈Mk_ (Γ0(2)), where Γ0(2) = _⟨T, ST_[2] _S⟩_ is the subgroup of matrices in SL2(Z) whose bottom-left entries are even. Furthermore, _h_ 2 _|k_ ( _I_ + _S_ + _ST_ ) = 0 and _h_ 0 satisfies the system 

**==> picture [285 x 12] intentionally omitted <==**

A solution to (4.29) is given by the function 

**==> picture [128 x 23] intentionally omitted <==**

56 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

as can be seen by inserting the transformation laws (2.17), and thus _h_ 0 _− g_ 0 _∈ Mk_ (SL2(Z)), since it satisfies the homogeneous version of (4.29) and inherits polynomial growth from _P_ and (2.16). 

Thus 

**==> picture [156 x 12] intentionally omitted <==**

where _h_ = _πi_[1] _[h]_[2] _[∈M][k]_[(Γ][0][(2)) satisfies] _[ h][|][k]_[(] _[I]_[+] _[S]_[+] _[ST]_[) = 0, and] _[ g][∈M][k]_[(][SL][2][(][Z][)).] We now invoke (2.13) and write _h_ uniquely as 

**==> picture [226 x 13] intentionally omitted <==**

where _f_ 1 _∈Mk_ (SL2(Z)), _f_ 2 _, f_ 3 _∈Mk−_ 2(SL2(Z)), _f_ 4 _, f_ 5 _∈Mk−_ 4(SL2(Z)), and _f_ 6 _∈Mk−_ 6(SL2(Z)). Using (2.11), we can compute the set of all solutions to the system _h|k_ ( _I_ + _S_ + _ST_ ) = _h|k_ ( _T − I_ ) = 0 in _Mk_ (Γ(2)). For instance, the latter condition alone forces _f_ 6 = _f_ 4 = 0 and _f_ 2 = _−_ 2 _f_ 3. We find that the space of solutions is _ξ_ 4 _Mk−_ 4(SL2(Z)) + _ξ_ 2 _Mk−_ 2(SL2(Z)), which then implies _f_ lies in (4.28). □ 

For small values of _k_ the solution spaces in Propositions 4.4 and 4.5 are small enough to rule out certain asymptotic behaviors. For example, the following lemma, which is used below to show various uniqueness statements, can be proved by direct computation of asymptotics as Im( _τ_ ) _→∞_ using _q_ -expansions (i.e., expansions in possibly fractional powers of _q_ = _e_[2] _[πiz]_ or _e_[2] _[πiτ]_ , where we allow polynomials in _z_ or _τ_ as coefficients). 

Lemma 4.6. _No nonzero f ∈_ Ann4( _I±, P_ ) _satisfies the bound f_ ( _τ_ ) = _o_ (1) _as_ Im( _τ_ ) _→∞ with −_ 1 _≤_ Re( _τ_ ) _≤_ 1. _Likewise_ , _no nonzero f ∈_ Ann12( _I±, P_ ) _satisfies the bound f_ ( _τ_ ) = _o_[�] _e[−]_[2] _[π]_[ Im(] _[τ]_[)][�] _as_ Im( _τ_ ) _→∞ with −_ 1 _≤_ Re( _τ_ ) _≤_ 1. 

Proposition 4.7. _Let k be an even integer_ . _The space_ Ann _k_ ( _I_[�] + _, P_ ), _i_ . _e_ ., _the solutions f ∈P to the system_ 

**==> picture [331 x 13] intentionally omitted <==**

_is equal to_ 

� � � (4.31) _ϕ_ 2 _Mk−_ 2(SL2(Z)) + _ϕ_ 0 _Mk_ (SL2(Z)) + _ϕ−_ 2 _Mk_ +2(SL2(Z)) _,_ 

_where_ 

**==> picture [368 x 34] intentionally omitted <==**

_Proof_ . Given a solution _f ∈P_ to (4.30), let 

**==> picture [250 x 15] intentionally omitted <==**

Using the fact that _I − STS_ = _S_ ( _I − T_ ) _S_ , one verifies that _g_ 0 _, g_ 1 _, g_ 2 satisfy the transformation law (4.24). As was shown in the proof of Proposition 4.4, 

57 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

_g_ 0 is consequently a quasimodular form of weight _k_ + 2 and depth at most 2 for SL2(Z). Thus, _g_ 0 _∈ E_ 2[2] _[M][k][−]_[2][(][SL][2][(][Z][)) +] _[ E]_[2] _[M][k]_[(][SL][2][(][Z][)) +] _[ M][k]_[+2][(][SL][2][(][Z][)).] It follows that _f_ = _g_ 0 _|kS_ lies in (4.31). The other aspects of the proof are straightforward to verify as above. □ 

Proposition 4.8. _Let k be an even integer_ . _The space_ Ann _k_ ( _I_[�] _−, P_ ), _i_ . _e_ ., _the solutions f ∈P to the system_ 

**==> picture [331 x 13] intentionally omitted <==**

_is equal to_ 

**==> picture [337 x 14] intentionally omitted <==**

_where_ 

**==> picture [202 x 14] intentionally omitted <==**

_In particular_ , _the dimension of the space of solutions equals_ max[�] 0 _, ⌈[k][−]_ 4[2] _[⌉]_[+ 1][�] . 

_Proof_ . For the same reasons as before, we again restrict our attention to showing that solutions _f ∈P_ to (4.32) lie in (4.33). Let _g_ = _f |k_ ( _S_ + _T − I_ ). We check that _g|kS_ = _g|kT_ = _g_ , and so _g ∈Mk_ (SL2(Z)) since it has moderate growth. Because 

**==> picture [130 x 14] intentionally omitted <==**

the function _h_ := _f − πi_[1] _[g][·L]_[ has moderate growth and satisfies the homogeneous] equations 

_h|k_ ( _S_ + _T − I_ ) = 0 and _h|kS_ ( _T_ + _I_ ) = 0 _,_ 

with the latter equation being a restatement of the second equation in (4.32) since _LS|_ 0( _T_ + _I_ ) = 0. Then _h_ is a modular form of weight _k_ for Γ(2), because 

**==> picture [194 x 14] intentionally omitted <==**

and 

**==> picture [154 x 14] intentionally omitted <==**

We complete the proof by arguing, as in the proof of Proposition 4.5, and again using (2.13), that these conditions force 

**==> picture [287 x 15] intentionally omitted <==**

4.3. _Uniqueness of K± and their transformation properties_ . The characterizations of Ann _k_ ( _I±, P_ ) in Section 4.2 can now be used to establish the uniqueness assertion in Theorem 4.3. Indeed, suppose _K_ ( _τ, z_ ) and _K[′]_ ( _τ, z_ ) are two kernels satisfying conditions (1)–(4). Then for fixed _z ∈_ H, the function _τ �→K±_ ( _τ, z_ ) _−K±[′]_[(] _[τ, z]_[)][is][annihilated][by] _[|][τ] d/_ 2 _[r]_[for][all] _[r][∈I][±]_[by][part][(2),] and it is holomorphic at all _τ ∈_ H by parts (1) and (3). Furthermore, it is in _P_ by part (4) combined with the following lemma (recall that _I ⊆I±_ ). By 

58 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

Lemma 4.6 the growth condition (4.21) forces _K±_ ( _τ, z_ ) _−K±[′]_[(] _[τ, z]_[)][to][vanish] identically, and hence uniqueness follows. 

Lemma 4.9. _Suppose f_ : H _→_ C _is holomorphic_ , _k is an even integer_ , _f |kr_ = 0 _for all r ∈I_ , _and τ �→_ ∆( _τ_ )( _j_ ( _τ_ ) _− j_ ( _z_ )) _f_ ( _τ_ ) _is in P for some fixed z ∈_ H. _Then f ∈P_ . 

_Proof_ . The function _f_ has moderate growth on _D_ , because 

**==> picture [106 x 17] intentionally omitted <==**

is bounded as _τ_ approaches any cusp from inside _D_ (specifically, ∆is a cusp form and _j_ has a pole at infinity). Now Part (2) of Proposition 4.2 with _h_ 1 = _h_ 2 = 0 shows that _f ∈P_ , as desired. □ 

Next we show that the kernels _K±_ ( _τ, z_ ) also satisfy modular functional equations in the variable _z_ . In order to do this, first we generalize the residue statements of part (3) of Theorem 4.3 to an action in the variable _z_ , in addition to _τ_ . Suppose first that _f_ is a meromorphic function on H, with at most simple poles. Then for any _α ∈_ SL2(Z) and _k ∈_ Z, 

(4.34) Res _τ_ = _τ_ 0( _f |kα_ )( _τ_ ) = _j_ ( _α, τ_ 0)[2] _[−][k]_ Res _τ_ = _ατ_ 0 _f_ ( _τ_ ) 

in terms of the factor of automorphy from (2.2). Therefore 

**==> picture [234 x 15] intentionally omitted <==**

since both sides are equal to Res _τ_ = _z j_ ( _α, z_ ) _[d/]_[2] _[−]_[2][�] _K|[τ] d/_ 2 _[α]_[�][(] _[τ, αz]_[).][This][allows] us to compute 

**==> picture [363 x 36] intentionally omitted <==**

for _α, β ∈_ SL2(Z). Of course these identities also hold with _K_ replaced by _K±_ . Combining them with (4.34), we see that part (3) of Theorem 4.3 generalizes to 

**==> picture [310 x 26] intentionally omitted <==**

for _α, β, γ ∈_ PSL2(Z), because 

**==> picture [347 x 95] intentionally omitted <==**

59 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Furthermore, for all _r ∈ R_ = C[PSL2(Z)] and _α ∈_ PSL2(Z), we have the residue formula 

**==> picture [332 x 26] intentionally omitted <==**

indeed, by linearity it suffices to verify this formula in the case that _r_ = _ι_ ( _r_ ) _[−]_[1] _∈_ PSL2(Z), in which case it follows from (4.36). 

Proposition 4.10. _Let K± be the kernels whose existence and uniqueness are guaranteed by Theorem_ 4.3. _Then_ 

**==> picture [99 x 14] intentionally omitted <==**

_for all r ∈ I_[�] _±_ . 

_Proof_ . Let _r ∈ I_[�] _±_ and consider the function _gr_ := _K±|[z]_ 2 _−d/_ 2 _[r]_[on][H] _[ ×]_[ H][.] Part (1) of Theorem 4.3 implies that all possible poles of _gr_ ( _τ, z_ ) in _τ_ lie at points _τ_ = _αz_ , where _α ∈_ SL2(Z). The residues at such points are computed by formula (4.37), and actually vanish since _φ±_ ( _α · ι_ ( _r_ )) = 0 by Proposition 3.11. Thus _τ �→ gr_ ( _τ, z_ ) is holomorphic, and it is in _P_ by Lemma 4.9 and part (4) of Theorem 4.3. Thus it vanishes by Lemma 4.6 and the bounds (4.21). □ 

4.4. _Proof of Theorem_ 4.3 _and kernel asymptotics_ . We can now write down the kernels in Theorem 4.3 explicitly. We claim that they are given by 

**==> picture [274 x 95] intentionally omitted <==**

in terms of the bases defined in Propositions 4.4 through 4.8, for certain coefficient matrices Υ[(] _±[d]_[)][(] _[τ, z]_[).][The entries of these matrices can be written with] denominators given by ∆( _τ_ )∆( _z_ )( _j_ ( _τ_ ) _−j_ ( _z_ )) when _d_ = 8 and ∆( _τ_ )∆( _z_ )[2] ( _j_ ( _τ_ ) _− j_ ( _z_ )) when _d_ = 24, in accordance with part (4) of Theorem 4.3, and numerators that are modular forms for SL2(Z) in _τ_ and _z_ . Specifically, the matrix Υ[(] + _[d]_[)] will have rows of weight _d/_ 2 + 2, _d/_ 2, and _d/_ 2 _−_ 2 in _τ_ and columns of weight 4 _− d/_ 2, 2 _− d/_ 2, and _−d/_ 2 in _z_ , while Υ[(] _−[d]_[)] will have rows of weight _d/_ 2, _d/_ 2 _−_ 2, and _d/_ 2 _−_ 4 in _τ_ and columns of weight 2 _− d/_ 2, _−d/_ 2, and _−_ 2 _− d/_ 2 in _z_ . (Note that although these weights can be negative, the numerator of each entry has positive weights when we use the denominator specified above.) By Propositions 4.4 through 4.8, these weights ensure that _K±_[(] _[d]_[)] _[|][τ] d/_ 2 _[r]_[=][0][for][all] 

60 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

_r ∈I±_ and _K±_[(] _[d]_[)] _[|][z]_ 2 _−d/_ 2 _[r]_[=][0][for][all] _[r][∈][I]_[�] _[±]_[,][as][required][by][Theorem][4.3][and] Proposition 4.10. 

The entries of the matrices Υ[(] _±[d]_[)][are][by][no][means][obvious,][but][they][are] uniquely determined by the list of required properties for _K±_[(] _[d]_[)][in][Theorem][4.3.] One can solve for them explicitly, with the following result. Let 

( _f−_ 2 _, f_ 0 _, f_ 2 _, . . . , f_ 14) = ( _E_ 10 _/_ ∆ _,_ 1 _, E_ 14 _/_ ∆ _, E_ 4 _, E_ 6 _, E_ 8 _, E_ 10 _,_ ∆ _, E_ 14) _,_ 

let Π _k_ 1 _,k_ 2 _,k_ 3 be the diagonal matrix diag( _fk_ 1 _, fk_ 2 _, fk_ 3), and let us abbreviate _jτ_ = _j_ ( _τ_ ), _jz_ = _j_ ( _z_ ), _jτ,z_ = _j_ ( _τ_ ) _− j_ ( _z_ ), and _N_ = 1728. Then we define 

**==> picture [356 x 187] intentionally omitted <==**

and 

**==> picture [316 x 56] intentionally omitted <==**

Note that the particular form in which we have written these matrices has no special significance beyond being fairly compact (and it does not make the denominators readily apparent). 

All that remains in the proof of Theorem 4.3 is to verify that these formulas work. Poles occur in the entries of Υ[(] _±[d]_[)][(] _[τ, z]_[)][only][from][dividing][by] _[j]_[(] _[τ]_[)] _[ −][j]_[(] _[z]_[).] Thus, the poles of these matrix entries in _τ_ are contained in the SL2(Z)-orbit of _z_ , and they are all simple poles unless _j[′]_ ( _z_ ) = 0. Because _j[′]_ = _−_ 2 _πiE_ 4[2] _[E]_[6] _[/]_[∆by] (2.6), that can happen only if _E_ 4( _z_ ) = 0 or _E_ 6( _z_ ) = 0. The Eisenstein series _E_ 4 and _E_ 6 have single roots on the SL2(Z)-orbits of _e_[2] _[πi/]_[3] and _i_ , respectively, and no other roots by [8, Proposition 5.6.5]; the function _j_ = 1728 _E_ 4[3] _[/]_[(] _[E]_ 4[3] _[−][E]_ 6[2][)] takes the values 0 and 1728 on these orbits. Using these facts, one can check that the matrices Υ[(] _±[d]_[)][(] _[τ, z]_[)][never][have][poles][in] _[τ]_[of][order][greater][than][one.] 

61 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

We can calculate residues by using the identity 

**==> picture [179 x 26] intentionally omitted <==**

for a holomorphic function _f_ on a neighborhood of _z_ , where we interpret the right side by continuity if _f_ ( _z_ ) = _j[′]_ ( _z_ ) = 0. We find that for both _d_ = 8 and 24, 

**==> picture [284 x 57] intentionally omitted <==**

For matrices _α, β ∈_ SL2(Z), 

**==> picture [358 x 111] intentionally omitted <==**

and 

using the SL2(Z)-automorphy properties of the matrix entries of Υ[(] _±[d]_[)][(] _[τ, z]_[).] 

Theorem 4.3 can now be straightforwardly verified from these formulas. The uniqueness was already shown in Section 4.3, we have seen that property (1) holds, and property (2) follows from Propositions 4.4 and 4.5 and the weights of the coefficients of _ϕk_ and _ψk_ . The residue property (3) follows from computing Res _τ_ = _z K_ +[(] _[d]_[)] _[|][τ] d/_ 2 _[α]_[as] 

**==> picture [369 x 120] intentionally omitted <==**

and Res _τ_ = _z K−_[(] _[d]_[)] _[|][τ] d/_ 2 _[α]_[as] 

for _α ∈{I, T, TS}_ . Finally, the membership in _P_ asserted in property (4) follows from the formulas by using _j_ ∆ _∈P_ , and (4.21) follows from a _q_ -expansion calculation. This completes the proof of Theorem 4.3. 

For the detailed analysis of the generating functions _F_ and _F_[‹] in Section 5, we will need to understand the non-decaying asymptotics of _K±_[(] _[d]_[)][(] _[τ, it]_[)][as] _t →∞_ with _t ∈_ R. To do so, we expand _K±_[(] _[d]_[)][(] _[τ, z]_[)][as][a][series][in][powers][of] _[e][πiz]_[,] 

62 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

whose coefficients are functions of _τ_ and polynomials in _z_ of degree at most 2, and we define _G±_[(] _[d]_[)][(] _[τ, z]_[)][to][be][the][sum][of][the] _[e][nπiz]_[terms][for] _[n][≤]_[0.][Then] _K±_[(] _[d]_[)][(] _[τ, it]_[) =] _[ G] ±_[(] _[d]_[)][(] _[τ, it]_[) +] _[ O]_[(] _[t]_[2] _[e][−][πt]_[)][as] _[t][ →∞]_[.] 

Explicit calculation shows that these functions can be expanded in _z_ as 

**==> picture [180 x 35] intentionally omitted <==**

where the coefficient functions _Gk,j,_[(] _[d]_[)] _±_[(] _[τ]_[)][are][polynomials][in] _[τ]_[,] _[E]_[2][(] _[τ]_[),] _[U]_[(] _[τ]_[),] _V_ ( _τ_ ), _W_ ( _τ_ ), _L_ ( _τ_ ), and _LS_ ( _τ_ ), and so in particular they lie in _P_ . Note that there are no terms with _j_ = 2 in _G±_[(] _[d]_[)][(] _[τ, z]_[), although such terms occur elsewhere] in these series expansions of _K±_[(] _[d]_[)][(] _[τ, z]_[).][In][addition,] 

**==> picture [56 x 18] intentionally omitted <==**

which will be important in Sections 5 and 6. We furthermore define _G_[(] _[d]_[)] = 12 � _G_ +( _d_ )[+] _[G] −_[(] _[d]_[)] � to correspond with _K_[(] _[d]_[)] , and set _Gk,j_[(] _[d]_[)][=][1] 2 � _Gk,j,_ ( _d_ ) +[+] _[G] k,j,_[(] _[d]_[)] _−_ � so that 

**==> picture [272 x 34] intentionally omitted <==**

We will need the following lemma in Section 5. 

Lemma 4.11. _Let_ 

� � (4.39) _n_ + _,τ_ = 0 _, n−,τ_ = 1 _, n_ + _,z_ = 2 _, n−,z_ = 1 _, n_[(8)] _τ_ = 2 _, and n_[(24)] _τ_ = 4 _. For each δ >_ 0 _and γ ∈_ PSL2(Z), _there exists a constant C_ = _Cγ,δ >_ 0 _such that for d ∈{_ 8 _,_ 24 _}_ , 

**==> picture [337 x 72] intentionally omitted <==**

_and_ 

**==> picture [309 x 34] intentionally omitted <==**

_for_ Im( _τ_ ) _,_ Im( _z_ ) _≥ δ with j_ ( _τ_ ) _̸_ = _j_ ( _z_ ). 

_Proof_ . The kernels _K±_[(] _[d]_[)] are annihilated by _I±_ under _|[τ] d/_ 2[,][and][one][can] check that the same is true for _G±_[(] _[d]_[)][.][Thus,][to][cover][all] _[γ][∈]_[PSL][2][(][Z][)][it][suffices] to check the cases _γ_ = _I_ , _T_ , or _TS_ , because they form a basis of _R/I±_ by Proposition 3.9. 

63 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

For each of these three cases, the explicit formulas for the kernels show that the expressions inside the absolute values on the left sides, when multiplied by ∆( _τ_ )∆( _z_ )( _j_ ( _τ_ ) _− j_ ( _z_ )), are finite sums of the form[�][2] _j_ =0 �2 _k_ =0 _[φ][jk]_[(] _[τ, z]_[)] _[τ][ j][z][k]_[,] where _φjk_ is a holomorphic function on H _×_ H satisfying _φjk_ ( _τ_ + 2 _, z_ ) = _φjk_ ( _τ, z_ ) = _φjk_ ( _τ, z_ + 2). The claims then follow from the form of the double power series expansion of _φjk_ ( _τ, z_ ) in _e[πiτ]_ and _e[πiz]_ , which can be shown by direct calculation to vanish to the asserted order in these exponentials. □ 

Note that the denominators of ∆( _τ_ )∆( _z_ )( _j_ ( _τ_ ) _− j_ ( _z_ )) are not an obstacle to computing asymptotics. For example, if _τ_ is fixed and _z_ = _it_ with _t ∈_ (0 _, ∞_ ), then ∆( _τ_ )∆( _it_ )( _j_ ( _τ_ ) _− j_ ( _it_ )) approaches _−_ ∆( _τ_ ) as _t →∞_ , and it is asymptotic to _−t[−]_[12] ∆( _τ_ ) as _t →_ 0 by modularity, as in the proof of Lemma 4.9. 

## 5. **Proof of the interpolation formula** 

5.1. _The continuation of F from D to_ H. Let _d_ be 8 or 24, and let _K_ and _K±_ be the kernels from Theorem 4.3 for this value of _d_ (we also suppress superscripts ( _d_ ) for _G_ and similar terms). As before, we identify radially symmetric functions of _x ∈_ R _[d]_ with functions of _r_ = _|x|_ . Analytic continuation will be important in both _τ_ and _r_ , and so we view _r_ as a complex variable. 

Using the kernel _K_ , we can now construct the generating function _F_ we need for Theorem 3.1. We start with the formal expression (4.19), which we decompose as _F_ ( _τ, r_ ) = _F_ 1( _τ, r_ ) + _F_ 2( _τ, r_ ), where 

**==> picture [365 x 26] intentionally omitted <==**

We have not yet addressed when the integral is defined. Part (1) of Theorem 4.3 shows that the poles of the integrand in _τ_ are constrained to SL2(Z)-translates of the imaginary axis. None of these translates intersects _D_ aside from the imaginary axis itself, which in fact does not contribute any poles since part (3) of Theorem 4.3 shows that _K_ ( _τ, it_ ) is holomorphic at _τ_ = _it_ and _τ_ = _i/t_ (as _φ_ ( _I_ ) = _φ_ ( _S_ ) = 0). Thus, poles are not an obstacle when _τ ∈D_ . 

To analyze the convergence of the integral in (5.1), we must understand how _K_ ( _τ, it_ ) behaves as _t →_ 0 or _t →∞_ . Inequality (4.40) (with _γ_ = _I_ ) in Lemma 4.11 shows that it decays exponentially in 1 _/t_ as _t →_ 0 (see also the paragraph after Lemma 4.11), while it grows at most exponentially as _t →∞_ because _K_ ( _τ, it_ ) = _G_ ( _τ, it_ ) + _O_ ( _t_[2] _e[−][πt]_ ). Therefore the integral in (5.1) is convergent for _τ ∈D_ and _r_ in some open set _O ⊆_ C containing all sufficiently large real numbers. More precisely, our analysis of _G_ ( _τ, it_ ) in Section 4.4 shows that it suffices to take _|r| >_ 0 for _d_ = 8 and _|r| > √_ 2 for _d_ = 24. Furthermore, _F_ 2( _τ, r_ ) is holomorphic as a function of either variable on these sets. (This is a general principle about integrals of analytic functions: by Morera’s theorem, it 

64 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

suffices to show that contour integrals vanish, and that reduces to the analyticity of the integrand by Fubini’s theorem.) 

Theorem 3.1 also involves the function _F_[‹] = ( _e[πir]_[2] _[τ] − F_ ) _|[τ] d/_ 2 _[S]_[=] _[ −][F]_[2] _[|][τ] d/_ 2 _[S]_ defined just above (4.5). Since _SD_ = _D_ and _−K|[τ] d/_ 2 _[S]_[=][1] 2[(] _[K]_[+] _[ −K][−]_[) =] _[K]_[�][,][we] may use (5.1) to write 

**==> picture [293 x 26] intentionally omitted <==**

for _τ ∈D_ and _r ∈O_ . 

We next analytically continue _r �→ F_ 2( _τ, r_ ) to an open neighborhood of R in C by breaking up the integral as follows. For _τ ∈D_ , _r ∈O_ , and fixed _p >_ 0 we decompose _F_ 2( _τ, r_ ) as 

**==> picture [308 x 12] intentionally omitted <==**

where 

**==> picture [359 x 159] intentionally omitted <==**

where _Gk,_ 0( _τ_ ) and _Gk,_ 1( _τ_ ) are as in (4.38). As noted above, the first two integrals are absolutely convergent because of the exponential decay in _z_ in (4.40) and (4.41) with _γ_ = _I_ . Thus both integrals define holomorphic functions for _r_ in a neighborhood of R in C. Furthermore, they are both averages of Gaussians, with the first weighted by _K_ ( _τ, it_ ) (which decays exponentially in 1 _/t_ as _t →_ 0 by (4.40), and hence damps the contributions of _e[−][πr]_[2] _[t]_ for _t_ small) and the second by _K_ ( _τ, it_ ) _−G_ ( _τ, it_ ) (which decays exponentially as _t →∞_ ). To analyze the Schwartz seminorms, we can use the identity 

**==> picture [253 x 24] intentionally omitted <==**

for _c ≥_ 0 and _t >_ 0, where we interpret the right side of (5.5) as 1 when _c_ = 0. It follows by differentiating under the integral sign and using (5.5) to bound the integrand that the first two integrals in (5.4) define Schwartz functions, and 

65 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

that for any fixed _k, ℓ ≥_ 0, the Schwartz seminorms 

**==> picture [266 x 33] intentionally omitted <==**

are bounded as _τ_ ranges over any fixed compact subset of _D_ . (Recall from Lemma 2.1 that it suffices to use radial seminorms.) Note that the uniformity in _τ_ makes use of (4.41) and (4.42), and not just our previous estimate _K_[(] _[d]_[)] ( _τ, it_ ) = _G_[(] _[d]_[)] ( _τ, it_ ) + _O_ ( _t_[2] _e[−][πt]_ ) as _t →∞_ , although that would suffice to analyze the case of _τ_ . 

The explicit evaluation of _F_ 2 _,_ high( _τ, r_ ) shows that it is in fact entire in _r_ , since the possible singularities at _r_[2] = _−_ 2 _k_ are compensated for by the vanishing of sin[�] _πr_[2] _/_ 2[�][2] at those points. Furthermore, for any fixed _k, ℓ ≥_ 0 the map _τ �→_ max _r∈_ R �� _rk drdℓ[ℓ][F]_[2] _[,]_[high][(] _[τ, r]_[)] �� is in _P_ since each _Gk,j ∈P_ . Formulas (5.3) and (5.4) accordingly serve as our definition of _F_ 2( _τ, r_ ), and in turn _F_ ( _τ, r_ ) = _e[πiτr]_[2] + _F_ 2( _τ, r_ ), for arbitrary _τ ∈D_ and _r ∈_ R. Note that although the integrals in (5.4) all depend on a parameter _p_ , their sum is independent of _p_ for large _r_ by construction and hence for all _r ∈_ R by analytic continuation. Aside from a technical point in the proof of Proposition 5.1 that requires two different choices of _p_ , this parameter will be fixed and hence suppressed from the notation (in Section 6 a similar construction uses the value _p_ = 1 _._ 01). Having defined _F_ 2( _τ, r_ ) for _τ ∈D_ , we next turn to its analytic continuation to the full upper half-plane H. The anticipated transformation laws (4.5) for _F_ can be restated via (5.1) as 

**==> picture [362 x 35] intentionally omitted <==**

In fact, we will use (5.6) to define the extension from _D_ to H, via Proposition 4.2. To satisfy the hypotheses of Proposition 4.2, we will need the following extension of _F_ 2 to an open neighborhood of the closure _D_ of _D_ : 

Proposition 5.1. _There exists an open subset D_ + _of_ H _containing D such that for each r_ , _the function τ �→ F_ 2( _τ, r_ ) _extends to a holomorphic function on D_ +, _which satisfies the recurrences_ (5.6) _whenever the left sides are defined_ . _Moreover_ , _r �→ F_ 2( _τ, r_ ) _is a Schwartz function for each τ_ , _and for any fixed k dℓ integers k, ℓ ≥_ 0 _the Schwartz seminorm_ max _r∈_ R ��� _r dr[ℓ][F]_[2][(] _[τ, r]_[)] ��� _is bounded as τ ranges over any compact subset of D_ +. 

_Proof_ . We first show the continuation to the right of Re( _τ_ ) = 1. The continuation to the left of Re( _τ_ ) = _−_ 1 is nearly identical, and those across the bottom two semicircles of the boundary of _D_ are drastically simpler (owing to the homogeneity of the second equation in (5.6) and the absence of poles as one crosses those boundaries). 

66 COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

**==> picture [292 x 241] intentionally omitted <==**

**----- Start of picture text -----**<br>
U [′] U<br>T [−] [1] SU [′] TSU<br>− 1 0 1<br>**----- End of picture text -----**<br>


Figure 5.1. The regions _U_ , _U[′]_ = _{τ ∈_ C : ~~_−_~~ _τ ∈U}_ , _TSU_ = _SU[′]_ , ¯ and _T[−]_[1] _SU[′]_ = _SU_ = _{τ ∈_ C : _−τ ∈ TSU}_ in the proof of continuation of _F_ 2( _τ, r_ ). The shaded region is the domain _D_ from (4.6), and _D_ , _U_ , _U[′]_ , _TSU_ , and _T[−]_[1] _SU[′]_ together form _D_ +. 

Let _U_ denote the interior of the closure of 

**==> picture [268 x 24] intentionally omitted <==**

Then its closure _U_ includes the line Re( _τ_ ) = 1 but intersects no other SL2(Z)translate of the imaginary axis (see Figure 5.1). For _τ ∈U_ and _|r|_ sufficiently large, define 

**==> picture [221 x 26] intentionally omitted <==**

i.e., by the same integral formula as in (5.1). It, too, has an analytic continuation to a neighborhood of R in C using the integral formulas in (5.4), for exactly the same reason as before. 

To relate _F[♯][F]_[2][,][we][will][examine][the][poles][of] _[K]_[(] _[τ, z]_[)][using][part][(3)] 2[and] of Theorem 4.3 and equation (4.37) (with the group algebra element _r_ in this equation given by _r_ = 1). For _τ ∈ U_ the only possible singularities of the integrand with _z_ = _it_ are at _z_ = _T[−]_[1] _τ_ or _z_ = _ST[−]_[1] _τ_ , with _τ_ on the left boundary of _U_ . For _α ∈_ PSL2(Z), there is a pole at _z_ = _ατ_ if and only if 

67 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

**==> picture [192 x 171] intentionally omitted <==**

**----- Start of picture text -----**<br>
i ( t 0 +  ε )<br>it 0 1 +  it 0<br>i ( t 0  − ε )<br>**----- End of picture text -----**<br>


Figure 5.2. A contour achieving analytic continuation for _τ_ near 1 + _it_ 0. 

_φ_ ( _α[−]_[1] ) _̸_ = 0, because _z_ = _ατ_ means _τ_ = _α[−]_[1] _z_ , and by (4.37) the residue is 

**==> picture [285 x 86] intentionally omitted <==**

Thus, there is no pole at _ST[−]_[1] _τ_ , because _φ_ ( _TS_ ) = 0. On the other hand, there is a pole with residue 1 _/_ (2 _π_ ) at _z_ = _T[−]_[1] _τ_ , because _φ_ ( _T_ ) = 1. We must account for this pole if we wish to cross the line Re( _τ_ ) = 1. 

To cross this line, we return to the integrals defining _F_ 2( _τ, r_ ) in (5.3) and (5.4), which are contour integrals along pieces of the imaginary axis in the variable _z_ = _it_ . Consider a point _it_ 0 on one of these contours; we wish to continue _τ �→ F_ 2( _τ, r_ ) from Re( _τ_ ) slightly less than 1 to a neighborhood of 1 + _it_ 0. As shown in Figure 5.2, to do so we can shift the integration in _z_ from the segment from _i_ ( _t_ 0 _− ε_ ) to _i_ ( _t_ 0 + _ε_ ) to the semicircle _z_ = _it_ 0 + _e[iθ] ε_ with _−π/_ 2 _≤ θ ≤ π/_ 2, where the radius _ε_ = _ε_ ( _t_ 0) is taken to be small enough that this semicircle remains inside _D_ ; it is at this point that we may need two different choices of _p_ (e.g., _p_ = 1 and _p_ = 2), so that we can ensure that _|p − t_ 0 _| > ε_ and thus _ip_ is either above or below this semicircle. The contours having been moved out of the way of the poles of the integrand, these integrals now give an expression for _F_ 2( _τ, r_ ) that is holomorphic for _T[−]_[1] _τ_ slightly to the left of the contour, in particular, for _τ_ in a ball of radius _ε/_ 2 around 1 + _it_ 0. We now claim that _F_ 2( _τ, r_ ) is a Schwartz function of _r_ whose Schwartz 

68 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

seminorms are bounded in the region _{τ ∈_ C : _|τ −_ 1 _− it_ 0 _| ≤ ε/_ 2 _}_ . Indeed, the contribution of the integral from the undeformed contour along the imaginary axis retains this property, just as it did for _τ ∈D_ in the comments following (5.5). Meanwhile, _K_ ( _τ, z_ ) is continuous and hence bounded in terms of _t_ 0 for such _τ_ and for _z_ on the deformed semicircle, which establishes the claimed seminorm bound, just as right after (5.5). 

Having shown the analytic continuation of _F_ 2( _τ, r_ ) past Re( _τ_ ) = 1 to an open subset of _U_ , we next claim that 

**==> picture [289 x 16] intentionally omitted <==**

on this common domain of definition. For sufficiently large _r_ , this identity follows from moving the deformed semicircles back into place and using Res _z_ = _τ −_ 1 _K_ ( _τ, z_ ) = 1 _/_ (2 _π_ ), and hence it holds for all _r ∈_ R by analytic continuation. 

Arguing similarly, one continues _τ �→ F_ 2( _τ, r_ ) across Re( _τ_ ) = _−_ 1 to the reflected region _U[′]_ = _{τ ∈_ C : _−τ_ ¯ _∈U}_ , as well as across the bottom semicircles ¯ _|τ ±_ 1 _/_ 2 _|_ = 1 _/_ 2 to _TSU_ and _T[−]_[1] _SU[′]_ = _{τ ∈_ C : _−τ ∈ TSU}_ . In particular, the integral (5.1) extends holomorphically for large _r_ to these last two domains, because part (3) of Theorem 4.3 shows there is no pole on those bottom semicircles. (Specifically, the residue of _K_ ( _τ, z_ ) at _τ_ = _γz_ is proportional to _φ_ ( _γ_ ), and _φ_ ( _STS_ ) = _φ_ ( _ST_ ) = _φ_[�] _ST[−]_[1][�] = _φ_[�] _ST[−]_[1] _S_[�] = 0; note also that _φ_ ( _TS_ ) = _φ_[�] _T[−]_[1] _S_[�] = 0, so there is no need to take care with inverses.) 

So far, we have seen how to analytically continue _τ �→ F_ 2( _τ, r_ ) to all of _D_ + := _D ∪U ∪U[′] ∪ TSU ∪ T[−]_[1] _SU[′]_ , and the boundedness of the Schwartz seminorms holds for the same reason as above. All that remains is to prove the recurrences (5.6). We begin with the first equation in (5.6), namely 

**==> picture [220 x 18] intentionally omitted <==**

whenever _τ, τ_ + 1 _, τ_ + 2 _∈D_ +. The set of such _τ_ is connected (it is the interior of the closure of _U[′] ∪ T[−]_[2] _U_ ), and so by analyticity it suffices to prove this identity when _r_ is sufficiently large and _τ_ + 2 _∈U_ , in which case _τ, τ_ + 1 _∈D_ . Then 

**==> picture [246 x 16] intentionally omitted <==**

by (5.7), and therefore 

**==> picture [364 x 89] intentionally omitted <==**

69 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Because _K_ ( _τ, it_ ) _|[τ] d/_ 2[(] _[T][−][I]_[)][2][= 0,][we][obtain] 

**==> picture [224 x 18] intentionally omitted <==**

which is the first identity in (5.6). The second identity states that 

**==> picture [130 x 16] intentionally omitted <==**

and it is proved almost exactly the same way. Because _D_ + is invariant under _S_ , the set of _τ_ such that _Sτ, STτ, ST_[2] _τ ∈D_ + is again connected (it is the same as the set of _τ_ such that _τ, Tτ, T_[2] _τ ∈D_ +). We can assume _ST_[2] _τ ∈ T[−]_[1] _SU[′]_ = _SU_ and _r_ is sufficiently large. Then _STτ, Sτ ∈D_ , and each of the three terms in _F_ 2( _τ, r_ ) _|[τ] d/_ 2 _[S]_[(] _[T][−][I]_[)][2][can][be][computed][using][the][integral][(5.1)][when] _[r]_[is][large] enough. Thus, the second identity follows from _K_ ( _τ, it_ ) _|[τ] d/_ 2 _[S]_[(] _[T][−][I]_[)][2][= 0.] □ 

We conclude this subsection with some implications of Proposition 5.1 and both parts of Proposition 4.2. 

Corollary 5.2. _The function τ �→ F_ 2( _τ, r_ ) _extends to a holomorphic function on_ H _satisfying the identities_ 

**==> picture [354 x 18] intentionally omitted <==**

_and consequently F_ = _F_ 1 + _F_ 2 _extends to a holomorphic function on_ H _satisfying_ (4.5); _in particular_ , _conditions_ (1) _and_ (5) _of Theorem_ 3.1 _hold with F_[‹] = ( _e[πiτ][|][x][|]_[2] _− F_ ) _|[τ] d/_ 2 _[S]_[.] _[Furthermore]_[,] _[condition]_[(3)] _[of][Theorem]_[3.1] _[holds][if][and][only] if_ max _r∈_ R �� _rk drdℓ[ℓ][F]_[2][(] _[τ, r]_[)] �� _has moderate growth on D_ . 

Of course moderate growth on _D_ is equivalent to that on _D_ , by continuity. 

_Proof_ . The extension and the identities in (5.8) follow immediately from part (1) of Proposition 4.2, with _f_ ( _τ_ ) = _F_ 2( _τ, r_ ), _h_ 1 = _−e[πir]_[2] _[τ] |[τ] d/_ 2[(] _[T][−][I]_[)][2][,][and] _h_ 2 = 0. Equation (4.5) is a restatement of condition (5) of Theorem 3.1, since we have defined _F_[‹] = ( _e[πir]_[2] _[τ] − F_ ) _|[τ] d/_ 2 _[S]_[.][As for condition (3) of Theorem 3.1,][the] corresponding estimate for _F_ 2, namely that max _r∈_ R �� _rk drdℓ[ℓ][F]_[2][(] _[τ, r]_[)] �� has moderate growth on H, implies those for _F_ ( _τ, r_ ) = _e[πir]_[2] _[τ]_ + _F_ 2( _τ, r_ ) and _F_[‹] = _−F_ 2 _|[τ] d/_ 2 _[S]_[.] (Here we have used that _e[πir]_[2] _[τ]_ and all its derivatives with respect to _r_ have moderate growth in _τ_ , uniformly in _r_ , which follows from (5.5).) To reduce the moderate growth to _D ⊆_ H, we can apply part (2) of Proposition 4.2 with _f_ ( _τ_ ) = _r[k] dr[d][ℓ][ℓ][F]_[2][(] _[τ, r]_[),] _[h]_[1][=] _[−][r][k] dr[d][ℓ][ℓ][e][πir]_[2] _[τ][|][τ] d/_ 2[(] _[T][−][I]_[)][2][,][and] _[h]_[2][=][0.][For][fixed] _r ∈_ R the bound (4.12) then shows moderate growth in _τ_ with constants coming from the Schwartz seminorms of _F_ 2( _τ, r_ ) and _h_ 1, and the final statement follows by maximizing over _r ∈_ R. □ 

70 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

5.2. _Proof of Theorem_ 1.7. The interpolation formula (1.4) will follow from Theorem 3.1 once we verify all the latter’s hypotheses. The radial hypothesis (2) holds by construction, and hypotheses (1) and (5) were just demonstrated in Corollary 5.2, which also reduced hypothesis (3) to checking the moderate growth of max _r∈_ R �� _rk drdℓ[ℓ][F]_[2][(] _[τ, r]_[)] �� for _τ ∈ D_ . Since the seminorm boundedness assertion in Proposition 5.1 gives the boundedness of max _r∈_ R �� _rk drdℓ[ℓ][F]_[2][(] _[τ, r]_[)] �� for _τ_ in any fixed compact subset of _D_ , it further suffices to verify the moderate growth for _τ_ lying in a neighborhood in _D_ of one of its cusps. Thus to finish the proof of Theorem 1.7 we will show that 

**==> picture [352 x 33] intentionally omitted <==**

and that there is an absolute constant _A >_ 0 such that 

**==> picture [280 x 18] intentionally omitted <==**

and 

**==> picture [286 x 18] intentionally omitted <==**

as Im( _τ_ ) _→∞_ with _−_ 1 _≤_ Re( _τ_ ) _≤_ 1. Indeed, (5.10) and (5.11) are stronger than hypothesis (4) and the concluding statement in Theorem 3.1, which allows us to deduce _n_ 0 = 2 in _d_ = 24 dimensions. 

The fundamental domain _D_ has four cusps, namely _−_ 1, 0, 1, and _∞_ (see Figure 4.1). Neighborhoods of these cusps are respectively parametrized by the following elements of SL2(Z) acting on _τ_ with large imaginary part in the following strips: _T[−]_[1] _S_ applied to _−_ 1 _≤_ Re( _τ_ ) _≤_ 0; _S_ applied to _−_ 1 _≤_ Re( _τ_ ) _≤_ 1; _TS_ applied to 0 _≤_ Re( _τ_ ) _≤_ 1; and _I_ applied to _−_ 1 _≤_ Re( _τ_ ) _≤_ 1. Since factors of automorphy do not affect moderate growth by (4.4), assertion (5.9) is _k dℓ_ equivalent to the moderate growth of max _r∈_ R ��� _r dr[ℓ]_[(] _[F]_[2] _[|][τ] d/_ 2 _[γ]_[)(] _[τ, r]_[)] ��� for each of these group elements _γ_ and _τ_ with large imaginary part in its corresponding strip. Alternatively, since the corresponding seminorm growth assertion holds for _F_ 1( _τ, r_ ) = _e[πiτr]_[2] , for each of these _γ_ it is equivalent to replace _F_ 2 by _F_ in this last assertion. For the rest of this subsection we thus assume 

**==> picture [170 x 12] intentionally omitted <==**

Our key tool is a contour shift very similar to the proof of [53, Proposition 2]. For _|r|_ and Im( _τ_ ) both sufficiently large, we write the factor sin[�] _πr_[2] _/_ 2[�][2] in terms of complex exponentials, incorporate them into the integrand from (5.1), 

71 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

and set _z_ = _it_ to obtain 

**==> picture [338 x 60] intentionally omitted <==**

where all the contours are vertical rays. We now claim that a shift to the contours _α−_ 1, _α_ 0, _α_ 1, and _α∞_ shown in Figure 5.3 yields 

**==> picture [349 x 108] intentionally omitted <==**

Specifically, we must shift the contours involving _K_ ( _τ, z −_ 1) and _K_ ( _τ, z_ + 1), and the only poles that can intervene in this contour shift are the poles of _z �→K_ ( _τ, z ±_ 1) at _z_ = _τ_ , with residues 

**==> picture [124 x 24] intentionally omitted <==**

by part (3) of Theorem 4.3. When Re( _τ_ ) _>_ 0, we obtain a contribution from _K_ ( _τ, z −_ 1) at _z_ = _τ_ , while _K_ ( _τ, z_ +1) has no pole at _z_ = _τ −_ 1; when Re( _τ_ ) _<_ 0, we obtain a contribution from _K_ ( _τ, z_ + 1) at _z_ = _τ_ , while _K_ ( _τ, z −_ 1) has no pole at _z_ = _τ_ + 1; finally, when Re( _τ_ ) = 0 both contour shifts contribute half as much (alternatively, this case follows by continuity). In each case, the residues cancel the _e[πir]_[2] _[τ]_ term from _F_ ( _τ, r_ ) = _e[πir]_[2] _[τ]_ + _F_ 2( _τ, r_ ) and we obtain (5.12). We can rewrite the last integrand in (5.12) using 

**==> picture [258 x 105] intentionally omitted <==**

72 COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

**==> picture [365 x 173] intentionally omitted <==**

**----- Start of picture text -----**<br>
α∞<br>6 i/ 5<br>STα− 1 ST [−] [1] α 1<br>α− 1 α 0 α 1<br>− 1 − 1<br>1+6 i/ 5 − 1+6 i/ 5<br>− 1 0 1 − 1 0 1<br>**----- End of picture text -----**<br>


Figure 5.3. The contours _α−_ 1, _α_ 0, _α_ 1, _α∞_ , _STα−_ 1, and _ST[−]_[1] _α_ 1 superimposed on the fundamental domain _D_ shown in Figure 4.1. All four contours on the left share a common terminus at 6 _i/_ 5, with _α−_ 1, _α_ 0, and _α_ 1 ending there and _α∞_ starting there, while those on the right go from _i∞_ to _−_ 1 _/_ ( _±_ 1 + 6 _i/_ 5). 

by Proposition 4.10, the definition of _I_[�] _±_ from (3.15), and (4.20). Thus, 

**==> picture [349 x 89] intentionally omitted <==**

If we instead start with formula (5.2) for _F_[‹] = _−F_ 2 _|[τ] d/_ 2 _[S]_[,][or][with][(5.1)][for] _F_ 2 _|[τ] d/_ 2 _[TS]_[or] _[F]_[2] _[|][τ] d/_ 2 _[T][ −]_[1] _[S]_[,][then][no][poles][are][encountered][in][these][contour][shifts,] again because of the residue formula from part (3) of Theorem 4.3. Thus after a change of variables (5.13) generalizes to 

**==> picture [29 x 12] intentionally omitted <==**

**==> picture [281 x 119] intentionally omitted <==**

73 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

where (Φ _, γ_ ) is one of the four pairs 

**==> picture [284 x 33] intentionally omitted <==**

and we assume _−_ 1 _≤_ Re( _τ_ ) _≤_ 1 and Im( _τ_ ) is large. Note that these pairs are exactly the cases we must analyze to treat the four cusps of _D_ . Since 

**==> picture [333 x 23] intentionally omitted <==**

estimates on the first two kernels in (5.15) are provided in (4.42), and estimates on the last two kernels are provided in (4.40). 

Though its derivation initially assumed _|r|_ large, formula (5.14) actually gives an analytic continuation to all _r ∈_ R, as can be seen from (4.40) and (4.42), which show that each of its four integrals is absolutely convergent and can be differentiated under the integral sign. In particular, letting 

**==> picture [112 x 26] intentionally omitted <==**

we have 

**==> picture [363 x 121] intentionally omitted <==**

Claims (5.9)–(5.11) are now reduced to bounding the four integrals in (5.17). Each of these four contours in (5.17) lies above Im( _z_ ) = 1 _/_ 3, and consists of a semi-infinite ray along the imaginary axis (possibly) together with a compact curve in H (see Figure 5.3). Thus for Im( _τ_ ) sufficiently large the only SL2(Z)translates of _τ_ near any of these contours are _τ −_ 1, _τ_ , and _τ_ +1, which can only possibly contribute poles for _z_ on the imaginary axis portion of the contour. 

We shift the contours (if necessary) to keep _z_ at distance at least 1 _/_ 4 from any of these potential poles, in particular by taking the integration over _C_ 1 _∪ C_ 2 _∪ C_ 3, where _C_ 1 runs along the compact curve and the imaginary axis between _i_ and _i_ (Im( _τ_ ) _−_ 1 _/_ 4), _C_ 2 is a contour between _i_ (Im( _τ_ ) _−_ 1 _/_ 4) and _i_ (Im( _τ_ ) + 1 _/_ 4) keeping distance at least 1 _/_ 4 from any SL2(Z)-translate of _τ_ , and _C_ 3 runs along the imaginary axis between _i_ (Im( _τ_ ) + 1 _/_ 4) and _∞_ (see Figure 5.4). 

74 COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

**==> picture [365 x 198] intentionally omitted <==**

**----- Start of picture text -----**<br>
C 3 C 3<br>C 2<br>τ − 1 τ τ + 1 τ − 1 C 2 τ<br>C 1 C 1<br>− 1 0 1 − 1 0 1<br>**----- End of picture text -----**<br>


Figure 5.4. The contours _C_ 1, _C_ 2, and _C_ 3 (shown here for _STα−_ 1) keep distance at least 1 _/_ 4 from any Z-translate of _τ_ . 

Next we use (5.16) with the estimates (4.40) and (4.42) from Lemma 4.11 to bound the kernel factors by positive linear combinations of terms of the form 

**==> picture [123 x 34] intentionally omitted <==**

with the integers _Bτ_ and _Bz_ coming from the exponents on the right sides of those bounds. We claim this last expression is itself bounded by a constant multiple of 

**==> picture [89 x 33] intentionally omitted <==**

for Im( _z_ ) _≥_ 1 _/_ 3 and sufficiently large Im( _τ_ ). Indeed, writing _j_ ’s _q_ -expansion (2.5) as 

**==> picture [213 x 14] intentionally omitted <==**

where _J_[�] ( _u_ ) =[�] _n≥_ 1 _[c][j]_[(] _[n]_[)] _[u][n]_[,][we][see][that] _[J]_[�] _[′]_[(] _[u]_[) =] _[ O]_[(1)][as] _[|][u][| →]_[0][and][hence] 

**==> picture [330 x 30] intentionally omitted <==**

which is ( _e_[2] _[πiz] − e_[2] _[πiτ]_ )( _e[−]_[2] _[πi]_[(] _[τ]_[+] _[z]_[)] + _O_ (1)) for Im( _τ_ ) _,_ Im( _z_ ) _≥_ 1 _/_ 3. Furthermore, the product formula for ∆implies that _|_ ∆( _z_ ) _| ≫|e_[2] _[πiz] |_ for Im( _z_ ) _≥_ 1 _/_ 3, where _≫_ indicates inequality up to a positive constant factor. Hence for sufficiently large Im( _τ_ ), the _O_ (1) term is less than half the _e[−]_[2] _[πi]_[(] _[τ]_[+] _[z]_[)] to which it is added, so _|_ ∆( _τ_ )∆( _z_ )( _j_ ( _τ_ ) _− j_ ( _z_ )) _| ≫|e_[2] _[πiτ] − e_[2] _[πiz] |_ , and the claim follows. 

75 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

To deal with the functions _ek,ℓ_ appearing in (5.17), we note that for each _k_ and _ℓ_ , there exists a constant _A_ such that 

**==> picture [122 x 33] intentionally omitted <==**

and the same holds if _z_ is replaced with _−_ 1 _/z_ , 1 _−_ 1 _/z_ , or _−_ 1 _−_ 1 _/z_ on the left side of the inequality (this follows from (5.5) and Im( _−_ 1 _/z_ ) = Im( _z_ ) _/|z|_[2] ). We can assume that _A ≥_ 0 because Im( _z_ ) is bounded away from 0. We have thus reduced the verification of (5.9)–(5.11) to estimates for large Im( _τ_ ) of the three integrals 

**==> picture [265 x 34] intentionally omitted <==**

for _j_ = 1 _,_ 2 _,_ 3, where _A_ is a positive integer depending on _k_ and _ℓ_ . In all cases 

**==> picture [156 x 11] intentionally omitted <==**

by (4.39). 

For _z ∈ C_ 1, the denominator _|e_[2] _[πiτ] − e_[2] _[πiz] |_ in (5.18) is at least a constant multiple of _|e_[2] _[πiz] |_ , and 

**==> picture [268 x 31] intentionally omitted <==**

which is _O_[�] _e[−][π]_[(] _[B][τ]_[+] _[B][z][−]_[2) Im(] _[τ]_[)] _|τ |[A]_[+1][�] ; note that in the displayed formula above, the term 1 inside the parentheses accounts for the portion of the contour below imaginary part 1. Next, let _z ∈ C_ 2, which keeps distance at least 1/4 from all integral translates of _τ_ , but has imaginary part within 1 _/_ 4 of Im( _τ_ ); that is, 

**==> picture [302 x 24] intentionally omitted <==**

The image of this last region under the map _w �→ e_[2] _[πiw]_ is compact but omits 1, and hence is bounded away from 1. It follows that the denominator _|e_[2] _[πiτ] − e_[2] _[πiz] |_ = _e[−]_[2] _[π]_[ Im(] _[τ]_[)] _|_ 1 _− e_[2] _[πi]_[(] _[z][−][τ]_[)] _|_ is at least some constant multiple of _e[−]_[2] _[π]_[ Im(] _[τ]_[)] . Consequently, 

**==> picture [156 x 14] intentionally omitted <==**

Finally, for _z ∈ C_ 3 the denominator satisfies _|e_[2] _[πiτ] − e_[2] _[πiz] | ≫|e_[2] _[πiτ] |_ , and the fact that _Bz ≥_ 1 allows us to show 

**==> picture [218 x 45] intentionally omitted <==**

76 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

Combined, _I_ 1( _τ_ ) + _I_ 2( _τ_ ) + _I_ 3( _τ_ ) = _O_[�] _e[−][π]_[(] _[B][τ]_[+] _[B][z][−]_[2) Im(] _[τ]_[)] _|τ |[A]_[+1][�] . Thus (5.9) follows, since _Bτ_ + _Bz_ = 2 in all cases in (4.40) (recall (5.16)). Finally, the estimates (4.42) imply (5.10) (with _Bτ_ + _Bz_ = 3) and (5.11) (with _Bτ_ + _Bz_ = 5), which completes the proof of Theorem 1.7. 

5.3. _Proof of Theorem_ 1.9. The following lemma is a direct consequence of applying Lemma 4.6 to the eigenfunctions _g ±_ � _g_ of _|d/_ 2 _S_ : 

**==> picture [318 x 66] intentionally omitted <==**

_and g_ ( _τ_ ) _,_ � _g_ ( _τ_ ) = _o_[�] _e[−]_[2] _[π]_[(] _[n]_[0] _[−]_[1) Im(] _[τ]_[)][�] _as_ Im( _τ_ ) _→∞ with −_ 1 _≤_ Re( _τ_ ) _≤_ 1, _then g_ = � _g_ = 0. 

Recall that the conditions of Theorem 3.1 for _F_ ( _τ, x_ ) and _F_[‹] ( _τ, x_ ) were shown to hold in the previous subsection. Therefore _F_ ( _τ, x_ ) and _F_[‹] ( _τ, x_ ) have the form (3.1) and (3.2), and it follows that they and their partial derivatives of all orders in _x_ are _o_[�] _e[−]_[2] _[π]_[(] _[n]_[0] _[−]_[1) Im(] _[τ]_[)][�] as Im( _τ_ ) _→∞_ , for any fixed _x_ . Furthermore, for any fixed _x_ , the functions _F_ ( _τ, x_ ) and _F_[‹] ( _τ, x_ ) satisfy the first two equations in (5.19), and an inhomogeneous variant of the third, in which the right side is replaced by _e[πiτ][|][x][|]_[2] . For _m ≥ n_ 0 and _|x|_ = _√_ 2 _m_ , the pair of functions _g_ ( _τ_ ) = _F_[�] _τ, √_ 2 _m_[�] _− e_[2] _[πimτ]_ and � _g_ ( _τ_ ) = _F_[‹][�] _τ, √_ 2 _m_[�] satisfies (5.19), since _e_[2] _[πimτ]_ is periodic. Thus the lemma shows _g_ and _g_ � are identically zero, i.e., 

**==> picture [214 x 18] intentionally omitted <==**

In terms of the coefficients of the Fourier series expansion (1.6), we deduce for _m, n ≥ n_ 0 that _an_ � _√_ 2 _m_[�] = _δn,m_ and _bn_ � _√_ 2 _m_[�] = � _an_ � _√_ 2 _m_[�] =[�] _bn_ � _√_ 2 _m_[�] = 0. Next consider the radial derivatives (i.e., derivatives with respect to _r_ = _|x|_ ) of equations (1.8)–(1.10), which again have unique solutions for any fixed _x_ by the same logic as above. Suppose _n, m ≥ n_ 0. At _|x|_ = _√_ 2 _m_ we similarly deduce that _[∂F] ∂r_ � _τ, √_ 2 _m_[�] = 2 _πi√_ 2 _mτe_[2] _[πimτ]_ and _[∂] ∂rF_[‹] � _τ, √_ 2 _m_[�] = 0, from which we obtain _b[′] n_ � _√_ 2 _m_[�] = _δn,m_ and _a[′] n_ � _√_ 2 _m_[�] = � _an[′]_[�] _[√]_ 2 _m_[�] =[�] _bn[′]_[�] _[√]_ 2 _m_[�] = 0. Applying the Fourier transform _Fx_ in _x_ and replacing _τ_ with _−_ 1 _/τ_ in equations (1.8)–(1.10) shows that if ( _F_ ( _τ, x_ ) _, F_[‹] ( _τ, x_ )) is a solution to these three equations, then so is ( _FxF_[‹] ( _τ, x_ ) _, FxF_ ( _τ, x_ )). Applying the lemma to the difference of these two solutions shows that _F_[‹] ( _τ, x_ ) = _FxF_ ( _τ, x_ ). In terms of � the Fourier series (1.6) and (1.7), _an_ = � _an_ and[�] _bn_ =[�] _bn_ . This shows that (1.4) is in fact inverse to the map in the statement of Theorem 1.9. The image of the latter map is contained in _S_ (N)[4] because of the decay of Schwartz functions, and the image of the inverse map is a radial Schwartz function because the radial 

77 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

seminorms of the interpolation basis grow at most polynomially by Theorem 3.1. This completes the proof of Theorem 1.9. 

5.4. _Integral formulas for the interpolation basis_ . We can now prove integral formulas for the interpolation basis, which generalize the formulas for the sphere packing auxiliary functions from [53, 15]. These formulas are not needed to prove the interpolation theorem or universal optimality, but they are of interest in their own right, and they help clarify the relationship with the sphere packing constructions. 

We begin by noting that for _z_ in any fixed compact subset of H, whenever Im( _τ_ ) is sufficiently large the kernels can be expanded as 

**==> picture [331 x 26] intentionally omitted <==**

and 

**==> picture [331 x 26] intentionally omitted <==**

for some functions _αn_ , _βn_ , _α_ � _n_ , and _β_[�] _n_ that depend only on the dimension _d ∈{_ 8 _,_ 24 _}_ . The existence of expansions of these forms is ensured by parts (2) and (4) of Theorem 4.3. To obtain the explicit expansions, we use the _q_ -series in _τ_ for the quasimodular forms appearing in the explicit constructions of _K_ and _K_[�] , as well as the analogous expansions of _L_ and _LS_ , and we write 

**==> picture [124 x 31] intentionally omitted <==**

to deal with the factor of _j_ ( _τ_ ) _− j_ ( _z_ ) in the denominator. (Note that 1 _/j_ ( _τ_ ) has an expansion in terms of positive powers of _e_[2] _[πiτ]_ .) 

Proposition 5.4. _For d ∈{_ 8 _,_ 24 _}_ , _the interpolation basis functions from Theorem_ 1.7 _satisfy_ 

_and_ 

**==> picture [200 x 66] intentionally omitted <==**

_whenever r_[2] _>_ 2 _n_ , _and_ 

_and_ 

**==> picture [200 x 66] intentionally omitted <==**

_whenever r_[2] _>_ 0 _for d_ = 8, _and whenever r_[2] _>_ 2 _for d_ = 24. 

78 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

In other words, the interpolation basis functions are integral transforms of the coefficients in the series expansions of _K_ and _K_[�] . As usual, one can meromorphically continue the integrals in _r_ by removing the non-decaying terms from the _q_ -expansion of the integrand and handling them separately. Specifically, one can show (using the proof of Proposition 5.4 and the explicit formulas for the kernels _K_ and _K_[�] ) that the coefficients have expansions of the form 

**==> picture [353 x 125] intentionally omitted <==**

� for some constants _αℓ,m,n_ , _βℓ,m,n_ , _αℓ,m,n_ , and _β_[�] _ℓ,m,n_ , where _m_ 0 = 0 for _d_ = 8 and _m_ 0 = _−_ 2 for _d_ = 24. However, we will not need these expansions. 

_Proof of Proposition_ 5.4. As in (3.6) and (3.7), we can write the basis functions as integrals involving the generating functions _F_ and _F_[‹] . We begin with _F_[‹] , for which the subsequent analysis is a little simpler. For any _y >_ 0, the analogues of (3.6) and (3.7) for � _an_ and[�] _bn_ are 

**==> picture [347 x 129] intentionally omitted <==**

which holds for _τ ∈D_ and _|r|_ sufficiently large (specifically, _r_[2] _>_ 0 when _d_ = 8 and _r_[2] _>_ 2 when _d_ = 24). We would like to use the formulas 

**==> picture [348 x 30] intentionally omitted <==**

and 

**==> picture [338 x 29] intentionally omitted <==**

79 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

**==> picture [144 x 95] intentionally omitted <==**

**----- Start of picture text -----**<br>
−<br>1 +  iy iy<br>z − 1 z<br>− 1 +  i i<br>**----- End of picture text -----**<br>


Figure 5.5. Contour shift when Im( _z_ ) _>_ 1. 

which hold for sufficiently large _y_ (depending on _z_ ) because of the series expansions (5.20) and (5.21). Before we can use these formulas, we must check whether there is a single choice of _y_ that works for all _z_ on the imaginary axis. Fortunately, any _y ≥_ 1 will work. Specifically, it follows from the residue formulas in part (3) of Theorem 4.3 that _τ �→ K_[�] ( _τ, z_ ) has no poles at _z_ , _−_ 1 _/z_ , _z ±_ 1, or _−_ 1 _/z ±_ 1. In particular, if _z_ is on the imaginary axis, then this function is holomorphic for Im( _τ_ ) _≥_ 1 and _−_ 1 _≤_ Re( _τ_ ) _≤_ 1. Therefore the contour integral of the integrands in (5.26) and (5.27) around the rectangle with vertex set _{−_ 1 + _iy_ , _iy_ , _iy[′]_ , _−_ 1 + _iy[′] }_ is zero for any _y, y[′] ≥_ 1. The contributions from the vertical sides cancel since the integrand is invariant under _τ �→ τ_ + 1, which proves that the integrals in (5.26) and (5.27) are independent of _y_ as long as _y ≥_ 1. 

Now we substitute (5.25) into (5.23) and (5.24) for an arbitrary choice of _y ≥_ 1. By the Fubini-Tonelli theorem we can interchange the order of integration. (To prove absolute convergence of the iterated integral, we can use inequalities (4.40) and (4.41) from Lemma 4.11 with _γ_ = _I_ to obtain bounds on the integrand as _t →_ 0 or _t →∞_ that are uniform in _τ_ . Again we need _r_[2] _>_ 0 when _d_ = 8 and _r_[2] _>_ 2 when _d_ = 24, because of the behavior of _G±_[(] _[d]_[)] in these cases.) When we do so and apply (5.26) and (5.27), we arrive at the desired formulas for � _an_ and[�] _bn_ in terms of _α_ � _n_ and _β_[�] _n_ . 

The case of _an_ and _bn_ involves two complications. The function _τ �→K_ ( _τ, z_ ) has no poles at _z_ , _−_ 1 _/z_ , or _−_ 1 _/z ±_ 1, but it has poles at _z_ + 1 and _z −_ 1 with residues _−_ 1 _/_ (2 _π_ ) and 1 _/_ (2 _π_ ), respectively. Furthermore, we must account for the _e[πiτr]_[2] term in (5.1), which says that 

**==> picture [314 x 26] intentionally omitted <==**

as long as _τ ∈D_ and _r_ satisfies _r_[2] _>_ 0 when _d_ = 8 and _r_[2] _>_ 2 when _d_ = 24. The _e[πiτr]_[2] term will turn out to cancel the contributions from the poles. 

80 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

We begin by analyzing the effects of the poles. As above, 

**==> picture [295 x 29] intentionally omitted <==**

and 

**==> picture [273 x 29] intentionally omitted <==**

when _z_ is on the imaginary axis and _y_ is sufficiently large. If Im( _z_ ) _<_ 1, then we can shift the contour in these integrals for _αn_ and _βn_ to _y_ = 1, as in the case of _α_ � _n_ and _β_[�] _n_ , because the integrand is holomorphic (since _τ �→K_ ( _τ, z_ ) has no poles at _−_ 1 _/z_ and _−_ 1 _/z ±_ 1). We may and shall ignore the case of _z_ = _i_ , since it has measure zero in the integrals for _an_ and _bn_ and the integrand is not singular there. If Im( _z_ ) _>_ 1, then the integrand has poles at _z −_ 1 and _z_ . If we shift the contour to _y_ = 1 by passing to the right of these poles, as in Figure 5.5, then this contour shift contributes a residue from integrating the terms involving _K_ ( _τ_ + 1 _, z_ ) clockwise around the pole at _z_ . Thus, we obtain the formulas 

**==> picture [359 x 80] intentionally omitted <==**

and 

for Im( _z_ ) _>_ 1 (note that the terms coming from the poles are the dominant terms in the first two asymptotic expansions listed in (5.22)). 

Now substituting (5.28) into (3.6) and (3.7) and interchanging the order of integration yields 

**==> picture [273 x 90] intentionally omitted <==**

and 

**==> picture [276 x 91] intentionally omitted <==**

81 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

As above, the estimates (4.40) and (4.41) imply absolute convergence for the original integrals, and then the Fubini-Tonelli theorem shows that the interchanged integrals converge absolutely and the interchange is justified, as long as _r_ satisfies _r_[2] _>_ 0 when _d_ = 8 and _r_[2] _>_ 2 when _d_ = 24, to justify the application of (5.28). If furthermore _r_[2] _>_ 2 _n_ , then _t �→ αn_ ( _it_ ) _e[−][πr]_[2] _[t]_ and _t �→ βn_ ( _it_ ) _e[−][πr]_[2] _[t]_ are integrable over [1 _, ∞_ ), because the equations 

**==> picture [252 x 16] intentionally omitted <==**

and 

**==> picture [263 x 29] intentionally omitted <==**

express them as the sum of integrable functions. Thus, 

**==> picture [352 x 26] intentionally omitted <==**

and 

**==> picture [372 x 62] intentionally omitted <==**

## 6. **Positivity of kernels and universal optimality** 

6.1. _Sharp bounds for energy_ . In this section we will prove that _E_ 8 and the Leech lattice are universally optimal (Theorem 1.4). Let _d_ be 8 or 24, with Λ _d_ being the corresponding lattice and _F_ the generating function from Theorem 3.1. The key inequality is the following proposition: 

Proposition 6.1. _Suppose_ Re( _τ_ ) = 0 _and r >_ 0. _Then F_[‹] ( _τ, r_ ) _≥_ 0, _with equality if and only if r_[2] _is an even integer and r_[2] _≥_ 2 _n_ 0, _where n_ 0 = 1 _if d_ = 8 _and n_ 0 = 2 _if d_ = 24. 

The rest of this section is devoted to proving Proposition 6.1, but first we show in this subsection that it implies universal optimality. 

Lemma 6.2. _For α >_ 0, _the function f_ : R _[d] →_ R _defined by f_ ( _x_ ) = _F_ ( _iα/π, x_ ) _is a Schwartz function and satisfies the inequalities f_ ( _x_ ) _≤ e[−][α][|][x][|]_[2] _and f_[�] ( _x_ ) _≥_ 0 _for all x ∈_ R _[d]_ . _When x_ = 0, _equality holds if and only if |x| is the length of a nonzero vector in_ Λ _d_ . 

In fact, equality does not hold when _x_ = 0 either. That follows from (6.1) below, but we will not need it. 

82 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

_Proof_ . This function is a Schwartz function since _F_ satisfies condition (3) from Theorem 3.1, so the substantive content of the lemma is the inequalities. The second inequality follows directly from Proposition 6.1, because _f_[�] ( _x_ ) = ‹ _F_ ( _iα/π, x_ ) (as shown at the end of Section 5.3). To prove that _f_ ( _x_ ) _≤ e[−][α][|][x][|]_[2] , we use the functional equation _F_ ( _τ, x_ ) + ( _i/τ_ ) _[d/]_[2] _F_[‹] ( _−_ 1 _/τ, x_ ) = _e[πiτ][|][x][|]_[2] with _τ_ = _iα/π_ to obtain 

**==> picture [176 x 16] intentionally omitted <==**

Thus, the first inequality amounts to Proposition 6.1 as well, as do the conditions for equality. □ 

Although the inequalities _f_ ( _x_ ) _≤ e[−][α][|][x][|]_[2] and _f_[�] ( _x_ ) _≥_ 0 look different, the preceding proof derives them from the same underlying inequality. More generally, Cohn and Miller [17, Section 6] observed a duality principle when the potential function _p_ is a Schwartz function: the auxiliary function _f_ proves a � � bound for _p_ -energy in Proposition 1.6 if and only if _p − f_[�] proves a bound for _p_ - energy, and this transformation interchanges the two inequalities. Furthermore, a lattice Λ attains the _p_ -energy bound proved by _f_ if and only if Λ _[∗]_ attains the � � _p_ -energy bound proved by _p − f_[�] . 

It follows immediately from Lemma 6.2 that Λ _d_ minimizes energy for all Gaussian potential functions (recall the conditions (1.2) for equality in the linear programming bounds). Furthermore, we can prove uniqueness among periodic configurations under Gaussian potential functions as follows. If _C_ is any periodic configuration in R _[d]_ of density 1 with the same energy as Λ _d_ under some Gaussian, then the distances between points in _C_ must be a subset of those in Λ _d_ , because of the equality conditions. Without loss of generality we can assume 0 _∈C_ . Then, by [12, Lemma 8.2], _C_ is contained in an even integral lattice (namely, the subgroup of R _[d]_ generated by _C_ ), because all the distances between points in _C_ are square roots of even integers. Because _C_ has density 1, it must be the entire lattice. We conclude that it must be isometric to Λ _d_ , because there is only one such lattice with minimal vector length _[√]_ 2 _n_ 0 (see [18, Chapters 16 and 18]). Thus, Theorem 1.4 holds for Gaussian potential functions. 

Handling other potential functions via linear programming bounds is slightly more technical, because the potential function might decrease too slowly for any Schwartz function to interpolate its values. For example, no Schwartz function can directly prove a sharp bound for energy under an inverse power law potential in Proposition 1.6. Nevertheless, we will show that Schwartz functions come arbitrarily close to a sharp bound. Suppose we are using a completely monotonic function of squared distance _p_ : (0 _, ∞_ ) _→_ R. By Bernstein’s theorem 

83 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

[48, Theorem 9.16], there is some measure _µ_ on [0 _, ∞_ ) such that 

**==> picture [103 x 25] intentionally omitted <==**

for all _r ∈_ (0 _, ∞_ ) (which implies that _µ_ must be locally finite). Without loss of generality we can assume _µ_ ( _{_ 0 _}_ ) = 0, since otherwise all configurations of density 1 have infinite energy. We would like to use 

**==> picture [130 x 25] intentionally omitted <==**

as an auxiliary function for the potential function _p_ , and it might plausibly work under the weaker hypotheses for linear programming bounds proved in [11, Proposition 2.2]. However, it will not be a Schwartz function in general, and we will not analyze the behavior of this integral. Instead, let 

**==> picture [149 x 29] intentionally omitted <==**

which defines a Schwartz function for each _ε >_ 0 because _F_ satisfies condition (3) of Theorem 3.1. Then 

**==> picture [148 x 29] intentionally omitted <==**

and the inequalities _fε_ ( _x_ ) _≤ p_[�] _|x|_[�] for all _x ∈_ R _[d] \ {_ 0 _}_ and _f_[“] _ε_ ( _y_ ) _≥_ 0 for all _y ∈_ R _[d]_ follow from Lemma 6.2. Thus, every configuration in R _[d]_ of density 1 has lower _p_ -energy at least _f_[“] _ε_ (0) _− fε_ (0), by Proposition 1.6. Because of the sharp bound for each _α_ , 

**==> picture [205 x 106] intentionally omitted <==**

As _ε →_ 0, this bound converges to the _p_ -energy of Λ _d_ by monotone convergence since _µ_ ( _{_ 0 _}_ ) = 0, and we conclude that Λ _d_ has minimal _p_ -energy. 

Uniqueness among periodic configurations also follows from Bernstein’s theorem. Suppose _C_ is any periodic configuration of density 1 that is not isometric to Λ _d_ . We have seen that the energy of _C_ under _r �→ e[−][αr]_[2] is strictly greater than that of Λ _d_ for each _α >_ 0, and these energies are continuous functions of _α_ by (1.1). By continuity, for each compact subinterval _I_ of (0 _, ∞_ ), there exists _ε >_ 0 such that the energy gap between _C_ and Λ _d_ is at least _ε_ for all _α ∈ I_ . Thus, Bernstein’s theorem and monotone convergence show 

84 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

that _Ep_ ( _C_ ) _≥ Ep_ (Λ _d_ ) + _δ_ for some _δ >_ 0. In particular, _Ep_ ( _C_ ) _> Ep_ (Λ _d_ ) if _Ep_ (Λ _d_ ) _< ∞_ , as desired. This completes the proof of Theorem 1.4, except for proving Proposition 6.1. 

In addition to proving universal optimality, our construction also establishes other properties of the optimal auxiliary functions. For example, the following proposition follows directly from (5.1), (5.3), and (5.4) for _τ ∈D_ , and for all _τ ∈_ H by analytic continuation: 

**==> picture [239 x 12] intentionally omitted <==**

**==> picture [226 x 97] intentionally omitted <==**

Equivalently, the proposition specifies these values and derivatives of the interpolation basis functions. It gives another interpretation of the non-decaying asymptotics _Gk,j_ of the kernel _K_ , and it generalizes the computation of special values of the optimal sphere packing auxiliary functions in [53, Propositions 4 and 8] and [15, Sections 2 and 3]. 

If one computes _F_[‹] ( _τ,_ 0) using Proposition 6.3 and the functional equation relating _F_ and _F_[‹] , one obtains _τ_ times an explicit quasimodular form. Using the theta series for Λ _d_ and Ramanujan’s derivative formulas for modular forms [57, Section 5], a straightforward calculation shows that 

**==> picture [265 x 30] intentionally omitted <==**

Equivalently, if _f_ is the auxiliary function from Lemma 6.2 for the potential function _r �→ e[−][αr]_[2] (corresponding to _τ_ = _iα/π_ in the formula above), then 

**==> picture [127 x 24] intentionally omitted <==**

in agreement with the prediction in [17, Conjecture 6.1]. 

6.2. _Reduction to positivity of kernels_ . To complete the proof of universal optimality, all that remains is to prove Proposition 6.1, i.e., the inequality ‹ _F_ ( _τ, r_ ) _≥_ 0 and the conditions for equality. For the rest of the section we thus assume Re( _τ_ ) = 0 (in particular, _τ ∈D_ ). 

The first obstacle to proving that _F_[‹] ( _τ, r_ ) _≥_ 0 is dealing with the integral transform that defines _F_[‹] in terms of the kernel _K_[�] . The kernel is written 

85 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

explicitly in terms of well-known special functions, and we will deduce the positivity of the integral at the level of the kernel itself. As in the sphere packing papers [53] and [15], that will involve additional complications for _d_ = 24 beyond those that occur in the case of _d_ = 8. 

Specifically, recall from (5.2) that 

**==> picture [292 x 26] intentionally omitted <==**

which is absolutely convergent for _τ ∈D_ and _|r|_ sufficiently large, and has an analytic continuation to _r_ in some open neighborhood of R in C. We showed in Section 5.1 that this continuation of (6.2) can be achieved by subtracting pieces of the asymptotics of _K_ ( _τ, it_ ) as _t →∞_ , as in (5.3) and (5.4). Since Proposition 6.1 does not involve the point _r_ = 0, here it suffices to perform a milder truncation by subtracting only the _k_ = _−_ 1 terms in (4.38), and only for dimension _d_ = 24, since for _d_ = 8 the _k_ = _−_ 1 terms vanish and the integral in (6.2) is absolutely convergent for all _r >_ 0. 

� When _d_ = 8, our strategy for proving Proposition 6.1 is to show that _K_[(8)] ( _τ, it_ ) _>_ 0, which immediately implies both the desired inequality and the equality conditions. The analogous inequality _K_[�][(24)] ( _τ, it_ ) _>_ 0 for _d_ = 24 holds as well, but additional work is needed to deal with small _r_ . Specifically, we write _K_[�][(24)] ( _τ, it_ ) = _E_[�] ( _τ, it_ ) + _O_ ( _t_ ) as _t →∞_ , where 

**==> picture [340 x 25] intentionally omitted <==**

with 

� _E_ 0 _,_ 0 = _−_ 6912 log(2)∆ _−_ 36 _E_ 2 _E_ 4 _E_ 6 + 16 _E_ 4[3][+ 20] _[E]_ 6[2][+ 108] _[E]_[4] _√_ ∆( _V L_ + _W LS_ ) _,_ � _E_ 0 _,_ 1 = _−πi_[�] 6 _E_ 2[2] _[E]_[4] _[E]_[6] _[−]_[5] _[E]_[2] _[E]_ 4[3] _[−]_[7] _[E]_[2] _[E]_ 6[2][+ 6] _[E]_ 4[2] _[E]_[6] � _,_ � _E_ 1 _,_ 0 = 12 _πi_[�] _−E_ 2 _E_ 4 _E_ 6 + _E_ 6[2][+ 720∆][�] _[,]_ and 

**==> picture [240 x 16] intentionally omitted <==**

expressed in terms of quasimodular forms, _L_ , and _LS_ . 

For _d_ = 24 the integral in (6.2) converges absolutely for _|r| > √_ 2. For the range 0 _< |r| ≤ √_ 2 we will use the truncation method from [15], by instead setting _p_ = 1 _._ 01 and writing 

**==> picture [356 x 27] intentionally omitted <==**

where 

**==> picture [311 x 31] intentionally omitted <==**

86 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

The value of _p_ has been chosen to ensure the positivity properties below, in particular so that _λ_ ( _ip_ ) _<_ 0 _._ 49, where _λ_ is the modular function from Section 2.1.3 (for comparison, _λ_ ( _i_ ) = 1 _/_ 2). The last integral in (6.3) can be evaluated as 

**==> picture [350 x 64] intentionally omitted <==**

The singularities from the factor of ( _r_[2] _−_ 2)[2] in the denominator are compensated for by the vanishing of the sin[�] _πr_[2] _/_ 2[�][2] factor in (6.2). Because _n_ 0 = 2 and sin[�] _πr_[2] _/_ 2[�][2] vanishes at other _r_[2] _∈_ 2Z, we deduce that Proposition 6.1 is a consequence of the following three statements for Re( _τ_ ) = 0 and _t ∈_ (0 _, ∞_ ): 

**==> picture [160 x 14] intentionally omitted <==**

**==> picture [220 x 15] intentionally omitted <==**

**==> picture [284 x 15] intentionally omitted <==**

Statement (3) is itself a consequence of 

**==> picture [142 x 34] intentionally omitted <==**

We have no simple proof of these inequalities, but we will outline below how we have proved them by mathematically rigorous computer calculations. 

Proving inequalities of this sort for quasimodular forms also arose in the sphere packing papers [53] and [15], but the computations are much more challenging in our case. In the sphere packing cases, all that was needed was to prove positivity for relatively simple functions of a single variable. Asymptotic calculations reduce the proof to analyzing functions on compact intervals, and that is a straightforward and manageable computation using any of several techniques ([53] used interval arithmetic and [15] used _q_ -expansions). 

By contrast, inequalities (1) and (2) in (6.4) involve much more complicated functions of two variables. We must analyze singularities along curves, which are more subtle than the point singularities in one dimension. Furthermore, these curves intersect, and the intersection points are particularly troublesome. In the rest of this section we explain how to overcome these obstacles. 

Inequalities (3a) and (3b) involve only a single variable _τ_ , and can be verified using the methods from [15, Appendix A], or the _λ_ function coordinates that we use below for the other inequalities. We thus focus on inequalities (1) and (2), describing the underlying mathematical ideas that were rigorously verified by a computer calculation. 

87 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

6.3. _Passing to the unit square_ . Recall from Section 2.1.3 that _t �→ λ_ ( _it_ ) is a decreasing function mapping (0 _, ∞_ ) onto (0 _,_ 1). Our first step is to express the kernels _K_[�][(] _[d]_[)] and _K_[�][trunc] in terms of functions on the interior of the unit square by inverting the map ( _τ, z_ ) _�→_ ( _λ_ ( _τ_ ) _, λ_ ( _z_ )). Rewriting the kernels in this way is not logically necessary, but it has the advantage of expressing everything in terms of a small number of functions that can be bounded systematically and efficiently, and we can take advantage of relationships between these functions to obtain more accurate estimates when proving bounds. 

Specifically, if we use the identities (2.12), (2.20), (2.21), and (2.22) to write modular forms, _z_ , _τ_ , and _E_ 2 in terms of _λ_ and write _L_ = log( _λ_ ) and _LS_ = log(1 _− λ_ ) on the imaginary axis, we obtain functions _L_[(] _[d]_[)] and _L_[trunc] on (0 _,_ 1) _×_ (0 _,_ 1) such that 

**==> picture [344 x 14] intentionally omitted <==**

when Re( _τ_ ) = Re( _z_ ) = 0. The resulting functions _L_[(] _[d]_[)] ( _x, y_ ) are rational functions of _x_ , _y_ , and the logarithms and complete elliptic integrals of _x_ , 1 _− x_ , _y_ , and 1 _− y_ , while _L_[trunc] is slightly more complicated, as described below. 

The inequalities (1) and (2) in (6.4) thus transform into the assertions that 

**==> picture [65 x 14] intentionally omitted <==**

for 0 _< x, y <_ 1 and _d_ = 8 or 24, and that 

**==> picture [204 x 14] intentionally omitted <==**

for 0 _< x <_ 1 and 0 _< y <_ 0 _._ 49, where _ψ_[trunc] ( _λ_ ( _τ_ ) _, λ_ ( _z_ )) = _E_[�] ( _τ, z_ ) by (6.3) and the constant 0 _._ 49 is just slightly larger than _λ_ ( _ip_ ) = _λ_ (1 _._ 01 _i_ ) = 0 _._ 4891135 _. . . ._ One complication with _L_[trunc] is that _E_[�] ( _τ, z_ ) involves a factor of _e[−]_[2] _[πiz]_ , which becomes _e_[2] _[πK]_[(1] _[−][y]_[)] _[/K]_[(] _[y]_[)] by (2.21) when we set _y_ = _λ_ ( _z_ ). We write 

**==> picture [192 x 15] intentionally omitted <==**

where _ψ_[�][trunc] ( _λ_ ( _τ_ ) _, λ_ ( _z_ )) = ( _zE_[�] 1( _τ_ ) + _E_[�] 0( _τ_ )) _/_ (3456 _π_ ). Observe that 

**==> picture [117 x 14] intentionally omitted <==**

whenever _ψ_[�][trunc] ( _x, y_ ) _≤_ 0, and otherwise _L_[trunc] ( _x, y_ ) is bounded below by 

**==> picture [336 x 27] intentionally omitted <==**

according to (6.5) below. In particular, inequality (1) in (6.4) and the positivity of _L_[�][trunc] ( _x, y_ ) for 0 _< x <_ 1 and 0 _< y <_ 0 _._ 49 together imply inequality (2). 

The lower bound used above can be obtained by truncating the Taylor series of _e_[2] _[πK]_[(1] _[−][y]_[)] _[/K]_[(] _[y]_[)] and bounding the omitted coefficients. It is most convenient to obtain such bounds via complex analysis. For example, the functions _Aj_ ( _z_ ) in (2.23), along with _E_ ( _z_ ), _K_ ( _z_ ), and log(1 _− z_ ), all have modulus bounded by 5 on _{z ∈_ C : _|z|_ = 0 _._ 99 _}_ , and so their Taylor series coefficients of _z[n]_ are bounded 

88 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

above by 5 _·_ 0 _._ 99 _[−][n]_ . (This bound of 5, which is easily improved for some of these individual functions, comes from the constant sign of the coefficients of _z[n]_ for _n >_ 1 and the value at _z_ = 0 _._ 99.) For the bound needed above, one can check that _z_[2] _e_[2] _[πK]_[(1] _[−][z]_[)] _[/K]_[(] _[z]_[)] is holomorphic on the open unit disk and 

**==> picture [294 x 28] intentionally omitted <==**

for 0 _< y <_ 1 _/_ 2, where the error term comes from the bound _|K_ ( _z_ ) _| ≥_ 1 _._ 3 for _|z|_ = 0 _._ 99 (which itself can be shown by evaluation at close points on the circle and derivative bounds). 

The next several subsections describe the verification of inequalities (1) and (2) in (6.4). The primary difficulty is dealing with singularities. Since our formulas for the kernels involve denominators of _j_ ( _τ_ ) _− j_ ( _z_ ), which vanish when _τ_ = _z_ or _τ_ = _−_ 1 _/z_ , our formulas for _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ) naively yield 0 _/_ 0 when _x_ = _y_ or _x_ = 1 _− y_ . The kernels themselves are not actually singular along these lines, because _φ_ ( _I_ ) = _φ_ ( _S_ ) = 0 in the residue formulas from part (3) of Theorem 4.3, but in practice we must treat the diagonal lines _x_ = _y_ and _x_ = 1 _− y_ as singularities in the formulas. In addition, there are singularities at the edges of the unit square coming from (2.23). In this rest of this section, we describe the methods used to treat these singularities, starting away from any singularities and working our way up to the most singular points: the four corners of the unit square, at which three singularities meet. 

In our numerical calculations, it is convenient to remove obviously positive factors from _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ). To do so, we multiply each of them by 

**==> picture [276 x 14] intentionally omitted <==**

and we furthermore multiply _L_[(8)] ( _x, y_ ) by 

**==> picture [89 x 28] intentionally omitted <==**

**==> picture [65 x 14] intentionally omitted <==**

**==> picture [147 x 28] intentionally omitted <==**

and _L_[�][trunc] ( _x, y_ ) by 

**==> picture [113 x 28] intentionally omitted <==**

For simplicity of notation, in the remainder of Section 6 we use the notation _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ) to refer to the functions after removing these factors. 

89 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

6.4. _Interval bounds for elliptic integrals_ . Away from all singularities it is possible to prove positivity via interval arithmetic estimates on _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ). Interval arithmetic provides rigorous upper and lower bounds on the values of a function over a given interval (see, for example, [37]). It works beautifully for small intervals and well-behaved functions, but the bounds become much less tight for large intervals or near singularities. In practice, instead of simply subdividing intervals to improve the bounds, we obtained better results by using interval arithmetic to evaluate Taylor series expansions, while controlling the error terms by using crude interval arithmetic bounds on partial derivatives, because these error bounds do not need to be tight. 

Interval arithmetic for polynomials and logarithms is standard and is part of many software packages. We will next describe how to obtain rigorous interval bounds for the complete elliptic integrals _E_ and _K_ by adapting the arithmetic-geometric mean algorithms for computing them from [4, Chapter 1]. Consider the sequences ( _an_ ) _n≥_ 0 and ( _bn_ ) _n≥_ 0 with _a_ 0 _≥ b_ 0 _>_ 0 and 

**==> picture [186 x 24] intentionally omitted <==**

Then _bn ≤ bn_ +1 _≤ an_ +1 _≤ an_ and both _an_ and _bn_ converge to the same limit _M_ ( _a_ 0 _, b_ 0) (the _arithmetic-geometric mean_ of _a_ 0 and _b_ 0), which is related to the complete elliptic integral _K_ by 

**==> picture [113 x 25] intentionally omitted <==**

for 0 _< x <_ 1. Since the interval [ _bn, an_ ] contains _M_ ( _a_ 0 _, b_ 0), these recurrences give a fast interval-arithmetic algorithm for _K_ . 

Computations of _E_ are more subtle and use the formula 

**==> picture [24 x 12] intentionally omitted <==**

**==> picture [110 x 31] intentionally omitted <==**

from [4, Algorithm 1.2], where _c_ 0 = _[√] x_ and 

**==> picture [73 x 23] intentionally omitted <==**

with _an_ and _bn_ defined as above, starting with ( _a_ 0 _, b_ 0) =[�] 1 _,[√]_ 1 _− x_ ~~[�]~~ ; one can show that _cn_ +1 = _c_[2] _n[/]_[(4] _[a][n]_[+1][),][which][avoids][potential][precision][loss][from] subtracting _an_ and _bn_ . Since 

**==> picture [196 x 24] intentionally omitted <==**

we have 

**==> picture [97 x 27] intentionally omitted <==**

90 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

and therefore the tail of the series is 

**==> picture [250 x 25] intentionally omitted <==**

From this tail bound, truncating the series in (6.6) yields interval bounds for the ratio _E_ ( _x_ ) _/K_ ( _x_ ), and hence _E_ ( _x_ ) itself in light of the algorithm for _K_ ( _x_ ) above. 

6.5. _Near the diagonals and their crossing_ . After removing factors that are obviously positive as discussed above, the kernels _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ) have denominator ( _x − y_ )(1 _− x − y_ ), and numerators that vanish at _x_ = _y_ and _x_ = 1 _− y_ , as they must in order to be well defined on the interior of the unit square. We use Taylor expansions in one of the variables (along with rigorous interval bounds on partial derivatives, which are themselves expressible in terms of polynomials, logarithms, _E_ , and _K_ ) to prove that the kernels are positive near the diagonals. For this purpose it is convenient to work with the coordinate system ( _u, v_ ) = ( _x − y,_ 1 _− x − y_ ) and take partial derivatives in _u_ and _v_ . 

The most subtle point is the diagonal crossing point ( _x, y_ ) = ([1] 2 _[,]_[1] 2[).][There] both _u_ = _x − y_ and _v_ = 1 _− x − y_ vanish, and so _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ) can each be written in the form _[f]_[(] _[u][,][v]_[)][where] _[f]_[(] _[u,]_[ 0) =] _[ f]_[(0] _[, v]_[) = 0][for][all] _[u]_[and] _[v]_[.] _uv_[,] To analyze these functions, we obtain bounds on their Taylor series coefficients by writing 

**==> picture [169 x 28] intentionally omitted <==**

where _f_[(] _[i,j]_[)] ( _u, v_ ) denotes ( _∂[i] /∂u[i]_ )( _∂[j] /∂v[j]_ ) _f_ ( _u, v_ ), and hence 

**==> picture [243 x 28] intentionally omitted <==**

It follows that 

**==> picture [239 x 29] intentionally omitted <==**

Interval arithmetic bounds on the derivatives then gives rigorous upper bounds on the error terms in the Taylor expansion, which can be used to show positivity close to ( _x, y_ ) = ([1] 2 _[,]_ 2[1][).] 

6.6. _Near the edges_ . For the rest of this section, we reduce to the situation of 0 _< x, y ≤_[1] 2[by][changing][coordinates][from] _[x]_[to][1] _[ −][x]_[and][from] _[y]_[to][1] _[ −][y]_ as needed. The singularities at the edges come from logarithms as well as the logarithmic behavior of the elliptic integrals _E_ ( _z_ ) and _K_ ( _z_ ) near _z_ = 1 from (2.23). After substituting those formulas for _E_ and _K_ , we arrive at a sum of powers of logarithms times holomorphic functions. We compute Taylor 

91 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

series for these holomorphic functions in the direction orthogonal to the edge in question, and use interval arithmetic in the tangential direction, while taking into account the Taylor coefficient bounds for special functions mentioned in the paragraph containing (6.5). On narrow strips near the edges we obtain a lower bound for _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ) as a linear or quadratic polynomial in the logarithm that is responsible for the singularity, whose positivity is straightforward to verify (e.g., using Sturm’s theorem or interval arithmetic). 

6.7. _The corners_ . The corners are intersections of three distinct singular curves. As in Section 6.6, we change coordinates if necessary so that the corner is at ( _x, y_ ) = (0 _,_ 0). After substituting the formulas in (2.23), we obtain expressions for _L_[(] _[d]_[)] ( _x, y_ ) and _L_[�][trunc] ( _x, y_ ) of the form 

**==> picture [293 x 31] intentionally omitted <==**

where the sum contains only finitely many terms and each coefficient function _hi,j_ ( _x, y_ ) is holomorphic in _{x ∈_ C : _|x| <_ 1 _} × {y ∈_ C : _|y| <_ 1 _}_ . In particular, these coefficient functions can be written in terms of log(1 _− u_ ), _E_ ( _u_ ), _K_ ( _u_ ), and the functions _Aj_ ( _u_ ) from (2.23) for _u_ = _x_ and _u_ = _y_ . 

Since the kernel _H_ ( _x, y_ ) is well defined on the diagonal, the sum in (6.7) must vanish there, but the individual coefficients _hi,j_ ( _x, y_ ) might not. To remedy this, we choose _β ∈_ Z and write 

(6.8) 

**==> picture [220 x 70] intentionally omitted <==**

with 

**==> picture [186 x 23] intentionally omitted <==**

so that[�] _hi,j_ ( _x, x_ ) = 0 and therefore[�] _hi,j_ ( _x, y_ ) _/_ ( _x − y_ ) is holomorphic at _x_ = _y_ . This procedure is required in only one corner for _L_[(8)] ( _x, y_ ) and _L_[(24)] ( _x, y_ ) (with _β_ = 0), and one corner of _L_[�][trunc] ( _x, y_ ) (with _β_ = 2, in order to obtain better estimates). 

Each function[�] _hi,j_ ( _x, y_ ) has a Taylor series expansion[�] _n,m≥_ 0 _[b][n,m][x][n][y][m]_ that vanishes on the diagonal. In other words, 

**==> picture [97 x 26] intentionally omitted <==**

92 COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

and therefore 

**==> picture [370 x 34] intentionally omitted <==**

gives a series expansion of this ratio. The individual coefficients _bn,m_ can be computed from the Taylor series of log(1 _− z_ ), _E_ ( _z_ ), _K_ ( _z_ ), and _Aj_ ( _z_ ), while at the same time the 5 _·_ 0 _._ 99 _[−][n]_ bound on the Taylor coefficients of these special functions gives an upper bound on all _bn,m_ . Computing a finite number of coefficients explicitly and using this upper bound on the rest, we obtain a rigorous lower bound on the first sum in (6.8). 

When _hi,j_ ( _x, x_ ) is nonzero, direct computations show that it has a fairly simple form, from which its positivity for small values of _x_ is manifest. For example, _L_[�][trunc] ( _x, y_ ) has _hi,j_ ( _x, x_ ) nonzero only for one corner and two choices of indices ( _i, j_ ), where it equals 

**==> picture [237 x 13] intentionally omitted <==**

up to a positive constant factor (as well as the obviously positive factors that were removed from _L_[(] _[d]_[)] and _L_[�][trunc] earlier, as mentioned above). Similar, and in fact simpler, formulas hold in all other cases, and direct computation shows that the second sum in (6.8), namely 

**==> picture [132 x 32] intentionally omitted <==**

can be rewritten as (log( _y_ ) _−_ log( _x_ )) _/_ ( _y − x_ ) times an explicit, manifestly positive holomorphic function _d_ ( _x, y_ ). From this we obtain a rigorous lower bound for _H_ ( _x, y_ ) for 0 _< x, y ≤_[1] 2[,][of][the][form] 

**==> picture [308 x 31] intentionally omitted <==**

with _pi,j_ ( _x, y_ ) _∈_ R[ _x, y_ ] coming from the Taylor series argument above. The coefficient functions _pi,j_ ( _x, y_ ) and _d_ ( _x, y_ ) can all be approximated well on small regions using interval arithmetic, as can the quotient (log( _y_ ) _−_ log( _x_ )) _/_ ( _y − x_ ). To obtain the positivity as both _x_ and _y_ approach zero, we found it efficient in situations where _d_ ( _x, y_ ) vanishes identically and _pi,j_ (0 _,_ 0) = 0 to deduce lower bounds on (6.9) and similar expressions via lower bounds on gradients, for which interval arithmetic had better behavior. These arguments complete the proof of Proposition 6.1, and thus Theorem 1.4. 

6.8. _Computer implementation_ . Code to prove the inequalities needed for Proposition 6.1 is available from the MIT Libraries at https://hdl.handle. net/1721.1/141226. We provide two implementations, one via Mathematica notebooks [55] and the other via Sage code [49]. 

93 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

The Mathematica notebooks closely follow the techniques we have outlined in this section. They run for about a week on a 16-core server. Documentation is included in the notebooks, and we provide a README file that gives an overview of how to use the notebooks. 

The Sage code is a revised and optimized version of the proof. The fundamental approach to treating the diagonals, edges, and corners remains the same, but instead of using the arithmetic-geometric mean algorithm from Section 6.4 to compute elliptic integrals, we instead expand all the functions we use as multivariate power series and derive bounds for the error introduced by truncation. These techniques and bounds are explained in the documentation provided with the code. The resulting calculations finish in less than an hour on a single core. 

## 7. **Generalizations and open questions** 

Theorem 1.7 is ideally suited to proving universal optimality for _E_ 8 and the Leech lattice, but the underlying analytic phenomena are not limited to 8 and 24 dimensions. Instead, it seems that the remarkable aspect of these dimensions is the existence of the lattices, while interpolation theorems may hold much more broadly. 

Open Problem 7.1. _Let d and k be positive integers_ . _If f ∈S_ rad(R _[d]_ ) _satisfies f_[(] _[j]_[)][�] _[√] kn_[�] = _f_[�][(] _[j]_[)][�] _[√] kn_[�] = 0 _for all integers n ≥_ 0 _and_ 0 _≤ j < k_ , _then must f vanish identically_ ? 

The answer is yes when _k_ = _d_ = 1 by [40, Corollary 1], and it follows for _k_ = 1 and all dimensions using the techniques of [40] without much difficulty. It also holds when ( _d, k_ ) = (8 _,_ 2) or ( _d, k_ ) = (24 _,_ 2) by Theorem 1.7, and likely holds more broadly for _k_ = 2. As far as we know, interpolation theorems of this form would not lead to any optimality theorems in packing or energy minimization beyond _E_ 8 and the Leech lattice. 

The special nature of the interpolation points _√_ 2 _n_ plays an essential role in our proofs. For example, the functional equations 

**==> picture [192 x 12] intentionally omitted <==**

and 

**==> picture [192 x 16] intentionally omitted <==**

encode algebraic properties of _√_ 2 _n_ , without which we would be unable to construct the interpolation basis. This framework (i.e., Theorem 3.1) generalizes naturally to the interpolation points _√kn_ from Open Problem 7.1, with the corresponding functional equations using a _k_ -th difference operator in _τ_ . However, our methods cannot apply to _k >_ 2 without serious modification. 

94 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

There is no reason why interpolation theorems should be restricted to radii that are square roots of integers. We expect that far more is true, at the cost of giving up the algebraic structure behind our proofs. In particular, optimizing the linear programming bound for Gaussian energy seems to lead to interpolation formulas, except in low dimensions. Recall that the optimal functions for linear programming bounds seem to work as specified by the following conjecture, which is a variant of [12, Section 7] and [14, Section 9]: 

Conjecture 7.2. _Fix a dimension d ≥_ 3, _density ρ_ = 1, _and α >_ 0. _Then the optimal linear programming bound f_[�] (0) _− f_ (0) _from Proposition_ 1.6 _for the potential p_ ( _r_ ) = _e[−][αr]_[2] _is achieved by some radial Schwartz function f_ , _the_ � _radii |x| for which f_ ( _x_ ) = _e[−][α][|][x][|]_[2] _are the same as the radii |y| for which f_ ( _y_ ) = 0, _they form a discrete_ , _infinite set_ , _and these radii do not depend on α_ . 

Note that at least one implication holds among the assertions of this conjecture: the radii at which _f_ ( _x_ ) = _e[−][α][|][x][|]_[2] must be the same as those for which _f_[�] ( _y_ ) = 0 if all these radii are independent of _α_ , thanks to the duality symmetry from [17, Section 6]. 

Open Problem 7.3. _Let r_ 1 _, r_ 2 _, . . . be the radii from Conjecture_ 7.2 _for some d_ . _For which d is every f ∈S_ rad(R _[d]_ ) _uniquely determined by the values f_ ( _rn_ ), _f[′]_ ( _rn_ ), _f_[�] ( _rn_ ), _and f_[�] _[′]_ ( _rn_ ) _for n ≥_ 1 _through an interpolation formula_ ? 

Numerically constructing the interpolation basis seems to work about as well for general _d ≥_ 3 as it does for _d_ = 8 or _d_ = 24, which suggests that interpolation holds for many or even all such _d_ . In particular, simple variants of the algorithms from [12] and [13] yield interpolation formulas of this sort for all functions of the form _x �→ p_ ( _|x|_[2] ) _e[−][π][|][x][|]_[2] , where _p_ is a polynomial of degree at most some bound _N_ . As _N_ grows, these interpolation formulas seem to converge to well-behaved limits when _d ≥_ 3. 

From an interpolation perspective, the numerical evidence suggests that these dimensions behave much like _d_ = 8 and _d_ = 24. On the other hand, we know of no simple description of the interpolation points _r_ 1 _, r_ 2 _, . . ._ when _d ̸∈{_ 8 _,_ 24 _}_ , and we are not aware of any point configurations in R _[d]_ that meet the optimal linear programming bounds in these cases. In other words, _d_ = 8 and _d_ = 24 differ both algebraically and geometrically from the other dimensions. 

When _d ≤_ 2, universally optimal configurations exist (conjecturally for _d_ = 2), but the radii _r_ 1 _, r_ 2 _, . . ._ are more sparsely spaced, seemingly too much so to allow for an interpolation theorem. For _d_ = 1, we can in fact rule out an interpolation theorem corresponding to the point configuration Z: 

95 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

Lemma 7.4. _Radial Schwartz functions f_ : R _→_ R _are not uniquely determined by the values f_ ( _n_ ), _f[′]_ ( _n_ ), _f_[�] ( _n_ ), _and f_[�] _[′]_ ( _n_ ) _for integers n ≥_ 1. 

This lemma follows immediately from [40, Theorem 2], but for completeness we will give a simpler, direct proof. 

_Proof_ . Let _t_ be the tent function 

**==> picture [151 x 34] intentionally omitted <==**

Then 

**==> picture [88 x 28] intentionally omitted <==**

which vanishes to second order at all nonzero integers. Now let _b_ be any even, smooth, nonnegative function with support contained in [ _−_[1] 2 _[,]_[1] 2[],][and] consider the convolution _f_ = _b ∗ t_ . This function is smooth and compactly supported,� and it is therefore a Schwartz function, whose Fourier transform _f_ = � _b_ � _t_ again vanishes to second order at all nonzero integers. Furthermore, _f_ vanishes to infinite order at all nonzero integers other than _±_ 1, because its support is contained in [ _−_ 3 _/_ 2 _,_ 3 _/_ 2]. If the interpolation property in the lemma statement held, then _f_ would be uniquely determined by _f_ (1) and _f[′]_ (1). In other words, there would be just a two-dimensional space of functions of this form. Furthermore, those two dimensions would have to correspond to the support of _f_ and scalar multiplication. Thus, _f_ would be completely determined by the support and total integral of _b_ . However, that is manifestly false: the value 

**==> picture [372 x 44] intentionally omitted <==**

The two-dimensional case is more difficult to analyze. If we scale the hexagonal lattice so that it has density 1, then the distances between the lattice points are given by 

**==> picture [112 x 14] intentionally omitted <==**

where _j_ and _k_ range over the integers. Bernays [2] proved that as _N →∞_ , the number of such distances between 0 and _N_ (counted without multiplicity) is asymptotic to 

**==> picture [36 x 28] intentionally omitted <==**

for some positive constant _C_ . Thus, the distances in the hexagonal lattice are slightly sparser than those in _E_ 8 or the Leech lattice, for which the corresponding counts of distinct distances are _N_[2] _/_ 2 + _O_ (1). This sparsity suggests that the 

96 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

interpolation property might fail in R[2] , and numerical computations indicate that it does: 

Conjecture 7.5. _Let r_ 1 _, r_ 2 _, . . . be the positive real numbers of the form_ (4 _/_ 3)[1] _[/]_[4] ~~[�]~~ _j_[2] + _jk_ + _k_[2] , _where j and k are integers_ . _Then radial Schwartz functionsf_ �( _rn_ ), _andf_ : _f_ �R _[′]_ ( _r_[2] _n→_ ) _for_ R _areintegersnot uniquelyn ≥_ 1. _determined by the values f_ ( _rn_ ), _f[′]_ ( _rn_ ), 

Indeed, this conjecture has subsequently been proved by Sardari [43]. More generally, in each dimension we expect that interpolation fails whenever the sequence _r_ 1 _, r_ 2 _, . . ._ contains only _o_ ( _N_[2] ) elements between 0 and _N_ as _N →∞_ , and perhaps even ( _c_ + _o_ (1)) _N_[2] elements for some constant _c <_[1] 2[.][However,] we have not explored this possibility thoroughly. Note that the interpolation property cannot depend solely on the asymptotic growth rate of the radii, because it is sensitive to deleting a single interpolation point. We have no characterization of when the interpolation property holds, and it is unclear just how sensitive it is. For example, does moving (but not removing) finitely many interpolation points preserve the interpolation property? 

Cohn and Kumar [14] conjectured that the linear programming bounds are sharp in two dimensions and prove the universal optimality of the hexagonal lattice. There is strong numerical evidence in favor of this conjecture, and in fact the numerics converge far more quickly than in eight or twenty-four dimensions. However, it seems surprisingly difficult to prove that they converge to a sharp bound. Assuming Conjecture 7.5 holds, one cannot prove universal optimality in R[2] via a straightforward adaptation of the interpolation strategy used in R[8] and R[24] . Instead, a more sophisticated approach may be needed. 

Despite Lemma 7.4, universal optimality in R[1] can be proved using an interpolation theorem for a different function space, namely Shannon sampling for band-limited functions (see [14, p. 142]). Is it possible that universal optimality in R[2] also corresponds to an interpolation theorem for some space of radial functions? That would establish a satisfying pattern, but we are unable to propose what the relevant function space might be. 

## **Acknowledgements** 

We are grateful to Ganesh Ajjanagadde, Andriy Bondarenko, Matthew de Courcy-Ireland, Bill Duke, Noam Elkies, Yuri Gurevich, Tom Hales, Mathieu Lewin, Ed Saff, Peter Sarnak, Sylvia Serfaty, Rich Schwartz, Sal Torquato, Ramarathnam Venkatesan, Akshay Venkatesh, and Don Zagier for helpful conversations. We also thank Princeton and the Institute for Advanced Study for hosting Viazovska during part of this work. 

97 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

## **References** 

- [1] N. Afkhami-Jeddi, H. Cohn, T. Hartman, D. de Laat, and A. Tajdini, _Highdimensional sphere packing and the modular bootstrap_ , J. High Energy Phys. 2020, no. 12, Paper No. 066, 44 pp. https://doi.org/10.1007/jhep12(2020)066 arXiv:2006.02560 

- [2] P. Bernays, _Uber die Darstellung von positiven[¨]_ , _ganzen Zahlen durch die primitiven_ , _bin¨aren quadratischen Formen einer nicht-quadratischen Diskriminante_ , dissertation, G¨ottingen, 1912. https://resolver.sub.uni-goettingen.de/purl?PPN313341249 

- [3] X. Blanc and M. Lewin, _The crystallization conjecture_ : _a review_ , EMS Surv. Math. Sci. **2** (2015), no. 2, 225–306. https://doi.org/10.4171/EMSS/13 arXiv:1504.01153 

- [4] J. Borwein and P. Borwein, _Pi and the AGM_ : _A Study in Analytic Number Theory and Computational Complexity_ , Canadian Mathematical Society Series of Monographs and Advanced Texts **4** , John Wiley & Sons, Inc., New York, 1998. 

- [5] M. Bowick and L. Giomi, _Two-dimensional matter_ : _order_ , _curvature and defects_ , Adv. in Phys. **58** (2009), no. 5, 449–563. https://doi.org/10.1080/ 00018730903043166 arXiv:0812.3064 

- [6] P. Chiu, _Height of flat tori_ , Proc. Amer. Math. Soc. **125** (1997), no. 3, 723–730. https://doi.org/10.1090/S0002-9939-97-03872-0 

- [7] Y. Choie and M. H. Lee, _Quasimodular forms and Jacobi-like forms_ , Math. Z. **280** (2015), no. 3–4, 643–667. https://doi.org/10.1007/s00209-015-1441-8 

- [8] H. Cohen and F. Str¨omberg, _Modular Forms_ : _A Classical Approach_ , Graduate Studies in Mathematics **179** , American Mathematical Society, Providence, RI, 2017. 

- [9] H. Cohn, _Order and disorder in energy minimization_ , in _Proceedings of the International Congress of Mathematicians_ ( _Hyderabad_ , _August_ 19 _–_ 27, 2010) (R. Bhatia, A. Pal, G. Rangarajan, V. Srinivas, and M. Vanninathan, eds.), Volume IV, pp. 2416–2443, Hindustan Book Agency, New Delhi, 2010. https: //doi.org/10.1142/9789814324359 ~~0~~ 152 arXiv:1003.3053 

- [10] H. Cohn, _A conceptual breakthrough in sphere packing_ , Notices Amer. Math. Soc. **64** (2017), no. 2, 102–115. https://doi.org/10.1090/noti1474 arXiv:1611.01685 

- [11] H. Cohn and M. de Courcy-Ireland, _The Gaussian core model in high dimensions_ , Duke Math. J. **167** (2018), no. 13, 2417–2455. https://doi.org/10.1215/ 00127094-2018-0018 arXiv:1603.09684 

- [12] H. Cohn and N. Elkies, _New upper bounds on sphere packings I_ , Ann. of Math. (2) **157** (2003), no. 2, 689–714. https://doi.org/10.4007/annals.2003.157.689 arXiv:math/0110009 

- [13] H. Cohn and F. Gon¸calves, _An optimal uncertainty principle in twelve dimensions via modular forms_ , Invent. Math. **217** (2019), no. 3, 799–831. https://doi.org/10. 1007/s00222-019-00875-4 arXiv:1712.04438 

- [14] H. Cohn and A. Kumar, _Universally optimal distribution of points on spheres_ , J. Amer. Math. Soc. **20** (2007), no. 1, 99–148. https://doi.org/10.1090/ S0894-0347-06-00546-7 arXiv:math/0607446 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

## 98 

- [15] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, _The sphere packing problem in dimension_ 24, Ann. of Math. (2) **185** (2017), no. 3, 1017–1033. https://doi.org/10.4007/annals.2017.185.3.8 arXiv:1603.06518 

- [16] H. Cohn, A. Kumar, and A. Sch¨urmann, _Ground states and formal duality relations in the Gaussian core model_ , Phys. Rev. E (3) **80** (2009), no. 6, 061116, 7 pp. https://doi.org/10.1103/PhysRevE.80.061116 arXiv:0911.2169 

- [17] H. Cohn and S. D. Miller, _Some properties of optimal functions for sphere packing in dimensions_ 8 _and_ 24, preprint, 2016. arXiv:1603.04759 

- [18] J. H. Conway and N. J. A. Sloane, _Sphere Packings_ , _Lattices and Groups_ , third edition, Grundlehren der Mathematischen Wissenschaften **290** , Springer, New York, 1999. https://doi.org/10.1007/978-1-4757-6568-7 

- [19] W. Duke, O.[¨] Imamo¯glu, and A.[´] T´oth, _Cycle integrals of the j-function and mock modular forms_ , Ann. of Math. (2) **173** (2011), no. 2, 947–981. https://doi.org/10. 4007/annals.2011.173.2.8 

- [20] W. Duke and P. Jenkins, _On the zeros and coefficients of certain weakly holomorphic modular forms_ , Pure Appl. Math. Q. **4** (2008), no. 4, 1327–1340. https://doi.org/10.4310/PAMQ.2008.v4.n4.a15 

- [21] F. Dyson, _Birds and frogs_ , Notices Amer. Math. Soc. **56** (2009), no. 2, 212–223. 

- [22] W. Ebeling, _Lattices and Codes_ : _A Course Partially Based on Lectures by Friedrich Hirzebruch_ , third edition, Advanced Lectures in Mathematics, Springer Spektrum, Wiesbaden, 2013. https://doi.org/10.1007/978-3-658-00360-9 

- [23] M. Eichler, _Grenzkreisgruppen und kettenbruchartige Algorithmen_ , Acta Arith. **11** (1965), 169–180. https://doi.org/10.4064/aa-11-2-169-180 

- [24] M. Eichler and D. Zagier, _The Theory of Jacobi Forms_ , Progress in Mathematics **55** , Birkh¨auser Boston, Inc., Boston, MA, 1985. https://doi.org/10.1007/ 978-1-4684-9162-3 

- [25] L. Grafakos and G. Teschl, _On Fourier transforms of radial functions and distributions_ , J. Fourier Anal. Appl. **19** (2013), no. 1, 167–179. https://doi.org/10. 1007/s00041-012-9242-5 arXiv:1112.5469 

- [26] D. P. Hardin, E. B. Saff, and B. Simanek, _Periodic discrete energy for long-range potentials_ , J. Math. Phys. **55** (2014), no. 12, 123509, 27 pp. https://doi.org/10. 1063/1.4903975 arXiv:1403.7505 

- [27] J. R. Higgins, _Five short stories about the cardinal series_ , Bull. Amer. Math. Soc. (N.S.) **12** (1985), no. 1, 45–89. https://doi.org/10.1090/S0273-0979-1985-15293-0 

- [28] H. Iwaniec, _Topics in classical automorphic forms_ , Graduate Studies in Mathematics **17** , American Mathematical Society, Providence, RI, 1997. https://doi. org/10.1090/gsm/017 

- [29] N. K. Johnson-McDaniel, _A dimensionally continued Poisson summation formula_ , J. Fourier Anal. Appl. **18** (2012), no. 2, 367–385. https://doi.org/10.1007/ s00041-011-9207-0 arXiv:1011.3790 

- [30] M. Kaneko and D. Zagier, _A generalized Jacobi theta function and quasimodular forms_ , in _The Moduli Space of Curves_ (R. Dijkgraaf, C. Faber, and G. van der Geer, eds.), pp. 165–172, Progress in Mathematics **129** , Birkh¨auser Boston, Inc., Boston, MA, 1995. https://doi.org/10.1007/978-1-4612-4264-2 ~~6~~ 

99 

UNIVERSAL OPTIMALITY OF THE _E_ 8 AND LEECH LATTICES 

- [31] M. I. Knopp, _Some new results on the Eichler cohomology of automorphic forms_ , Bull. Amer. Math. Soc. **80** (1974), no. 4, 607–632. https://doi.org/10.1090/ S0002-9904-1974-13520-2 

- [32] N. Lev and A. Olevskii, _Quasicrystals and Poisson’s summation formula_ , Invent. Math. **200** (2015), no. 2, 585–606. https://doi.org/10.1007/s00222-014-0542-z arXiv:1312.6884 

- [33] C. N. Likos, _Effective interactions in soft condensed matter physics_ , Phys. Rep. **348** (2001), no. 4–5, 267–439. https://doi.org/10.1016/S0370-1573(00)00141-1 

- [34] A. A. Markov, _Theory of Algorithms_ (Russian), Trudy Mat. Inst. Steklov. **42** , Acad. Sci. USSR, Moscow, 1954, http://mi.mathnet.ru/eng/tm1178; English translation in _Theory of Algorithms_ , Israel Program for Scientific Translations, Jerusalem, 1961. 

- [35] H. McKean and V. Moll, _Elliptic Curves_ : _Function Theory_ , _Geometry_ , _Arithmetic_ , Cambridge University Press, Cambridge, 1997. https://doi.org/10.1017/ CBO9781139174879 

- [36] H. L. Montgomery, _Minimal theta functions_ , Glasgow Math. J. **30** (1988), no. 1, 75–85. https://doi.org/10.1017/S0017089500007047 

- [37] R. E. Moore, R. B. Kearfott, and M. J. Cloud, _Introduction to Interval Analysis_ , Society for Industrial and Applied Mathematics, Philadelphia, PA, 2009. https: //doi.org/10.1137/1.9780898717716 

- [38] F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, eds., _NIST Handbook of Mathematical Functions_ , National Institute of Standards and Technology, U.S. Department of Commerce, Washington, DC and Cambridge University Press, Cambridge, 2010. https://dlmf.nist.gov/ 

- [39] B. Osgood, R. Phillips, and P. Sarnak, _Extremals of determinants of Laplacians_ , J. Funct. Anal. **80** (1988), no. 1, 148–211. https://doi.org/10.1016/0022-1236(88) 90070-5 

- [40] D. Radchenko and M. Viazovska, _Fourier interpolation on the real line_ , Publ. Math. Inst. Hautes Etudes[´] Sci. **129** (2019), 51–81. https://doi.org/10.1007/ s10240-018-0101-z arXiv:1701.00265. 

- [41] D. Ruelle, _Statistical Mechanics_ : _Rigorous Results_ , reprint of the 1989 edition, World Scientific Publishing Co., Inc., River Edge, NJ; Imperial College Press, London, 1999. https://doi.org/10.1142/4090 

- [42] S. S. Ryshkov, _On the question of final ζ-optimality of lattices providing the closest lattice packing of n-dimensional spheres_ (Russian), Sibirsk. Mat. Z.[ˇ] **14** (1973), no. 5, 1065–1075; English translation in Siberian Math. J. **14** (1973), no. 5, 743–750. https://doi.org/10.1007/BF00969911 

- [43] N. T. Sardari, _Higher Fourier interpolation on the plane_ , preprint, 2021. arXiv:2102.08753 

- [44] P. Sarnak and A. Str¨ombergsson, _Minima of Epstein’s zeta function and heights of flat tori_ , Invent. Math. **165** (2006), no. 1, 115–151. https://doi.org/10.1007/ s00222-005-0488-2 

- [45] S. L. Segal, _Nine Introductions in Complex Analysis_ , revised edition, North-Holland Mathematical Studies **208** , Elsevier Science B.V., Amsterdam, 2008. 

100 

COHN, KUMAR, MILLER, RADCHENKO, and VIAZOVSKA 

- [46] J.-P. Serre, _A Course in Arithmetic_ , Graduate Texts in Mathematics **7** , Springer, New York, 1973. https://doi.org/10.1007/978-1-4684-9884-4 

- [47] B. Simon, _Fifteen problems in mathematical physics_ , in _Perspectives in Mathematics_ : _Anniversary of Oberwolfach_ 1984 (W. J¨ager, J. Moser, and R. Remmert, eds.), pp. 423–454, Birkh¨auser Verlag, Basel, 1984. 

- [48] B. Simon, _Convexity_ : _An Analytic Viewpoint_ , Cambridge Tracts in Mathematics **187** , Cambridge University Press, Cambridge, 2011. https://doi.org/10.1017/ CBO9780511910135 

- [49] W. A. Stein et al., _Sage Mathematics Software_ ( _Version_ 9.5), The Sage Development Team, 2022, https://www.sagemath.org. 

- [50] F. H. Stillinger, _Phase transitions in the Gaussian core system_ , J. Chem. Phys. **65** (1976), no. 10, 3968–3974. https://doi.org/10.1063/1.432891 

- [51] F. Theil, _A proof of crystallization in two dimensions_ , Comm. Math. Phys. **262** (2006), no. 1, 209–236. https://doi.org/10.1007/s00220-005-1458-7 

- [52] W. J. Ventevogel and B. R. A. Nijboer, _On the configuration of systems of interacting particles with minimum potential energy per particle_ , Phys. A **98** (1979), no. 1–2, 274–288. https://doi.org/10.1016/0378-4371(79)90178-X 

- [53] M. S. Viazovska, _The sphere packing problem in dimension_ 8, Ann. of Math. (2) **185** (2017), no. 3, 991–1015. https://doi.org/10.4007/annals.2017.185.3.7 arXiv:1603.04246 

- [54] E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_ , reprint of the fourth edition, Cambridge Mathematical Library, Cambridge University Press, Cambridge, 1996. https://doi.org/10.1017/CBO9780511608759 

- [55] Wolfram Research, Inc., _Mathematica_ ( _Version_ 11.1.1), Champaign, IL, 2017. 

- [56] V. A. Yudin, _The minimum of potential energy of a system of point charges_ (Russian), Diskret. Mat. **4** (1992), no. 2, 115–121; English translation in Discrete Math. Appl. **3** (1993), no. 1, 75–81. https://doi.org/10.1515/dma.1993.3.1.75 

- [57] D. Zagier, _Elliptic modular forms and their applications_ , in _The_ 1 _-_ 2 _-_ 3 _of Modular Forms_ (K. Ranestad, ed.), pp. 1–103, Universitext, Springer, Berlin, 2008. https: //doi.org/10.1007/978-3-540-74119-0 ~~1~~ 

Microsoft Research New England, Cambridge, MA, USA _E-mail_ : cohn@microsoft.com 

Stony Brook University, Stony Brook, NY, USA _E-mail_ : thenav@gmail.com 

Rutgers University, Piscataway, NJ, USA _E-mail_ : miller@math.rutgers.edu 

Max Planck Institute for Mathematics, Bonn, Germany _E-mail_ : danradchenko@gmail.com 

´Ecole Polytechnique F´ed´erale de Lausanne, Lausanne, Switzerland _E-mail_ : viazovska@gmail.com 

