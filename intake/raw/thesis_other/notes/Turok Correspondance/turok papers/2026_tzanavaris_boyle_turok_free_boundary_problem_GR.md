# **The free boundary problem in general relativity** 

Kostas Tzanavaris ,[1, 2, 3] Latham Boyle ,[3, 4] and Neil Turok 3, 4 

> 1 _Max Planck Institute for Gravitational Physics (Albert Einstein Institute), D-30167 Hannover, Germany_ 

> 2 _Leibniz Universit¨at Hannover, D-30167 Hannover, Germany_ 

> 3 _Higgs Centre for Theoretical Physics, James Clerk Maxwell Building, Edinburgh EH9 3FD, UK_ 

> 4 _Perimeter Institute for Theoretical Physics, Waterloo, Ontario N2L 2Y5, Canada_ 

(Dated: June 17, 2026) 

We study the action principle for space-times whose boundary is singular. We suggest that it is natural to treat the singularity as a _free_ boundary, where the variation is unconstrained. Demanding that the action is stationary under such free variations then implies certain (on-shell) boundary conditions at the singularity. We derive these boundary conditions for the case of Einstein gravity coupled to matter and show that, when applied to an initial spacelike singularity, they exclude Kasner-like or BKL space-times, but admit conformally regular space-times (including FLRW models) sourced by fluids satisfying 0 ≤ _P_ < _ρ_ . For standard hot big bang FLRW cosmologies, the admissible linear (scalar, vector, tensor) perturbations satisfy reflecting boundary conditions at the bang, in agreement with large-scale cosmological observations. 

## **INTRODUCTION** 

## **THE ACTION PRINCIPLE IN FIELD THEORY** 

The action principle [1, 2], which follows from the path integral formulation of quantum field theory, asserts that the classically-allowed field configurations _φc_ are the stationary points of the action functional S[ _φ_ ], subject to some given boundary conditions. We usually imagine varying the fields on a specified space-time manifold M with specified boundary _∂_ M. The procedure is clear when we are path integrating over matter fields on a fixed background M with a fixed metric **g** , and non-singular boundary _∂_ M. However, quantum gravity introduces a new wrinkle, since we are now supposed to path integrate over different configurations of the metric **g** , satisfying specified boundary conditions on _∂_ M; but this inevitably involves integrating over metrics which may be singular on _new_ boundary regions in the interior of M, _in addition_ to those we originally specified. 

Here we reconsider the action principle for a space-time M whose boundary _∂_ M includes such a singular component. We explain why it is natural to treat the singularity as a _free_ boundary where the off-shell variation is _not_ required to vanish. Demanding S is stationary under such variations then yields (on-shell) boundary conditions at the singularity. We derive these boundary conditions for Einstein gravity and show that, when applied to space-times with a singular spacelike boundary, they exclude Kasner- or BKL-type space-times, but permit conformally-regular space-times (including FLRW models) sourced by fluids satisfying 0 ≤ _P_ < _ρ_ . In particular, for FLRW hot big bang cosmologies, the admissible linear perturbations satisfy reflecting boundary conditions at the bang which are just those compatible with the observed large scale cosmological perturbations. 

We begin with a precise formulation of the action principle in field theories, including gravity. For space-times without boundary our formulation is equivalent to those of Hawking and Ellis [1] or Christodoulou [2]. 

**The action principle:** Let (M _,_ **g** ) be a fourdimensional space-time. Given a field _φ_ on M with a Lagrangian density L, its classically allowed configurations are the critical points of its action S[ _φ,_ D] ∶= ∫D L[ _φ_ ], for every open region D ⊂M with compact closure. 

Here, _φc_ is called a critical point of S[⋅ _,_ D] iff 

**==> picture [205 x 27] intentionally omitted <==**

for every smooth variation _δφ_ supported in D, _i.e._ , _δφ_ ( _x_ ) = 0 whenever _x_ ∈M ∖D. Taking D with compact closure ensures the variation _δS_ is well defined for any such _δφ_ . Note that, since _δφ_ vanishes outside D, continuity requires it to vanish at the edge of D, when D does not intersect the boundary of M (Fig. 1a). Thus we recover the usual requirement that we vary the action on an interval, while fixing the variation at the endpoints. 

Now consider this action principle on a space-time (M _,_ **g** ) with a non-empty boundary _∂_ M, and for simplicity, we assume that _φ_ is a scalar field. Notice that now, if D intersects _∂_ M, continuity requires the variation _δφ_ to vanish at the edge of D _except_ where D intersects the space-time boundary _∂_ M (see Fig. 1b). Hence, under a variation of _φ_ in D, the on-shell variation of the action is _δ_ S[ _φ,_ D]∣on-shell = ∫D∩ _∂_ M P[ _φ,∂µφ_ ] _δφ_ , where P is the canonical momentum density, a 3-form, of _φ_ . Hence, stationarity also implies the boundary condition _ι_[∗] P = 0, where _ι_ ∶ _∂_ M →M is the inclusion map. 

An instructive example is the relativistic open string [3] whose action is S[ _X,_ M] = − 2[1][∫] M _[dτdση][ab][∂][a][X][µ][∂][β][X][µ]_[in] conformally flat gauge, where M is the string worldsheet, _i.e._ , a compact surface with a boundary _∂_ M at _σ_ = 0 _,π_ . Varying the action about any solution of the bulk equations of motion and integrating by parts, we find a boundary contribution _δ_ S[ _X,_ M] = −∫ _∂_ M _dτ δXµ∂σX[µ]_ . Re- 

2 

**==> picture [51 x 33] intentionally omitted <==**

FIG. 1. In both cases, the variations _δφ_ are required to vanish on the red portion of the boundary, and outside it. In case (a), the red portion coincides with the whole boundary _∂_ D, so all boundary terms vanish. In case (b), however, the variations _δφ_ on D ∩ _∂_ M are free, as D is open and intersects _∂_ M. 

quiring that this vanish, for arbitrary _δXµ_ , imposes that _∂σX[µ]_ = 0 at the string endpoints. Together with the conformally flat gauge condition (that the induced worldsheet metric is ∝ _ηab_ , hence _∂τ X[µ] ∂τ Xµ_ + _∂σX[µ] ∂σXµ_ = 0), we infer that the trajectory of the string endpoint is null. 

## **THE ACTION PRINCIPLE FOR GRAVITY** 

Let us now extend this action principle to gravity coupled to matter. To gain some mathematical perspective, it is helpful to consider the gravitational action, including boundary terms, in general dimension _D_ = _n_ +1. We write the metric as _**g**_ = _ηab_ _**e**[a]_ ⊗ _**e**[b]_ ( _a,b_ = 0 _,...,n_ ), where _ηab_ = diag(−1 _,_ 1 _,...,_ 1) is the Minkowski metric, { _**e**[a]_ } is an orthonormal basis of 1-forms (the “vielbein”), _**ω**[a] b_[is][the] corresponding Levi-Civita connection 1-form (the spin connection), and **Ω** _[a] b_[=] _[ d]_ _**[ω]**[a] b_[+] _**[ ω]**[a] c_[∧] _**[ω]**[c] b_[=][1] 2 _[R][a] bcd_ _**[e]**[c]_[ ∧] _**[e]**[d]_ is its curvature. It is convenient to also define the form _**µ** a_ 0 _...am_ = ( _n_ −1 _m_ )! _**[µ]**[a]_[0] _[...a][n]_ _**[e]**[a][m]_[+][1][∧] _[...]_[ ∧] _**[e]**[a][n]_[,][where] _**[µ]**[a]_[0] _[...a][n]_ are the components of the volume form _**µ**_ relative to the basis { _**e**[a]_ }. Assuming that this basis is positively oriented, then _**µ** a_ 0 _...an_ = _ϵa_ 0 _...an_ , where _ϵa_ 0 _...an_ is the totally anti-symmetric symbol with _ϵ_ 01 _...n_ = +1. 

Lovelock [4, 5] found that the most general metric theory of gravity yielding second-order equations of motion ⌊ _D_ /2⌋ is described the bulk action S[D] = ∫D ∑ _p_ =0 _αp_ L _p_ where L _p_ = _**µ** a_ 1 _b_ 1 _...apbp_ **Ω** _[a]_[1] _[b]_[1] ∧ _..._ ∧ **Ω** _[a][p][b][p]_ is the _p_ th Euler density, and _αp_ is an arbitrary real coefficient. Given that any open region with compact closure D has a bound- 

FIG. 2. The gluing of two regions (D1 _,_ **g** 1) and (D2 _,_ **g** 2) at a common spacelike boundary (Σ[′] _, h_[′] ). 

ary _∂_ D, we should add to this the naturally corresponding boundary action S[ _∂_ D] = −∫ _∂_ D ∑⌊ _pD_ =1/2⌋ _αp_ Q _p_ , where Q _p_ is the Chern-Simons form corresponding to the Euler density L _p_ (so, for any 2 _m_ -dimensional compact manifold M with boundary _∂_ M, the Euler characteristic is _χ_ (M) = ∫M L _m_ −∫ _∂_ M Q _m_ , by the Chern-Gauss-Bonnet theorem [6–8]; see [9] for helpful explicit formulae). 

An important feature of the boundary term is emphasized by Hawking [10]. Consider gluing two open regions D1 and D2 together at a common boundary Σ[′] (see Fig. 2). For the metric to be continuous, the metrics on (D1 _,_ **g** 1) and (D2 _,_ **g** 2) must induce the same metric _h_[′] on Σ[′] . It is then natural to require that the action is additive, _i.e._ , the action for D1 ∪D2 should be the sum of the actions for D1 and D2. In the path integral formulation of quantum gravity, the amplitude to go from spatial slice Σ1 (with metric _h_ 1) to spatial slice Σ2 (with metric _h_ 2) is given by the path integral of e _[i]_[S] over all intervening space-times (M _,_ **g** ) starting at (Σ1 _,h_ 1) and ending at (Σ2 _,h_ 2). The additivity of the action ensures that path integral amplitudes satisfy the usual quantum mechanical composition rule 

**==> picture [239 x 22] intentionally omitted <==**

when we sum over all intermediate 3-geometries (Σ[′] _,h_[′] ). 

The bulk action S[D] does _not_ satisfy this condition. However, including the boundary term by defining Sgr[D] = S[D] + S[ _∂_ D] precisely fixes the problem. Thus, this combination is the most natural gravitational action, and the one we shall consider here. Specializing to 4D space-time, the Lagrangian consists of three bulk terms: L0, L1 and L2 (the cosmological constant, Einstein-Hilbert, and Gauss-Bonnet terms, respectively); and two boundary terms: Q1 and Q2 (the Gibbons- 

3 

Hawking-York term [11, 12] and Myers term [9], respectively). Since both the Gauss-Bonnet term ∫L2 and its counterpart Q2 are topological, they may be important quantum mechanically, but may be ignored when considering the classical variational problem. Hence, the classically allowed configurations are governed by 

**==> picture [216 x 39] intentionally omitted <==**

1 where SEH ∶= ∫ 16 _π_[⋆(] _[R]_[ −][2Λ][)][is][the][Einstein-Hilbert] action, SGHY is the Gibbons-Hawking-York action, _g_ is the induced metric on _∂_ D, _n_ is the outward-pointing unit normal, _K_ ∶= 2[1][£] _[n] g_ is the second fundamental form of _∂_ D and _ϵ_ = _g_ ( _n,n_ ) = +1 (−1) for spacelike (timelike) _n_ . 

In order to properly extend (3) to a singular boundary, one must keep in mind that we cannot vary the action with respect to the metric **g** at the singular boundary, as it may be ill-defined there. To overcome this difficulty, we use the _tetrad formalism_ [13, 14]. To check whether a metric **g** that solves the bulk equations of motion _also_ satisfies the requisite boundary condition at its spacelike singularity, we first express **g** in the vicinity of its singular boundary in a synchronous-like gauge: 

**==> picture [176 x 13] intentionally omitted <==**

where _t_ ≥ 0, with _t_ = 0 at the singularity and _e[i]_ , _i_ = 1 _,_ 2 _,_ 3 are 1-forms that, together with _dt_ , form a co-frame in any neighborhood of the singularity. The 3-metric _gij_ ( _t,x_ ) is a fixed classical solution of the bulk Einstein-matter equations in synchronous gauge. We then consider variations of the coframe _e[i]_ , keeping _dt_ and _gij_ fixed. These variations have the form _δe[i]_ = _f[i] j[e][j]_[,][with] _[f][ i] j_[arbitrar-] ily chosen, smooth compactly supported functions, and induce corresponding metric variations _δ_ **g** = 2 _f_ ( _ij_ ) _e[i]_ ⊗ _e[j]_ . 

Provided that the variation of the Lagrangian of the matter fields does not yield boundary terms (which is the case, for example, for perfect fluids), the on-shell variation of the total action is given by: 

**==> picture [236 x 23] intentionally omitted <==**

where _δ_ **e** represents the variation with respect to the coframe { _e[i]_ }, and _µt_ is the induced volume form of the constant time slice Σ _t_ . Since the matrix-valued variation _f[j] i_[is][arbitrary][and][smooth][up][to][the][boundary,][(5)][is] equivalent to ( _K[i] j_ − t ~~r~~ _g_ ~~_[K]_~~ _[ δ][i] j_[)] _µt_ → 0 in the limit _t_ → 0. Taking the trace of this equation yields t ~~r~~ _g[K] µt_ → 0 in the limit _t_ → 0, which then gives us the condition 

**==> picture [174 x 13] intentionally omitted <==**

Note that one is not allowed to lower or raise indices in (6), if the metric tensor is ill-defined at the singularity. 

## **APPLICATION TO COSMOLOGY** 

Let us now apply this formalism to some interesting cosmological solutions of the Einstein-fluid field equations. One class of space-times that _do_ satisfy (6) are radiation-dominated cosmologies with _P_ =[1] 3 _[ρ]_[,][emerging] from isotropic singularities with line elements of the form 

**==> picture [205 x 13] intentionally omitted <==**

**==> picture [246 x 64] intentionally omitted <==**

These are the _conformally-regular geometries_ studied by Tod, Newman and others [15–17]. 

A family of geometries that do _not_ satisfy (6) consists of space-times whose induced volume form on constant _t_ slices, in the _Constant Mean Curvature (CMC)_ gauge, satisfies _µt_ = O( _t[δ]_ ), where 0 < _δ_ ≤ 1. Since t ~~r~~ _g_ ~~_[K]_~~[∼][1][/] _[t]_[,] it follows that t ~~r~~ _g_ ~~_[K]_~~ _µt_ = O( _t[δ]_[−][1] ) ≠ 0 in the limit _t_ → 0. A subclass of such geometries are homogeneous (but anisotropic) _Kasner-like geometries_ of the form 

**==> picture [183 x 26] intentionally omitted <==**

where Σ is a 3-manifold with co-frame _e[i]_ , and the _pi_ are functions on Σ satisfying ∑ _i pi_ = 1. Solutions like these occur both in pure gravity (where ∑ _i p_[2] _i_[=][ 1)][and][also][for] stiff matter, or massless scalars, where ∑ _i p_[2] _i_[<][ 1][[18–21].] A much more general class of such geometries are the socalled _BKL spacetimes_ [22–25], which are conjectured to represent the generic behavior of a metric near a spacelike singularity: since these geometries are locally Kasner-like near the singularity, they are also incompatible with (6). 

The next result (proven in the Appendix) shows that, for nearly isotropic FLRW backgrounds and linear perturbations, (6) is equivalent to conformal regularity at the bang together with reflecting boundary conditions for the admissible perturbations. 

**Theorem.** Suppose (Σ _,γ_ ) is a closed, homogeneous and isotropic 3-manifold without boundary and constant curvature K = 0 _,_ ±1, and (M _,_[0] **g** ) is the corresponding FLRW solution to the Einstein field equations, where the matter is modeled by a perfect fluid with equation of state _P_ = _wρ_ , with _w_ a constant. 

1. If 0 ≤ _w_ < 1, the solution (M _,_[0] **g** ) satisfies (6), and is therefore a critical point of the action. For stiff fluids, _w_ = 1, the on-shell action is not finite. 

2. For 0 ≤ _w_ < 1, the perturbations _δ_ **g** that satisfy the linearized version of (6) (Eq. (20) below) obey 

**==> picture [174 x 28] intentionally omitted <==**

4 

where _η_ is the conformal time, _ϕB_ is the Bardeen potential, and _hij_ are the tensor perturbations. No vector perturbations are allowed and the perturbed geometry is conformally regular. In the special cases of dust or perfect radiation, the perturbations are analytic in _η_ at _η_ = 0 and invariant under the reflection _η_ →− _η_ . 

## **DISCUSSION** 

Motivated by the path integral formulation of quantum gravity, we have proposed that the action principle for general relativity be extended to space-times whose boundary includes a spacelike singularity. This extension leads to the on-shell boundary conditions (6) at a singular boundary, which restrict the admissible initial data. In particular, these conditions favor conformally regular geometries (like FLRW hot big bang models) and exclude anisotropic Kasner-like and chaotic BKL-type behavior. For linear perturbations around FLRW cosmologies, we have shown that the same variational principle is equivalent to imposing reflecting boundary conditions at the big bang. Newman and others have studied the nonlinear Einstein-fluid equations for a radiation-dominated universe near conformally-regular singularities where the freely specifiable data reduce to the initial conformal 3- geometry [15–17, 26–28], with similar findings. This leads us to conjecture that the variational condition (6) selects the conformally regular 4-geometries more generally. 

The action principle presented here provides a variational underpinning for _CPT_ -symmetric cosmologies [29– 32]. Instead of enforcing _CPT_ -symmetric boundary conditions at the big bang via the method of images, applied across the bang, the same _CPT_ -symmetric reflecting boundary conditions here emerge from the gravitational action principle when we treat the big bang as a free boundary. With this boundary condition, a _CPT_ - symmetric universe naturally appears as the dominant semi-classical saddle of the Lorentzian path integral. 

We are thus led to explore an alternative to Hartle and Hawking’s no-boundary proposal [33], namely the conjecture that the initial boundary to space-time was free. In both cases, initial conditions at the big bang are not imposed by hand, but are derived from a simple postulate concerning the gravitational path integral. The implementation of the two proposals are, however, quite different. In the no-boundary proposal, the wavefunction of the universe for a prescribed spatial closed 3-geometry (Σ _,h_ ) is defined by a formal integration over a class of compact _Euclidean_ 4-geometries whose only boundary is (Σ _,h_ ). The corresponding semi-classical boundary conditions for the geometry and matter fields are then obtained from this Euclidean prescription. Here, by contrast, we begin with the _Lorentzian_ gravitational path integral in the semi-classical approximation and 

ask whether the saddle-point approximation can remain meaningful when a singular boundary is included. We find that it can, provided that the singularity satisfies the _free boundary condition_ (6). The admissible saddles are then precisely the conformally regular geometries with reflecting initial conditions. 

By being formulated in Lorentzian signature, our proposal avoids some of the technical difficulties that the noboundary proposal faces [34–37]. It falls short of being a fully quantum prescription for the initial boundary of the universe but does, perhaps, suggest a natural route towards such a prescription. In canonical quantum gravity, where the 3-geometry _g_ is the configuration variable, its conjugate momentum is given by Π _[ij]_ ∶= ( _K[ij]_ −t ~~r~~ _g_ ~~_[K]_~~ _g_ ~~_[i]_~~ _[j]_ ) _µ._ Equivalently, lowering one index with _g_ , the relevant mixed momentum is Π _[i] j_ . To generalize (6) to quantum cosmology, one would have to resolve the operator ordering problem in both the boundary condition and the constraints imposed by diffeomorphism invariance. 

Note that the boundary condition (6) does _not_ apply to boundaries at infinite (spacelike or timelike) geodesic distance (such as the AdS boundary, or the asymptotically dS boundary of our own universe), since a compact region D of a (pseudo-)Riemannian manifold has finite volume, and hence cannot also intersect a boundary at infinity. The fact that Eq. (6) constrains the past (big bang) boundary of our universe to a special (low entropy) state, but does not constrain the future (asymptotically dS) boundary, neatly accords with the second law of thermodynamics. 

However, the boundary condition (6) _does_ apply to boundaries at finite (spacelike or timelike) geodesic distance, such as those formed inside a black hole by gravitational collapse. Given that the geometry of spherical collapse is Kasner-like, and generic collapse is conjectured to be of BKL type, these interior solutions are also incompatible with the free boundary condition (6). On the other hand, the black mirror construction [38] in which two symmetric black hole exteriors are glued at their common boundary (which, in the stationary case is the event horizon), _is_ compatible with (6) (since there is no interior). In forthcoming work, we show that the generalization of the boundary condition (6) for null boundaries is satisfied at the black mirror’s surface, so one can reinterpret the black-mirror as a one-sided solution with the black mirror’s surface as an internal null boundary. This generalizes the black mirror’s surface in the fully dynamical (non-stationary) case, where it is no longer the same as the event horizon. Thus, the criterion (6) acts as a filter of sorts, not ruling out all singularities, but providing a selection criterion. This agrees with Horowitz and Myers’ proposal [39] that quantum gravity should not eliminate all singularities, but rather restrict the class of “physically acceptable” singularities. 

5 

## **ACKNOWLEDGMENTS** 

We are grateful to Bruce Allen, Guillaume Bossard, Job Feldbrugge, Andr´es Franco-Grisales, Badri Krishnan, Jean-Luc Lehners, and Hans Ringstr¨om for stimulating discussions that contributed significantly to this work. LB and NT are supported by the STFC Consolidated Grant ‘Particle Physics at the Higgs Centre’, and NT is supported by the Higgs Chair at the University of Edinburgh. Research at Perimeter Institute is supported by the Government of Canada, through Innovation, Science and Economic Development, Canada and the Province of Ontario through the Ministry of Research, Innovation and Science. 

## **Proof of the equivalence between reflecting initial conditions and the free boundary condition** 

Throughout, (M _,_ **g** ) will denote a four-dimensional Lorentzian manifold, with the “mostly positive” signature convention; bold letters will denote tensor fields defined on M, while non-bold letters will denote tensor fields defined on a hypersurface of M; **e** _a_ = _e[µ] a[∂][µ]_[is][a] local frame (or vierbein) on the tangent bundle _T_ M; **e** _[a]_ = _e[a]_[is][the][corresponding][dual][co-frame][on][the] _µ[dx][µ]_ cotangent bundle _T_[∗] M satisfying **e** _[a]_ ( **e** _b_ ) = _e[a] µ[e] b[µ]_[=] _[ δ] b[a]_[;] **[D]** is the Levi-Civita (metric-compatible, torsion-free) connection on M, and _**ω**[a] b_[is][the][corresponding][connec-] tion one-form. We denote by _**µ**_ the volume 4-form of M, and its interior product with elements of { **e** _a_ } by _**µ** a_ = _**µ**_ ( **e** _a,_ ⋅), _**µ** ab_ = _**µ**_ ( **e** _a,_ **e** _b,_ ⋅), etc. Given any hypersurface, _µ_ will denote its induced volume form, and similarly, _µa_ ∶= _µ_ ( **e** _a,_ ⋅) _, µab_ ∶= _µ_ ( **e** _a,_ **e** _b,_ ⋅) _,_ etc. Indices _i,j,..._ take values in {1 _,_ 2 _,_ 3}, while _a,b,..._ take values in {0 _,_ 1 _,_ 2 _,_ 3}. Lastly, given any vector **u** = _u[a]_ **e** _a_ , we denote by **u**[♭] = _ua_ **e** _[a]_ the 1-form resulting by “lowering the index” of **u** . 

To prove the theorem, we will briefly present an action principle for perfect fluids, as formulated in [40, 41]. The kinematic state of a one-component perfect fluid is determined by a timelike unit vector field **u** , representing its velocity. Each worldline represents a fluid parcel. Thus, interpreting a perfect fluid as a timelike congruence means that its equations of motion are derived by varying each worldline individually. This is accomplished by locally labeling each worldline with _Lagrangian coordinates_ a[1] _,_ a[2] _,_ a[3] , that are by definition conserved along each flowline of the fluid, _i.e._ , £ _u_ a _[i]_ = 0 for all _i_ = 1 _,_ 2 _,_ 3 _._ Considering conservation of mass and entropy, 

**==> picture [176 x 13] intentionally omitted <==**

where _n_ and _s_ are the particle number and entropy density, the fluid’s action is then given by 

**==> picture [186 x 14] intentionally omitted <==**

where 

**==> picture [175 x 21] intentionally omitted <==**

**==> picture [174 x 13] intentionally omitted <==**

Here, Φ _,_ Θ and _bi_ are Lagrange multipliers. The variation with respect to the velocity **u** yields the Clebsch decomposition of the velocity 

**==> picture [190 x 13] intentionally omitted <==**

where _ρ_ and _P_ are the energy density and pressure, respectively. The variations with respect to _n_ and _s_ yield 

**==> picture [175 x 11] intentionally omitted <==**

where _µ_ and _T_ are the chemical potential and temperature of the fluid. The on-shell action and its variation are given by 

**==> picture [225 x 66] intentionally omitted <==**

where **T** = ( _ρ_ + _P_ ) **u**[♭] ⊗ **u**[♭] + _P_ **g** is the stress-energy tensor of perfect fluids. Using the conservation laws, one can immediately deduce that the boundary term (16b) is finite at the big bang, and that Φ and Θ are the “potentials” of the thermodynamic variables _µ_ and _T_ , and we can always fix them at the big bang without over-constraining the physical variables. This leaves the boundary term ∫ _∂_ D _[b] i[δ]_[a] _[i]_[ ⋆] **[u]**[♭] _[.]_[This][term][can][either][vanish][by][fixing][the] initial positions of the fluid parcels ( _δ_ a _[i]_ = 0), or by setting _bi_ = 0. For adiabatic fluids ( _s_ = const.), this implies that the vorticity of the fluid is zero. The vorticity is sourced by vector (metric) perturbations which, as we shall show later, are forced to vanish by the condition (6), proving that the free boundary problem is self-consistent. 

Thus, to judge whether the solution is a critical point to the action, one has to determine whether the on-shell action is finite at any region D. Taking the trace of Einstein’s field equation and assuming non-zero cosmological constant, we have _R_ ∼ _ρ_ . Using cosmic time, we have 

**==> picture [221 x 13] intentionally omitted <==**

**==> picture [19 x 11] intentionally omitted <==**

so that 

**==> picture [179 x 14] intentionally omitted <==**

which is integrable for 0 ≤ _w_ < 1 and logarithmically divergent for _w_ = 1. 

In order to prove (2), we derive the first order correction to the boundary condition (6). Given that, 

**==> picture [195 x 12] intentionally omitted <==**

6 

where the omitted terms involve higher order, it follows that the boundary condition for the perturbations is 

**==> picture [162 x 17] intentionally omitted <==**

To correctly identify these perturbations, we will use the ADM ansatz 

**==> picture [241 x 12] intentionally omitted <==**

The second fundamental form of the surfaces of constant _η_ is given by 

**==> picture [183 x 22] intentionally omitted <==**

where ∇ is the induced connection, and the induced volume form is _µt_ = √det( _gij_ ) _d_[3] _x_ . A straightforward but tedious calculation shows that for perturbations around FLRW, we have 

**==> picture [229 x 47] intentionally omitted <==**

**==> picture [222 x 22] intentionally omitted <==**

where _γ_ is a 3-metric of constant curvature K = 0 _,_ ±1 and Vol _γ_ = √det( _γij_ ) _d_[3] _x_ is the positively-oriented volume form corresponding to _γ_ . 

Scalar perturbations. 

Because there is no anisotropic stress, the two Bardeen potentials _ϕB,ψB_ are equal ( _ϕB_ = _ψB_ = _ϕ_ ), and the perturbations to the metric in the longitudinal gauge are 

**==> picture [200 x 16] intentionally omitted <==**

which results in 

**==> picture [204 x 22] intentionally omitted <==**

which is manifestly gauge-invariant. 

Vector perturbations. 

A general vector perturbation (see [42]) is given by 

**==> picture [195 x 16] intentionally omitted <==**

where _B,E_ are divergence free 1-forms. The gauge symmetry of vector perturbations is 

**==> picture [181 x 11] intentionally omitted <==**

where _ξ_ is an arbitrary, divergence-free 1-form with no time components. The gauge-invariant quantity is 

**==> picture [153 x 11] intentionally omitted <==**

Thus, the natural gauge choice is the _vector gauge_ , in which _E_ = 0 and V = _B_ . In this gauge, one can easily deduce that 

**==> picture [190 x 14] intentionally omitted <==**

It should be noted that V is unique up to a Killing vector, for if ∇( _i_ V _j_ ) = 0, then under a gauge transformation from the vector gauge to the synchronous gauge: 

**==> picture [199 x 20] intentionally omitted <==**

the vector perturbations result in a zero contribution to the metric. 

Tensor perturbations. 

The tensor perturbations are automatically gauge invariant, and are given by 

**==> picture [154 x 16] intentionally omitted <==**

where _hij_ is transverse and traceless, _i.e._ , 

**==> picture [156 x 13] intentionally omitted <==**

Then, a straightforward calculation shows 

**==> picture [186 x 22] intentionally omitted <==**

Having expressed the perturbation _δ_ ( _K[i] jµt_ ) in gaugeinvariant form, the next step is to investigate the implication of the conditions _δ_ ( _K[i] jµt_ ) → 0 as _t_ → 0. We will show that these conditions imply V = 0, and that _ϕB_ and _hij_ satisfy (10). The proof is as follows. First, we show that the contribution (25) of the singular scalar modes diverge, whereas the contributions (29) and (33) of singular vector and tensor modes are bounded. This discards the singular scalar modes. The last step in proving (10) is to show that the vector and tensor contributions cannot cancel each other out, which would imply that the singular modes must vanish individually. The regular modes, _i.e._ , those that are bounded at _η_ = 0, are precisely those that satisfy (10) (see [29, 30]). To complete the form, we will extract a perturbation in the synchronous gauge, in which the condition (6) was formulated. 

Step 1. _δ_[(] _[S]_[)] ( _K[i] jµt_ ) diverges. 

Assuming that the perturbations are adiabatic, the equation for the Bardeen potential is of the form 

**==> picture [191 x 14] intentionally omitted <==**

where _F_[ˆ] = −∆ _γ_ + _f_ , and _f_ is a function of _η_ that is continuous at _η_ = 0. In the limit _η_ → 0, we have, 

**==> picture [198 x 24] intentionally omitted <==**

7 

and therefore the asymptotic behaviour of _ϕB_ is described by the equation 

**==> picture [184 x 26] intentionally omitted <==**

The asymptotics for the derivative, and consequently _δ_[(] _[S]_[)] ( _K[i] jµt_ ), are derived by integrating the equation above. The ones whose derivative is non-zero at _η_ = 0 scale as 

**==> picture [229 x 13] intentionally omitted <==**

thus showing that their contribution to the boundary condition indeed diverges. 

Step 2. _δ_[(] _[V]_[ )] ( _K[i] jµt_ ) is bounded. 

The vector gauge-invariant vector perturbation is obtained by integrating the equation 

**==> picture [176 x 12] intentionally omitted <==**

which is given by (A2.9) in [42], and the fact that there is no anisotropic stress, and gives us 

**==> picture [157 x 21] intentionally omitted <==**

where _Fij_ is a symmetric tensor satisfying _∂ηFij_ = 0. Simple substitution shows 

**==> picture [178 x 14] intentionally omitted <==**

and therefore its contribution to the boundary action is constant. 

Step 3. _δ_[(] _[T]_[ )] ( _K[i] jµt_ ) is bounded. 

The equation describing the tensor modes is given by 

**==> picture [176 x 15] intentionally omitted <==**

where F[ˆ] = −∆ _γ_ + 2K. As with the scalar modes, the asymptotic behaviour of the tensor modes is described by the equation 

**==> picture [179 x 24] intentionally omitted <==**

Integrating this equation yields 

**==> picture [176 x 14] intentionally omitted <==**

proving that _δ_[(] _[T]_[ )] ( _K[i] jµt_ ) is indeed bounded at _η_ → 0. Step 4. Elimination of all singular modes. 

Suppose _δ_[(] _[V]_[ )] ( _K[i] jµt_ ) = − _δ_[(] _[T]_[ )] ( _K[i] jµt_ ). Then, it follows that the _Fij_ is transverse-traceless, as the limit of a transverse-traceless tensor. Taking the contraction of the Riemann tensor for ∇, we have 

**==> picture [189 x 21] intentionally omitted <==**

where K is the (constant) curvature of (Σ _,γ_ ). On the other hand, since Σ is a closed manifold without boundary, the divergence theorem implies 

**==> picture [227 x 44] intentionally omitted <==**

This in turn leads to, ∇( _i_ V _j_ ) = 0, and therefore _Fij_ = 0. Since vector modes cannot cancel the nonzero boundary contributions of singular tensor modes, all singular modes must vanish identically 

Step 5. Derivation of the explicit perturbation. 

Without loss of generality, we can assume that the coframe is the coordinate co-frame, _i.e._ , _e[i]_ = _dx[i]_ . The general, non-singular perturbations to { _e[i]_ } are given by 

**==> picture [196 x 22] intentionally omitted <==**

where the indices raised by _γij_ , and 

**==> picture [232 x 52] intentionally omitted <==**

To conclude the proof, we need to show that _ϕ_ and _E_ are finite. For sufficiently small _η_ 0 > 0, we have 

**==> picture [231 x 18] intentionally omitted <==**

**==> picture [231 x 20] intentionally omitted <==**

proving that the variations { _δe[i]_ } are well-defined, assuming sufficiently regular initial data at _η_ = _η_ 0. 

- [1] S. W. Hawking and G. F. R. Ellis, _The Large Scale Structure of Space-Time_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, 1973). 

- [2] D. Christodoulou, _The Action Principle and Partial Differential Equations_ , Annals of Mathematics Studies No. 146 (Princeton University Press, 2000). 

- [3] J. Polchinski, _String theory. Vol. 1: An introduction to the bosonic string_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, 2007). 

- [4] D. Lovelock, J. Math. Phys. **12** , 498 (1971). 

- [5] D. Lovelock, J. Math. Phys. **13** , 874 (1972). 

- [6] S.-S. Chern, Annals of Mathematics **45** , 747 (1944). 

- [7] S.-s. Chern, Annals of Mathematics **46** , 674 (1945). 

- [8] T. Eguchi, P. B. Gilkey, and A. J. Hanson, Physics reports **66** , 213 (1980). 

- [9] R. C. Myers, Physical Review D **36** , 392 (1987). 

8 

- [10] S. W. Hawking, The path integral approach to quantum gravity, in _General Relativity: An Einstein Centenary Survey_ (Cambridge University Press, 1979) pp. 746–789. 

- [41] K. Tzanavaris (2026), in preparation. 

[42] J. M. Stewart, Class. Quant. Grav. **7** , 1169 (1990). 

- [11] J. W. York, Phys. Rev. Lett. **28** , 1082 (1972). 

- [12] G. W. Gibbons and S. W. Hawking, Phys. Rev. D **15** , 2752 (1977). 

- [13] N. Straumann, _General Relativity_ , 2nd ed., Graduate Texts in Physics (Springer, 2013). 

- [14] K. Krasnov, _Formulations of General Relativity: Gravity, Spinors and Differential Forms_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, 2020). 

- [15] K. P. Tod, Classical and Quantum Gravity **8** , L77 (1991). 

- [16] R. P. A. C. Newman, Proceedings of the Royal Society of London. Series A: Mathematical and Physical Sciences **443** , 473 (1993). 

- [17] R. P. A. C. Newman, Proceedings of the Royal Society of London. Series A: Mathematical and Physical Sciences **443** , 493 (1993). 

- [18] L. Andersson and A. D. Rendall, Commun. Math. Phys. **218** , 479 (2001), arXiv:gr-qc/0001047. 

- [19] G. Fournodavlos, I. Rodnianski, and J. Speck, J. Am. Math. Soc. **36** , 827 (2023), arXiv:2012.05888 [math.AP]. 

- [20] G. Fournodavlos and J. Luk, Am. J. Math. **145** , 1183 (2023), arXiv:2003.13591 [gr-qc]. 

- [21] N. Athanasiou and G. Fournodavlos, Commun. Math. Phys. **406** , 252 (2025), arXiv:2412.16630 [math.AP]. 

- [22] V. A. Belinsky, I. M. Khalatnikov, and E. M. Lifshitz, Adv. Phys. **19** , 525 (1970). 

- [23] V. a. Belinsky, I. m. Khalatnikov, and E. m. Lifshitz, Adv. Phys. **31** , 639 (1982). 

- [24] T. Damour, M. Henneaux, B. Julia, and H. Nicolai, Physics Letters B **509** , 323 (2001), arXiv:hep-th/0103094 [hep-th]. 

- [25] M. J. Perry, JHEP **05** (161), arXiv:2301.03443 [hep-th]. 

- [26] C. M. Claudel and K. P. Newman, Proceedings of the Royal Society of London Series A **454** , 1073 (1998). 

- [27] K. Anguige and K. P. Tod, Annals of Physics **276** , 257 (1999), arXiv:gr-qc/9903008 [gr-qc]. 

- [28] K. Anguige and K. P. Tod, Annals of Physics **276** , 294 (1999), arXiv:gr-qc/9903009 [gr-qc]. 

- [29] L. Boyle, K. Finn, and N. Turok, Phys. Rev. Lett. **121** , 251301 (2018), arXiv:1803.08928 [hep-ph]. 

- [30] L. Boyle, K. Finn, and N. Turok, Annals of Physics **438** , arXiv:1803.08930 (2022), arXiv:1803.08930 [hep-ph]. 

- [31] N. Turok and L. Boyle, Phys. Lett. B **849** , 138443 (2024), arXiv:2201.07279 [hep-th]. 

- [32] L. Boyle and N. Turok, Phys. Lett. B **849** , 138442 (2024), arXiv:2210.01142 [gr-qc]. 

- [33] J. B. Hartle and S. W. Hawking, Phys. Rev. D **28** , 2960 (1983). 

- [34] J. Feldbrugge, J.-L. Lehners, and N. Turok, Phys. Rev. D **95** , 103508 (2017), arXiv:1703.02076 [hep-th]. 

- [35] J. Feldbrugge, J.-L. Lehners, and N. Turok, Phys. Rev. Lett. **119** , 171301 (2017), arXiv:1705.00192 [hep-th]. 

- [36] J. Feldbrugge, J.-L. Lehners, and N. Turok, Phys. Rev. D **97** , 023509 (2018), arXiv:1708.05104 [hep-th]. 

- [37] J.-L. Lehners, Phys. Rept. **1022** , 1 (2023), arXiv:2303.08802 [hep-th]. 

- [38] K. Tzanavaris, L. Boyle, and N. Turok, arXiv e-prints , arXiv:2412.09558 (2024), arXiv:2412.09558 [hep-th]. 

- [39] G. T. Horowitz and R. C. Myers, Gen. Rel. Grav. **27** , 915 (1995), arXiv:gr-qc/9503062. 

- [40] B. F. Schutz, Phys. Rev. D **2** , 2762 (1970). 

