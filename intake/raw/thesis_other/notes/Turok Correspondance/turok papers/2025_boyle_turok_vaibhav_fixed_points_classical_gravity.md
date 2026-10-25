**Fixed points of classical gravity coupled with a Standard-Model-like theory** 

Latham Boyle,[1, 2] Neil Turok,[1, 2] and Vatsalya Vaibhav[1] 

> 1 _Higgs Centre for Theoretical Physics, James Clerk Maxwell Building, Edinburgh EH9 3FD, UK_ 

> 2 _Perimeter Institute for Theoretical Physics, Waterloo, Ontario N2L 2Y5, Canada_ 

Coupling quantum field theory (QFT) - even free QFT - to gravity leads to well-known problems. In particular, the stress tensor _Tµν_ (gravity’s source) and its correlators typically diverge in the UV, creating a conflict between the wildly inhomogeneous spacetime we expect quantum mechanically and the weakly-curved, macroscopic spacetime we observe. Are there QFTs for which these divergences cancel? Here, for simplicity, we consider free quantum fields on a classical curved background. The aforementioned divergences are related to the running of the gravitational couplings. We calculate the corresponding beta functions, identifying a special class of QFTs with UV fixed points at which _⟨Tµν ⟩_ and all its correlators _⟨T . . . T ⟩_ are UV finite. An intriguing example is a theory like the Standard Model (including right-handed neutrinos) with 12 gauge fields, 3 generations of 16 Weyl fermions and 36 four-derivative (Fradkin-Tseytlin) scalars. In the infrared, this theory has a positive Newton’s constant _G_ and an arbitrarily small cosmological constant Λ. 

## **I. INTRODUCTION** 

Consider a quantum field theory (QFT) on a classical, curved spacetime background [1–3]. To renormalize it, local counterterms depending on the background metric and curvature are required in the Lagrangian. The coefficients of these “gravitational” terms undergo renormalization group (RG) flow [4–9] (although we are not quantizing gravity) [1–3, 10–12]. Can this flow have fixed points where the corresponding gravitational beta functions vanish? If so, what is their significance? 

Recall that in flat spacetime, a QFT is only UV-complete if it flows to a UV fixed point. If it does not, it can only be a low-energy effective description. Even if it _is_ UV-complete, problems arise in coupling it to gravity. Correlators of the stress tensor _Tµν_ , gravity’s source, are typically afflicted by UV divergences [1, 13], raising a profound puzzle: why is spacetime apparently so gently curved when the source for gravity diverges so badly due to short wavelength fluctuations? And does a UV/continuum limit for spacetime even exist? One possibility is that QFT is only valid up to a cutoff of order the Planck scale _mP l_ [14]. Even then, quantum zero-point fluctuations in the stress tensor would be expected to be _∼ m_[4] _P l_[,][giving][rise] to a wildly curved spacetime at odds with the wellordered, macroscopic universe we observe. 

In this Letter, we point out an alternative. We identify a special class of QFTs which possess gravitational fixed points (fixed points at which all beta functions, _including_ the gravitational ones, vanish). As we shall explain (see Sec. VI), the stress tensor correlators in these theories are completely free of UV divergences. Thus, _a priori_ , these QFTs have a better chance of coupling sensibly to gravity. Furthermore, one of them is intriguingly close to the Standard Model (SM) of particle physics. 

Previous work [12] computed the gravitational _β_ functions due to ordinary quantum matter fields, _i.e._ , gauge fields, spinor fields, and 2-derivative scalars. From these results, for the _β_ function of the _R_[2] coupling to vanish, the matter content must 

be restricted to _conformally coupled_ fields.[1] But _conventional_ conformally coupled fields are insufficient to cancel the other gravitational _β_ functions. 

However, a new ingredient changes the story: Fradkin and Tseytlin [15, 16] (and later Paneitz [17]) noticed that there are actually _two_ ways to conformally couple a scalar field to gravity in four dimensions: via the conventional two-derivative (“Klein-Gordon” or “KG”) action [18, 19], or via a four-derivative (“Fradkin-Tseytlin” or “FT”) action [15, 16]. Here, we extend the calculation of the gravitational beta functions to include FT scalars. Gravitational fixed points then exist, but are rare. 

In particular, let _n_ 1, _n_ 1 _/_ 2, _n_ 0 and _n[′]_ 0[denote][the] number of gauge fields, Majorana or Weyl spinors, KG scalars and FT scalars, respectively. As we shall see, canceling the gravitational beta functions requires _n_ 1 _/_ 2 = 4 _n_ 1, _n[′]_ 0[=][3] _[n]_[1][,][and] _[n]_[0][=][0][(no] fundamental KG scalars). Since an FT scalar has twice as many degrees of freedom as a KG scalar [20], such a theory has equal numbers of bosonic and fermionic degrees of freedom. Furthermore, the ratio of vector, spinor, and scalar degrees of freedom is 1 : 4 : 6, as in maximal ( _N_ = 4) flat spacetime supersymmetry. 

One such fixed point is particularly intriguing from a phenomenological standpoint. Consider the SM’s _n_ 1 = 8 + 3 + 1 = 12 gauge fields and _n_ 1 _/_ 2 = 3 _×_ 16 = 48 Weyl spinors (including right-handed neutrinos). As previously noted [21], adding _n[′]_ 0[= 36][FT][scalars][(and][no][KG][scalars,][as] appropriate if the SM Higgs is composite), cancels the leading-order vacuum energy and _a_ and _c_ Weyl anomalies. Furthermore, FT scalars can provide a non-inflationary explanation of the observed spectrum of primordial density perturbations [22]. The renormalization group (RG) analysis here is more powerful, allowing us to study the flow of Newton’s constant _G_ .[2] We find _G_ is constant in the IR, with the correct sign, provided the continuation to Eu- 

> 1Other indications that conformally coupled fields couple more consistently to gravity have previously been emphasized _e.g._ in Section 2.4 in [1]. 

> 2One must carefully distinguish different definitions of 

2 

clidean signature is performed with due care, in accordance with realistic hot big bang cosmology. 

## **II. SCALE-INVARIANT MATTER ON A CLASSICAL SPACETIME BACKGROUND** 

Consider the Euclidean action _S_ mat for a collection of free fields: _n_ 1 gauge fields _Aµ_ , _n_ 1 _/_ 2 Weyl or Majorana spinor fields _ψ_ , _n_ 0 two-derivative (KG) scalars _χ_ , and _n[′]_ 0[four-derivative (FT) scalars] _[ φ]_[, all] conformally coupled to a classical curved spacetime background with metric _gµν_ (and tetrad _eµ[a]_[):] 

**==> picture [205 x 53] intentionally omitted <==**

with ∆4 = □[2] +(2 _R[µν] −_[2] 3 _[Rg][µν]_[)] _[∇][µ][∇][ν]_[+][1] 3[(] _[∇][µ][R]_[)] _[∇][µ]_ (the Fradkin-Tseytlin-Paneitz operator [15–17]). This action is invariant under the Weyl symmetry _gµν →_ Ω[2] _gµν_ , _eµ[a][→]_[Ω][1] _[e] µ[ a]_[,] _[A][µ][→]_[Ω][0] _[A][µ]_[,] _ψ →_ Ω _[−]_[3] _[/]_[2] _ψ_ , _χ →_ Ω _[−]_[1] _χ_ , _φ →_ Ω[0] _φ_ . 

To _S_ mat, we add the gravitational action 

**==> picture [205 x 53] intentionally omitted <==**

where _R_ is the Ricci scalar, Λ is the cosmological constant, _C_[2] = _Rαβγδ_[2] _[−]_[2] _[R] αβ_[2][+] 3[1] _[R]_[2][ is the square of] the Weyl tensor, and _E_ = _Rαβγδ_[2] _[−]_[4] _[R] αβ_[2][+] _[R]_[2][is the] Euler density (or Gauss-Bonnet term).[3] This local action, including only terms up to four derivatives, suffices to renormalize the UV divergences arising from quantizing the matter and to determine all of the corresponding gravitational _β_ -functions. 

## **III. CONFORMAL WICK ROTATION** 

To renormalize the theory, we analytically continue to Euclidean spacetime in which the metric has a definite signature. Conventionally, QFT is studied in maximally symmetric spacetimes (Minkowski, dS or AdS) where the continuation is obvious. However, the real universe is instead 

the running of the gravitational couplings, which have different meaningins, and confounding them can lead to confusion. In particular, in this paper we study the running defined by the Exact Renormalization Group Equation (ERGE) for the effective action [23] (see Sec. IV below), and with this definition the dimensionful gravitational couplings _do_ run. By contrast, using a different definition (the running of Lorentzian scattering amplitudes with respect to external momenta) it has been argued that the gravitational couplings do _not_ run [24]. 

> 3The couplings _λ_ 1 _, λ_ 2 _, λ_ 3 are sometimes denoted _λ_ 1 = 1 _/λ_ , _λ_ 2 = _θ/λ_ , and _λ_ 3 = _−ω/_ 3 _λ_ in the literature [25, 26]. 

approximated by an FRW line element _ds_[2] = _a_[2] ( _τ_ )( _−dτ_[2] + _d_ Ω[2] _K_[)][where][only][the] _[spatial]_[line][el-] ement _d_ Ω[2] _K_[is][maximally][symmetric.][As][shown][in] [27, 28], the correct continuation depends on the values of the conserved cosmological parameters. For _realistic_ values, the universe expands from a radiation-dominated Big Bang in the past to an asymptotically de-Sitter boundary in the future. The appropriate Wick rotation is then _conformal_ : rotating the conformal time to imaginary values _τ →−iτE_ also rotates the conformal scale factor _a →−iaE_ [27]. (This is most easily seen near the bang, where the universe is radiation-dominated and _a_ ( _τ_ ) _∝ τ_ .) The difference between an ordinary Wick rotation in flat spacetime and a conformal one in cosmology is dramatic: the former yields a coefficient _−_ 1 _/_ 16 _πG_ in the Euclidean EinsteinHilbert action whereas the latter yields +1 _/_ 16 _πG_ . This is why, for positive _G_ , the Einstein-Hilbert term in Eq. (2) has a positive coefficient.[4] 

## **IV. GRAVITATIONAL BETA FUNCTIONS** 

The exact renormalization group equation (ERGE [23]) provides an elegant framework for calculating gravitational beta functions [12, 30]. Instead of the usual effective action Γ, obtained by integrating over all field modes, one considers Γ _k_ , obtained by only integrating over the high momentum modes _q_ ≳ _k_ . It obeys [23] 

**==> picture [192 x 31] intentionally omitted <==**

where Φ stands for all fields over which we are path integrating, _t_ = ln _k_ and the trace is the formal sum over modes. Each inverse propagator _z_ is replaced by a modified propagator _Pk_ ( _z_ ) = _z_ + _Rk_ that suppresses the propagation of modes with _q_ ≲ _k_ . The advantage of dealing with the flow of the action with _k_ rather than the action itself, is that the flow is finite. Furthermore, should the flow reveal a UV fixed point, it follows that the high frequency modes cancel out so that the full effective action Γ is actually UV finite. 

To evaluate the rhs of (3) for the theory defined by _Smat_ + _Sgrav_ , the KG scalar’s inverse propagator _z_ 0 = _−_ □+ _[R]_ 6[is replaced by] _[ P] k_[ (0)][(] _[z]_[0][) =] _[ z]_[0][+] _[R][k]_[(] _[z]_[0][),] with _Rk_ ( _z_ ) = ( _k_[2] _−z_ )Θ( _k_[2] _−z_ ) the “optimized cutoff” [31]. Similarly, for Dirac spinors, _z_ 1 _/_ 2 = _−_ □ + _R_[square][of][the][Dirac][operator),][for][gauge] 4[(the] fields _z_ 1 = _−_ □ _δν[µ]_[+] _[ R] ν[µ]_[,][and][for][ghosts] _[z][gh]_[=] _[−]_[□] (see _e.g._ , [12]). Adding the optimized cutoff, we 

> 4Note that either Wick rotation (regular or conformal) yields an Euclidean Einstein-Hilbert action that is unbounded below [29]. This poses a well-known difficulty if one wants to path integrate over _gµν_ ; but in this paper we treat gravity as a classical background and only path integrate over the matter fields. 

3 

obtain _Pk_[(1] _[/]_[2)] , _Pk_[(1)] and _Pk_[(] _[gh]_[)] , respectively. For FT scalars, _z_ 0 _′_ = ∆4, for which (by dimensions) the optimized cutoff is _Rk_ ( _z_ ) = ( _k_[4] _− z_ )Θ( _k_[4] _− z_ ) and, as before, _Pk_[(0] _[′]_[)] is their sum. In this notation, the ERGE (3) becomes 

**==> picture [218 x 49] intentionally omitted <==**

for _n_ 0 KG scalars, _n[D]_ 1 _/_ 2[=] 2[1] _[n]_[1] _[/]_[2][ Dirac spinors (half] the number _n_ 1 _/_ 2 of Weyl or Majorana spinors), _n_ 1 gauge bosons, and _n[′]_ 0[FT][scalars.][The][spinor] and ghost terms have minus signs due to fermionic statistics and there are two ghosts per gauge boson to cancel the two unphysical polarizations. 

To evaluate the traces in Eq. (4), we use heat kernel methods. If _A_ is a positive elliptic differential operator on a _d_ -dimensional Riemannian manifold, the trace of a function _f_ ( _A_ ) is given by 

**==> picture [206 x 27] intentionally omitted <==**

where _λi_ are _A_ ’s eigenvalues, _K_ ( _A, t_ ) _≡_[�] _i_[e] _[−][tλ][i]_ is the trace of the heat kernel of _A_ , and _f_ ( _λ_ ) = �0 _∞ dt_ e _[−][λt]_[ ˜] _f_ ( _t_ ), with _f_[˜] its Laplace transform. The heat kernel expansion for a _p_ th-order operator _A_ is [32, 33] 

**==> picture [212 x 29] intentionally omitted <==**

with _B_ 2 _m_ ( _A_ )= � _d[d] x[√] g b_ 2 _m_ ( _A_ ) the Seeley-DeWitt coefficients [32, 33]. So the trace (5) becomes 

**==> picture [173 x 24] intentionally omitted <==**

_∞_ where _Qn_ ( _f_ ) _≡_ �0 _dt t[−][n]_[ ˜] _f_ ( _t_ ). One can check that 

**==> picture [207 x 26] intentionally omitted <==**

where _f_[(] _[|][n][|]_[)] ( _z_ ) is the _|n|_ th derivative of _f_ ( _z_ ). For _f_ = _∂PtPkk_ ( _z_ ( _z_ ))[,][with] _[P][k]_[(] _[z]_[)][=] _[z]_[+] _[ R][k]_[(] _[z]_[)][and] _Rk_ ( _z_ ) = ( _k[p] − z_ )Θ( _k[p] − z_ ) (recall, _p_ = 2 for all fields except FT scalars, for which _p_ = 4), we have _∂tPk_ ( _z_ ) = _pk[p]_ Θ( _k[p] − z_ ). It follows that 

**==> picture [208 x 25] intentionally omitted <==**

from [32, 34][5] and the _Bi_ ( _z_ ) for the 4th-order operator _z_ 0 _[′]_[from][Eqs.][(28,29)][in][[33].] 

Contributions to the lhs of (4) arise from the running of the gravitational effective action: 

**==> picture [211 x 53] intentionally omitted <==**

with each beta function the _t_ -derivative of the corresponding coupling in (2). Thus, Eq. (4) yields 

**==> picture [197 x 153] intentionally omitted <==**

whose solutions are straightforwardly obtained: 

**==> picture [215 x 67] intentionally omitted <==**

with _k_ 0 an arbitrary scale. 

## **V. STANDARD MODEL IMPLICATIONS** 

We have found the running of all terms in the gravitational action by integrating out conformally coupled free fields: _n_ 0 KG and _n_ 0 _′_ FT scalars, _n_ 1 _/_ 2 Weyl or Majorana fermions and _n_ 1 gauge bosons. 

What does this imply for the SM? The SM is, of course, an interacting QFT. However, when extrapolated to ultra-high energies (up to the Planck scale and well beyond) SM matter-matter couplings are small and perturbative [35], so a free field approximation is not entirely unreasonable. 

The SM contains _n_ 1 = 8 + 3 + 1 = 12 gauge bosons, _n_ 0 = 4 real KG scalars, _n_ 0 _′_ = 0 FT scalars, and either _n_ 1 _/_ 2 = 3 _×_ 15 = 45 or _n_ 1 _/_ 2 = 3 _×_ 16 = 48 Weyl fermions (depending on whether or not we include right-handed neutrinos[6] ). The first impli- 

so that (with _d_ = 4), Eq. (7) becomes 

**==> picture [214 x 33] intentionally omitted <==**

This result gives all terms on the rhs of (4). The Seeley-Dewitt coefficients _Bi_ ( _z_ ) for the 2nd-order operators _z_ 0, _z_ 1 _/_ 2, _z_ 1 and _zgh_ may be obtained 

> 5In particular, see Eqs. (4.26-4.28) in [32], which are useful for checking the results in Table 3 of [34] and Table 1 of [32], particularly in the spin 1/2 and spin 1 cases. 

> 6RH neutrinos provide the simplest renormalizable explanation for the observed neutrino masses and oscillations [36]; and they explain the dark matter [37–40] and cosmological matter-antimatter asymmetry [41, 42], which are both unexplained in the RH-neutrinoless SM. 

4 

cation of (13) is that the vacuum energy (or cosmological constant) term diverges to minus infinity in the UV. Heuristically, this would give spacetime a huge negative “tension” (energy per 3-volume), causing it to be highly negatively curved on short distances. However, the Lorentzian continuation of a “cosmological constant” term _∝ k_[4] , with _k_ the _Euclidean_ cutoff, is far from clear. The resulting divergences violate Lorentz invariance [43] and the scale dependence suggests the effective cosmological constant varies strongly with cosmological epoch, in conflict with observation. (For an attempt to understand these issues in de Sitter spacetime, see Ref. [44].) The most straightforward interpretation, which we explore here, is that such QFT divergences simply must cancel in order that the matter couples consistently to gravity. 

Second, since (if we include right-handed neutrinos) _n_ 1 _/_ 2 = 4 _n_ 1 and _n_ 0 _′_ = 0 in the SM, Newton’s constant _G_ does _not_ run in the UV. This is bad news because the effective dimensionless coupling in graviton exchange _G_[˜] ( _k_ ) = _k_[2] _G_ ( _k_ ) diverges so that perturbative unitarity is violated [14, 45].[7] Finally, since _λ_ 1 and _λ_ 2 are not fixed (and moreover diverge), the matter stress-tensor correlators _⟨T . . . T ⟩_ as inferred from the effective gravitational action, have UV divergences, as we detail below. For all these reasons, the minimal SM does not seem to couple consistently to gravity in the UV. 

## **VI. THE FIXED POINT THEORIES** 

In the literature on asymptotic safety, _e.g._ [30, 46], it is conventional to convert any dimensionful couplings (in our case Λ and _G_ ) to dimensionless parameters (Λ[˜] = _k[−]_[2] Λ and _G_[˜] = _k_[2] _G_ ), and to study their running and fixed points. From (12), we see that Λ[˜] and _G_[˜] _do_ possess UV fixed points, 

**==> picture [184 x 54] intentionally omitted <==**

Next we can define the rescaled RG parameter: 

**==> picture [149 x 25] intentionally omitted <==**

which should be interpreted as the cut-off measured in units of running Planck mass [47, 48]. The gravitational action (2) then reads: 

**==> picture [200 x 54] intentionally omitted <==**

> 7If we don’t include RH neutrinos, things are even worse: in addition to the issue in footnote 6, _G_ develops a pole at the Planck scale, and becomes negative beyond it, again indicating the theory is sick at high energies. 

where we have defined the dimensionless coupling _λ_ = Λ[˜] _G_[˜] = Λ _G_ . Written in this way, the action only depends on the four dimensionless couplings _λ, λ_ 1 _, λ_ 2 _, λ_ 3 (we ignore _λ_ 4 since □ _R_ is an irrelevant total derivative term), and the explicit integer powers of _k_[˜] dictated by dimensional analysis (with no other dimensionful couplings). 

Now we observe that the four non-trivial couplings in this theory ( _λ_ , _λ_ 1, _λ_ 2, _λ_ 3) have a simultaneous fixed point, and the fixed value of _λ_ is set to zero, provided that the matter fields are conformally coupled and the field content satisfies 

**==> picture [179 x 13] intentionally omitted <==**

Note four key points about this condition: 1. Eq. (17) (needed to make the beta functions _β_ Λ _/G_ , _β_ 1, _β_ 2, and _β_ 3 all vanish) also precisely implies that all stress tensor correlators _⟨T . . . T ⟩_ are free of UV divergences. This follows from the fact that the stress tensor is given by the metric variation of the matter action, _i.e._ , the action _excluding_ the Einstein-Hilbert term; and, similarly, the stress tensor _correlators ⟨T . . . T ⟩_ are obtained by varying the effective action Γ (again excluding the Einstein-Hilbert term). In particular, requiring no UV divergence in: _⟨Tµν⟩_ requires _β_ Λ _/G_ = 0; _⟨Tα[α]_[(] _[x]_[)] _[T][µν]_[(] _[y]_[)] _[⟩]_[requires] _[β]_[3][=][0][(Eq.][8.4][in][[13]),] _⟨Tµν_ ( _x_ ) _Tρσ_ ( _y_ ) also requires _β_ 1 = 0 (Eqs. 8.8, 8.12 in [13]); and _⟨Tµν_ ( _x_ ) _Tρσ_ ( _y_ ) _Tκλ_ ( _z_ ) _⟩_ also requires _β_ 2 = 0 (8.26, 8.34 in [13]). As these restrictions remove all divergences in the matter effective action, _all_ correlators _⟨T . . . T ⟩_ are free of UV divergences. (Note that the divergences are _universal_ - if they cancel in the vacuum, they cancel in any state.) 

2. This set of free fields leaves us with a) a finite cosmological constant and Newton’s constant of arbitrary magnitude (set by observations) in the IR, and b) a scale-invariant theory (16) at the UV fixed point with effective gravitational coupling (Newton’s constant _G_ ) “softening” as _k[−]_[2] with a break at _k ∼ mP l_ (shown in Fig. 1). 3. The coefficient of _R_ , _i.e._ , the inverse of Newton’s constant, diverges in the UV. However, in situations where the matter is dominated by a conformal radiation (with a traceless stress tensor) – _e.g._ at the Big Bang – _R_ vanishes by the equations of motion, hence the action remains finite. 

4. Finally, Eq. (17) is striking since, in the standard model ( _n_ 1 = 12), it requires _n_ 1 _/_ 2 = 48, which is automatically satisfied by three generations of standard model fermions (including right-handed neutrinos)! The price of all these cancellations is twofold: we _must_ include 3 _n_ 1 = 36 FT scalars, and we _must not_ include _any_ fundamental KG scalars. We discuss these two points in the next section. 

## **VII. DISCUSSION** 

In this paper, we have studied free, conformallycoupled quantum matter fields. We have identified a special class of such theories (17) exhibiting gravitational UV fixed points with intriguing 

5 

**==> picture [219 x 137] intentionally omitted <==**

FIG. 1. Running of Newton’s gravitational constant _G_ with cut-off scale _k_ , for free fields satisfying (17). 

and encouraging properties. These fixed points are certainly interesting from a theoretical standpoint, but fundamental questions remain about whether/how they might relate to the real world. Here we point out two key questions, and mention some related speculations. 

Eq. (17) requires _n_ 0 = 0 KG scalars, and so appears to suggest that the SM Higgs (a KG scalar) is not a fundamental field. One possibility is that it is instead a composite field formed from FT scalars and other SM fields. Since interacting FT scalars are asymptotically free [49, 50], one appealing possibility is that the weak scale emerges quantum mechanically in the same way that the QCD scale does, as the scale where an asymptotically free coupling becomes strong. If this picture can be realized, it offers an appealing solution to the gauge hierarchy problem [51] (for related ideas, see [52]). 

- [1] B. S. DeWitt, Quantum Field Theory in Curved Space-Time, Phys. Rept. **19** , 295 (1975). 

- [2] N. D. Birrell and P. C. W. Davies, _Quantum Fields in Curved Space_ , Cambridge Monographs on Mathematical Physics (Cambridge University Press, Cambridge, UK, 1982). 

- [3] V. Mukhanov and S. Winitzki, _Introduction to quantum effects in gravity_ (Cambridge University Press, 2007). 

- [4] E. C. G. Stueckelberg and A. Petermann, Normalization of constants in the quanta theory, Helv. Phys. Acta **26** , 499 (1953). 

- [5] M. Gell-Mann and F. E. Low, Quantum electrodynamics at small distances, Phys. Rev. **95** , 1300 (1954). 

- [6] L. P. Kadanoff, Scaling laws for Ising models near T(c), Physics Physique Fizika **2** , 263 (1966). 

- [7] C. G. Callan, Jr., Broken scale invariance in scalar field theory, Phys. Rev. D **2** , 1541 (1970). 

- [8] K. Symanzik, Small distance behavior in field theory and power counting, Commun. Math. Phys. **18** , 227 (1970). 

- [9] K. G. Wilson and J. B. Kogut, The Renormalization group and the epsilon expansion, Phys. Rept. **12** , 75 (1974). 

- [10] R. M. Wald, _Quantum field theory in curved spacetime and black hole thermodynamics_ (University 

For the standard model (with its _n_ 1 = 12 gauge bosons), the fixed point (17) also requires _n[′]_ 0[= 36] FT scalars. The Euclidean action for FT scalars, even interacting, asymptotically free FT scalars of the kind mentioned above, is positive definite. So there is no problem with including FT scalars in the Euclidean path integral as we have done here. In fact, Costello [53] and Bittleston et al [54] have argued that such FT scalars _must_ be included, for anomaly-cancellation reasons, to make sense of certain interesting theories in 4D spacetime that are dual to local holomorphic field theories on twistor space [53, 54]. The question of how to analytically continue such FT scalar theories to _Lorentzian_ signature is a topic of lively debate (see _e.g._ [21, 22, 49, 50, 55–68]). These arguments will be reviewed and addressed in a forthcoming publication [51]. 

## **VIII. ACKNOWLEDGEMENTS** 

We thank Sam Bateman, Roland Bittleston, John Donoghue, Astrid Eichorn, Roberto Percacci, Alessia Platania and Roman Zwicky for helpful discussion. VV is supported by the School of Physics and Astronomy Studentship at the University of Edinburgh. LB and NT are supported by STFC Consolidated Grant ‘Particle Physics at the Higgs Centre,’ and NT is supported by the Higgs Chair at the University of Edinburgh. Perimeter Institute is supported by the Government of Canada, via Innovation, Science and Economic Development, Canada and by the Province of Ontario via the Ministry of Research, Innovation and Science. 

of Chicago press, 1994). 

- [11] S. Hollands and R. M. Wald, On the renormalization group in curved space-time, Commun. Math. Phys. **237** , 123 (2003), arXiv:gr-qc/0209029. 

- [12] R. Percacci, Further evidence for a gravitational fixed point, Phys. Rev. D **73** , 041501 (2006), arXiv:hep-th/0511177. 

- [13] H. Osborn and A. C. Petkou, Implications of conformal invariance in field theories for general dimensions, Annals Phys. **231** , 311 (1994), arXiv:hep-th/9307010. 

- [14] S. Caron-Huot and Y.-Z. Li, Gravity and a universal cutoff for field theory, JHEP **02** , 115, arXiv:2408.06440 [hep-th]. 

- [15] E. S. Fradkin and A. A. Tseytlin, Asymptotic Freedom in Extended Conformal Supergravities, Phys. Lett. B **110** , 117 (1982), [Erratum: Phys.Lett.B 126, (1983)]. 

- [16] E. S. Fradkin and A. A. Tseytlin, One Loop Beta Function in Conformal Supergravities, Nucl. Phys. B **203** , 157 (1982). 

- [17] S. M. Paneitz _et al._ , A quartic conformally covariant differential operator for arbitrary pseudoriemannian manifolds (summary), SIGMA. Symmetry, Integrability and Geometry: Methods and Applications **4** , 036 (2008 (preprint from 1983)). 

6 

- [18] R. Penrose, Conformal treatment of infinity, in _Relativity, Groups and Topology_ , edited by C. DeWitt and B. DeWitt (1964) pp. 565–586. 

- [19] C. G. Callan, Jr., S. R. Coleman, and R. Jackiw, A New improved energy - momentum tensor, Annals Phys. **59** , 42 (1970). 

- [20] E. S. Fradkin and A. A. Tseytlin, Renormalizable asymptotically free quantum theory of gravity, Nucl. Phys. B **201** , 469 (1982). 

- [21] L. Boyle and N. Turok, Cancelling the vacuum energy and Weyl anomaly in the standard model with dimension-zero scalar fields (2021), arXiv:2110.06258 [hep-th]. 

- [22] N. Turok and L. Boyle, A Minimal Explanation of the Primordial Cosmological Perturbations (2023), arXiv:2302.00344 [hep-ph]. 

- [23] C. Wetterich, Exact evolution equation for the effective potential, Physics Letters B **301** , 90 (1993). 

- [24] J. F. Donoghue, Do Λ _CC_ and _G_ run?, in _64th Cracow School of Theoretical Physics From the UltraViolet to the InfraRed: A panorama of modern gravitational physics_ (2024) arXiv:2412.08773 [hep-th]. 

- [25] A. Codello and R. Percacci, Fixed points of higher derivative gravity, Phys. Rev. Lett. **97** , 221301 (2006), arXiv:hep-th/0607128. 

- [26] G. de Berredo-Peixoto and I. L. Shapiro, Higher derivative quantum gravity with Gauss-Bonnet term, Phys. Rev. D **71** , 064005 (2005), arXiv:hepth/0412249. 

- [27] N. Turok and L. Boyle, Gravitational entropy and the flatness, homogeneity and isotropy puzzles, Phys. Lett. B **849** , 138443 (2024), arXiv:2201.07279 [hep-th]. 

- [28] L. Boyle and N. Turok, Thermodynamic solution of the homogeneity, isotropy and flatness puzzles (and a clue to the cosmological constant), Phys. Lett. B **849** , 138442 (2024), arXiv:2210.01142 [grqc]. 

- [29] G. W. Gibbons, S. W. Hawking, and M. J. Perry, Path Integrals and the Indefiniteness of the Gravitational Action, Nucl. Phys. B **138** , 141 (1978). 

- [30] R. Percacci, _An Introduction to Covariant Quantum Gravity and Asymptotic Safety_ , 100 Years of General Relativity, Vol. 3 (World Scientific, 2017). 

- [31] D. F. Litim, Optimized renormalization group flows, Phys. Rev. D **64** , 105007 (2001), arXiv:hepth/0103195. 

- [32] D. V. Vassilevich, Heat kernel expansion: User’s manual, Phys. Rept. **388** , 279 (2003), arXiv:hepth/0306138. 

- [33] V. P. Gusynin, New Algorithm for Computing the Coefficients in the Heat Kernel Expansion, Phys. Lett. B **225** , 233 (1989). 

- [34] S. M. Christensen and M. J. Duff, New Gravitational Index Theorems and Supertheorems, Nucl. Phys. B **154** , 301 (1979). 

- [35] D. Buttazzo, G. Degrassi, P. P. Giardino, G. F. Giudice, F. Sala, A. Salvio, and A. Strumia, Investigating the near-criticality of the Higgs boson, JHEP **12** , 089, arXiv:1307.3536 [hep-ph]. 

- [36] S. Navas _et al._ (Particle Data Group), Review of particle physics, Phys. Rev. D **110** , 030001 (2024). 

- [37] L. Canetti, M. Drewes, T. Frossard, and M. Shaposhnikov, Dark Matter, Baryogenesis and Neutrino Oscillations from Right Handed Neutrinos, Phys. Rev. D **87** , 093006 (2013), arXiv:1208.4607 [hep-ph]. 

- [38] L. Boyle, K. Finn, and N. Turok, CPT-Symmetric Universe, Phys. Rev. Lett. **121** , 251301 (2018), arXiv:1803.08928 [hep-ph]. 

- [39] L. Boyle, K. Finn, and N. Turok, The Big Bang, CPT, and neutrino dark matter, Annals Phys. **438** , 168767 (2022), arXiv:1803.08930 [hep-ph]. 

- [40] M. Shaposhnikov, Sterile neutrinos as dark matter, Nucl. Phys. B **1003** , 116496 (2024). 

- [41] W. Buchmuller, P. Di Bari, and M. Plumacher, Leptogenesis for pedestrians, Annals Phys. **315** , 305 (2005), arXiv:hep-ph/0401240. 

- [42] S. Davidson, E. Nardi, and Y. Nir, Leptogenesis, Phys. Rept. **466** , 105 (2008), arXiv:0802.2962 [hep-ph]. 

- [43] J. F. Koksma and T. Prokopec, The Cosmological Constant and Lorentz Invariance of the Vacuum State, (2011), arXiv:1105.6296 [gr-qc]. 

- [44] R. Ferrero, V. Naso, and R. Percacci, Quantum Fields and the Cosmological Constant, Universe **11** , 173 (2025), arXiv:2503.17203 [hep-th]. 

- [45] T. Han and S. Willenbrock, Scale of quantum gravity, Phys. Lett. B **616** , 215 (2005), arXiv:hepph/0404182. 

- [46] S. Weinberg, Ultraviolet divergences in quantum theories of gravitation, in _General Relativity: An Einstein Centenary Survey, ed. S. W. Hawking and W. Israel, isbn = ”978-0-521-29928-2”, publisher = ”Cambridge University Press”, address = ”Cambridge, UK”, pages=790–831, year=1979_ . 

- [47] S. Coleman, _Aspects of Symmetry: Selected Erice Lectures_ (Cambridge University Press, Cambridge, U.K., 1985). 

- [48] A. Codello, G. D’Odorico, C. Pagani, and R. Percacci, The Renormalization Group and Weylinvariance, Class. Quant. Grav. **30** , 115015 (2013), arXiv:1210.3284 [hep-th]. 

- [49] B. Holdom, Running couplings and unitarity in a 4-derivative scalar field theory, Phys. Lett. B **843** , 138023 (2023), arXiv:2303.06723 [hep-th]. 

- [50] B. Holdom, UV-complete 4-derivative scalar field theory, Nucl. Phys. B **1000** , 116472 (2024), arXiv:2402.09223 [hep-th]. 

- [51] S. Bateman and N. Turok, Asymptotically free Abelian Higgs model, in preparation (2025). 

- [52] P. Romatschke, C.-W. Su, and R. Weller, Mass from Nothing (2024), arXiv:2405.00088 [hep-ph]. 

- [53] K. J. Costello, Quantizing local holomorphic field theories on twistor space (2021), arXiv:2111.08879 [hep-th]. 

- [54] R. Bittleston, D. Skinner, and A. Sharma, Quantizing the Non-linear Graviton, Commun. Math. Phys. **403** , 1543 (2023), arXiv:2208.12701 [hepth]. 

- [55] T. D. Lee and G. C. Wick, Negative Metric and the Unitarity of the S Matrix, Nucl. Phys. B **9** , 209 (1969). 

- [56] T. D. Lee and G. C. Wick, Finite Theory of Quantum Electrodynamics, Phys. Rev. D **2** , 1033 (1970). 

- [57] N. N. Bogolubov, A. A. Logunov, A. I. Oksak, and I. T. Todorov, eds., _General Principles of Quantum Field Theory_ , Mathematical Physics and Applied Mathematics, Vol. 10 (Springer, 1990). 

- [58] S. W. Hawking and T. Hertog, Living with ghosts, Phys. Rev. D **65** , 103515 (2002), arXiv:hepth/0107088. 

- [59] V. O. Rivelles, Triviality of higher derivative theories, Phys. Lett. B **577** , 137 (2003), arXiv:hepth/0304073. 

7 

- [60] C. M. Bender and P. D. Mannheim, No-ghost theorem for the fourth-order derivative PaisUhlenbeck oscillator model, Phys. Rev. Lett. **100** , 110402 (2008), arXiv:0706.0207 [hep-th]. 

- [61] A. Salvio and A. Strumia, Quantum mechanics of 4-derivative theories, Eur. Phys. J. C **76** , 227 (2016), arXiv:1512.01237 [hep-th]. 

- [62] J. F. Donoghue, Quartic propagators, negative norms and the physical spectrum, Phys. Rev. D **96** , 044007 (2017), arXiv:1704.01533 [hep-th]. 

- [63] J. F. Donoghue and G. Menezes, Unitarity, stability and loops of unstable ghosts, Phys. Rev. D **100** , 105006 (2019), arXiv:1908.02416 [hep-th]. 

- [64] J. F. Donoghue and G. Menezes, Arrow of Causality and Quantum Gravity, Phys. Rev. Lett. **123** , 

171601 (2019), arXiv:1908.04170 [hep-th]. 

- [65] J. F. Donoghue and G. Menezes, Ostrogradsky instability can be overcome by quantum physics, Phys. Rev. D **104** , 045010 (2021), arXiv:2105.00898 [hep-th]. 

- [66] J. F. Donoghue and G. Menezes, Causality and gravity, JHEP **11** , 010, arXiv:2106.05912 [hep-th]. 

- [67] A. A. Tseytlin, Comments on a 4-derivative scalar theory in 4 dimensions, Theor. Math. Phys. **217** , 1969 (2023), arXiv:2212.10599 [hep-th]. 

- [68] J.-L. Lehners and K. S. Stelle, Higher-order gravity, finite action, and a safe beginning for the universe, Eur. Phys. J. Plus **139** , 380 (2024), arXiv:2312.14048 [hep-th]. 

