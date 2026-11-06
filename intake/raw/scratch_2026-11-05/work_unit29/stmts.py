S={}; K={}
def add(name,stmt,sketch): S[name]=stmt; K[name]=sketch
W='RH.WeilCS.'; E='RH.E8Hodge.'; HR='RH.HodgeRealisation.'; NH='RH.NaturalHodge.'; EA='RH.E8Absorption.'; DL='RH.DLadder.'; LO='RH.DLadder.Low.'; F4='RH.DLadder.Four.'; CB='RH.CascadeBridge.'; HM='RH.Hum167.'
# ---- WeilCS
add(W+'castelnuovo_severi',r"Let $B$ be a symmetric bilinear form on a real vector space $V$, $f_1,f_2$ isotropic ($B(f_i,f_i)=0$) with $B(f_1,f_2)=1$, and suppose the Hodge hypothesis holds for $(B,f_1+f_2)$ (every $D$ with $B(D,f_1+f_2)=0$ has $B(D,D)\le0$). Then $B(D,D)\le 2\,B(D,f_1)\,B(D,f_2)$ for every $D$.",
 r"Apply the Hodge hypothesis to $D-B(D,f_2)f_1-B(D,f_1)f_2$, which is orthogonal to $f_1+f_2$; expand with the isotropy and symmetry relations and conclude by \texttt{nlinarith}.")
add(W+'weil_bound',r"For $B$ symmetric with the Hodge hypothesis for the ample class $f_1+f_2$ ($f_i$ isotropic, $B(f_1,f_2)=1$), a diagonal $\Delta$ and a Frobenius graph $\Gamma$ with $B(\Delta,f_i)=1$, $B(\Delta,\Delta)=2-2g$, $B(\Gamma,f_1)=1$, $B(\Gamma,f_2)=q$, $B(\Gamma,\Gamma)=q(2-2g)$, $B(\Gamma,\Delta)=N$ and $g>0$: $(N-q-1)^2\le4g^2q$. This is Weil's bound $|N-q-1|\le2g\sqrt q$, abstractly.",
 r"Apply \texttt{castelnuovo\_severi} to $D=2g\,\Gamma+(N-q-1)\Delta$ and simplify with the intersection numbers.")
# ---- E8Hodge
add(E+'e8_posDef',r"The real Cartan matrix $C_8$ of $E_8$ (the cast of Mathlib's \texttt{CartanMatrix.E\_8}) is positive definite.",
 r"$x^{\top}C_8x$ is an explicit sum of squares (rational $LDL^{\top}$ with pivots $2,2,\tfrac32,\tfrac56,\tfrac45,\tfrac34,\tfrac23,\tfrac12$), hence positive for $x\neq0$.")
add(E+'e8_unimodular',r"$\det E_8=1$, over $\mathbb Z$ and over $\mathbb R$ (for the real cast $C_8$).",
 r"Mathlib's \texttt{E8\_det} and a cast.")
add(E+'e8_even',r"The Cartan matrix $E_8$ has every diagonal entry $2$, and $v^{\top}E_8v$ is even for every integer vector $v\in\mathbb Z^8$.",
 r"$v^{\top}E_8v=2\bigl(\sum v_i^2-\sum_{\text{edges}}v_iv_j\bigr)$.")
add(E+'e8_roots_card',r"The set $\{v\in\mathbb Z^8: v^{\top}E_8v=2\}$ is finite with exactly $240$ elements (the minimal vectors of the $E_8$ lattice in Cartan coordinates).",
 r"A pruned $LDL^{\top}$ search produces an explicit list; its length and \texttt{Nodup} are checked by \texttt{decide +kernel}, the bounds $|v_i|\le12$ and the level guards follow from the square certificate.")
add(E+'e8_height_two_card',r"In the rank-10 model $U\oplus E_8(-1)$ the integer classes $v\in\mathbb Z^8$ of $T^{\perp}=E_8(-1)$ with Shioda height $-B(\iota v,\iota v)=2$ number exactly $240$.",
 r"The height is the integer $v^{\top}E_8v$ (\texttt{height\_int}); apply \texttt{e8\_roots\_card}.")
add(E+'hodge_index_abstract',r"For a finite-dimensional real space $V$, symmetric $B$ and $H$ with $B(H,H)>0$ and no $D$ with $B(D,H)=0$, $B(D,D)>0$: $B$ is negative semidefinite on $H^{\perp}$, the Hodge inequality $B(D,D)B(H,H)\le B(D,H)^2$ holds, every subspace on which $B$ is positive definite has dimension $\le1$, and one of dimension exactly $1$ exists.",
 r"Standard: decompose $D=\frac{B(D,H)}{B(H,H)}H+D^{\perp}$; a positive-definite subspace meets $H^{\perp}$ trivially after dimension one.")
add(E+'photonFree_iff_hodgeHyp',r"For a real matrix $A_0$, $c=A_0x_0$: photon-free positivity ($c\cdot w=0\Rightarrow w^{\top}A_0w\ge0$ for all $w$) holds if and only if the Hodge hypothesis holds for the form $-A_0$ and the class $x_0$. No symmetry of $A_0$ is needed.",
 r"Unfold \texttt{negForm}: $(-A_0)(D,x_0)=-c\cdot D$ and $(-A_0)(D,D)=-D^{\top}A_0D$.")
add(E+'hodge_perp_negSemidef',r"If the Hodge hypothesis holds for $(B,H)$ and $T$ is a subspace containing $H$, then $B(D,D)\le0$ for every $D$ in the $B$-orthogonal complement of $T$.",
 r"$D\in T^{\perp}$ is orthogonal to $H\in T$.")
add(E+'hodge_perp_negDef',r"Shioda's shape, abstractly: let $B$ be symmetric with the Hodge hypothesis for $H$, $T\ni H$ a subspace, and $B$ nondegenerate on $T^{\perp}$. Then $-B$ is positive definite on $T^{\perp}$: $0<-B(D,D)$ for every nonzero $D\in T^{\perp}$ (the positivity of the Mordell--Weil height).",
 r"Negative semidefiniteness (\texttt{hodge\_perp\_negSemidef}); a null vector of a negative semidefinite symmetric form is in the radical (\texttt{null\_orthogonal}), so nondegeneracy forces it to vanish.")
add(E+'lattice_hodgeHyp',r"The rank-10 lattice $U\oplus E_8(-1)$ on $\mathbb R^{\mathrm{Fin}\,2\oplus\mathrm{Fin}\,8}$ with $H=e+f$ ($B(H,H)=2$) satisfies the Hodge hypothesis: $B(D,H)=0\Rightarrow B(D,D)\le0$.",
 r"Photon-free positivity of $A_0=(-U)\oplus E_8$ (the explicit sum of squares for $E_8$) and \texttt{photonFree\_iff\_hodgeHyp}.")
add(E+'lattice_hodge_index',r"The Hodge index theorem for the rank-10 model: $B$ is negative semidefinite on $H^{\perp}$, satisfies $B(D,D)B(H,H)\le B(D,H)^2$, every subspace on which $B$ is positive definite has dimension $\le1$, and one of dimension $1$ exists.",
 r"\texttt{hodge\_index\_abstract} applied to $(B,H)$ with \texttt{lattice\_hodgeHyp}.")
add(E+'lattice_signature_1_9',r"The model has dimension $10$ and signature $(1,9)$: there is a $9$-dimensional subspace on which $B$ is negative definite, no subspace of dimension $>1$ is positive definite, and one of dimension $1$ is.",
 r"$H^{\perp}$ is negative definite of dimension $10-1$ (\texttt{lattice\_negDef\_on\_H\_perp}); combine with the Hodge index.")
add(E+'lattice_photonFree',r"The Weil-side matrix $A_0=(-U)\oplus E_8$ has $\langle A_0H,H\rangle=-2<0$ (one negative direction, the photon) and photon-free positivity: $\langle A_0H,w\rangle=0\Rightarrow w^{\top}A_0w\ge0$. This is the exact shape of the Weil-form hypothesis.",
 r"The first clause is a computation; the second is $E_8$ positive definite on the $E_8$ summand and the hyperbolic plane computation on $U$.")
add(E+'shioda_e8',r"With the trivial lattice $T=U$: every class of $T^{\perp}$ is $\iota(w)$ for a unique $w\in\mathbb R^8$; the height is the Cartan form, $-B(\iota w,\iota w)=w^{\top}C_8w$; and it is positive definite ($0<-B(\iota w,\iota w)$ for $w\ne0$).",
 r"The abstract \texttt{hodge\_perp\_negDef} with nondegeneracy on $T^{\perp}$ from $\det C_8=1$. The positivity clause is a consistency check on the model, not an independent proof of the definiteness of $E_8$.")
add(E+'height_int',r"On integer points the height is the integer $v^{\top}E_8v$: $-B(\iota v,\iota v)=\bigl((v^{\top}E_8v:\mathbb Z):\mathbb R\bigr)$ for $v\in\mathbb Z^8$.",
 r"Cast of the identity $-B(\iota w,\iota w)=w^{\top}C_8w$.")
# ---- HodgeRealisation
add(HR+'rh_of_hodgeRealisation',r"A Hodge realisation (for each $x>1$: a real space $N_x$ with symmetric form $B_x$, a class $H_x$ with $B_x(H_x,H_x)>0$ and the Hodge hypothesis, and a linear map $U_x$ from test functions with $B_x(U_xg,H_x)=0$ and $\mathrm{weilForm}_x(g)=-B_x(U_xg,U_xg)$ on every photon-orthogonal window $g$ of level $x$) gives Mathlib's \texttt{RiemannHypothesis}.",
 r"$U_xg\perp H_x$, so the Hodge hypothesis gives $B_x(U_xg,U_xg)\le0$, i.e. $\mathrm{weilForm}_x(g)\ge0$ on photon-orthogonal windows: the sealed photon-free positivity, equivalent to RH through the hub (\texttt{leaf\_iff\_photonFree}, \texttt{leaf\_iff\_mathlibRH}).")
add(HR+'rh_iff_nonempty_hodgeRealisation',r"Mathlib's Riemann hypothesis holds if and only if a Hodge realisation exists. The converse is RH restated: under RH a realisation is built from the polarised Weil form on the photon-free windows.",
 r"($\Leftarrow$) \texttt{rh\_of\_hodgeRealisation}. ($\Rightarrow$) $N_x=\mathrm{PF}_x\oplus\mathbb R$ with $B=-(\text{polarised weilForm})\oplus(\text{square})$, $H=(0,1)$ and $U_x$ a linear projection onto $\mathrm{PF}_x$; bilinearity of the polarisation comes from the sealed \texttt{weilForm\_combo\_all}.")
add(HR+'rank_obstruction',r"Let $R$ be a Hodge realisation, $x>1$ with $N_x$ finite-dimensional, and $g_1,\dots,g_m$ photon-orthogonal windows of level $x$ with $\mathrm{weilForm}_x(\sum v_ig_i)>0$ for every nonzero $v\in\mathbb R^m$. Then $m+1\le\dim N_x$.",
 r"$v\mapsto U(\sum v_ig_i)$ is injective with $B$-negative-definite range orthogonal to $H$, and $B(H,H)>0$ puts $H$ outside the range.")
add(HR+'rank_obstruction_gram',r"The matrix form: if the polarised Weil Gram matrix \texttt{weilGram}$_x(g)$ of $m$ photon-orthogonal windows of level $x$ is positive definite and $N_x$ is finite-dimensional, then $m+1\le\dim N_x$.",
 r"\texttt{weilForm\_combo\_eq\_weilGram} turns positive definiteness of the Gram matrix into the hypothesis of \texttt{rank\_obstruction}.")
add(HR+'rank_obstruction_lattice',r"If $N_x\simeq(\mathrm{Fin}\,2\oplus\mathrm{Fin}\,8)\to\mathbb R$ (the underlying space of the rank-10 lattice) then no more than $9$ photon-orthogonal windows of one level have a positive-definite polarised Weil Gram matrix: $m\le9$. Only the dimension $10$ is used, not the $E_8$ Gram form.",
 r"\texttt{rank\_obstruction\_gram} with $\dim N_x=10$ through the linear isomorphism.")
add(HR+'weilForm_combo_eq_weilGram',r"On photon-orthogonal windows $g_1,\dots,g_m$ of level $x$: $\mathrm{weilForm}_x(\sum v_ig_i)=v^{\top}Gv$ for the polarised Weil Gram matrix $G_{ij}=\tfrac12\bigl(W(g_i+g_j)-W(g_i)-W(g_j)\bigr)$.",
 r"The sealed quadratic expansion \texttt{weilForm\_combo\_all} of the Weil form along a finite family of windows.")
# ---- NaturalHodge
add(NH+'frickeW_eq_of_isWindow',r"A window is an even function, so the Fricke map $g\mapsto g(-\cdot)$ fixes it: every window lies in the $+1$ (Neumann) sector.",
 r"Evenness of windows.")
add(NH+'isWindow_heckeW',r"The Hecke map $\mathrm{heckeW}_p\,g=\sqrt p\,(g(w+\log p)+g(w-\log p))$ takes windows of level $x$ to windows of every level $y$ with $\tfrac12\log x+\log p\le\tfrac12\log y$ (the support grows by $\log p$).",
 r"Support, evenness and regularity of the two translates.")
add(NH+'poleMoment_heckeW',r"For a window $g$ of level $x$ and $p>0$, the pole moment is multiplied by $p+1$: $M_0(\mathrm{heckeW}_p\,g)=(p+1)M_0(g)$ (the photon eigenvalue $p+1=\sigma_1(p)$). In particular \texttt{heckeW} preserves photon-free windows.",
 r"$\int\sqrt p\,(g(w+\log p)+g(w-\log p))\cosh\frac w2\,dw$ by the substitution $w\mapsto w\mp\log p$ gives $\sqrt p\,(p^{1/2}+p^{-1/2})M_0(g)=(p+1)M_0(g)$.")
add(NH+'rh_of_natural',r"A natural Hodge realisation (a Hodge realisation with Fricke involution, Hecke operators and scaling maps compatible with $B$, $H$ and $U$) gives Mathlib's \texttt{RiemannHypothesis}.",
 r"Forget the naturality data and apply the abstract realisation theorem.")
add(NH+'rh_of_natural_even',r"An even natural Hodge realisation (the same data with the Hodge hypothesis only on the $F$-fixed sector) gives Mathlib's \texttt{RiemannHypothesis}: the odd (Dirichlet) half is not used.",
 r"For a photon-free window $g$, $U_xg$ is $F$-fixed (\texttt{F\_U\_fix}) and $B$-orthogonal to $H$, so the even-sector half gives $B(U_xg,U_xg)\le0$.")
add(NH+'natural_iff_even_odd',r"For a natural Hodge realisation $R$ and $x>1$: the Hodge hypothesis for $(B_x,H_x)$ holds iff it holds on the Fricke-even part ($F D=D$, $B(D,H)=0\Rightarrow B(D,D)\le0$) and $B(D,D)\le0$ whenever $F D=-D$.",
 r"\texttt{NatData.hodgeHyp\_iff\_split}.")
add(NH+'NatData.hodgeHyp_iff_split',r"For natural data $n$ on a Hodge core $C$ and $x>1$: $\mathrm{HodgeHyp}(B_x,H_x)$ iff it holds on the even eigenspace of the Fricke involution $F_x$ and $B$ is negative semidefinite on the odd eigenspace.",
 r"$B$-orthogonality of the eigenspaces of an involutive isometry fixing $H$ (\texttt{B\_split}): $B(v,v)=B(v_+,v_+)+B(v_-,v_-)$ and $B(v,H)=B(v_+,H)$.")
add(NH+'NatData.weilForm_level',r"The Weil form of a photon-free window is the same at every level: for $1<x\le y$ and a window $g$ of level $x$ with $M_0(g)=0$, $\mathrm{weilForm}_y(g)=\mathrm{weilForm}_x(g)$. This is forced by the scaling maps, which are $B$-isometries compatible with $U$.",
 r"$\mathrm{weilForm}_y(g)=-B_y(U_yg,U_yg)=-B_y(\iota U_xg,\iota U_xg)=-B_x(U_xg,U_xg)$.")
add(NH+'NatData.hodge_descends',r"The Hodge hypothesis passes down along the scaling maps: for $1<x\le y$, $\mathrm{HodgeHyp}(B_y,H_y)\Rightarrow\mathrm{HodgeHyp}(B_x,H_x)$.",
 r"A $B$-isometry fixing $H$ carries $H_x^{\perp}$ into $H_y^{\perp}$.")
add(NH+'NatData.B_U_heckeW',r"The Hecke operator is Weil-self-adjoint on windows: for photon-free windows $g,h$ of level $x$ whose Hecke images are again windows of level $x$ and a prime $p$, $B(U(\mathrm{heckeW}_p\,g),U\,h)=B(U\,g,U(\mathrm{heckeW}_p\,h))$.",
 r"$U$ intertwines \texttt{heckeW} with the $B$-self-adjoint operator $T_p$.")
add(NH+'oddLinear_iff',r"A linear odd realisation exists if and only if the odd sector is Weil-positive (\texttt{OddSectorPositive}, which is RH-strength) and the odd Weil form is polarisable (\texttt{OddPolarisation}).",
 r"Build $B$ from the polarised odd Weil form on the submodule of odd test functions; the converse reads positivity off $B(Ug,Ug)\le0$.")
add(NH+'oddDiag_iff',r"The diagonal (non-linear) odd realisation is vacuous: \texttt{OddSectorPositive} holds iff there are a form $B$ on $\mathbb R$ and a map $U$ with $B(v,v)\le0$ and $W(g*g)=-B(Ug,Ug)$ on odd tests. It carries no content beyond the positivity itself.",
 r"Take $Ug=\sqrt{W(g*g)}$ for the forward direction.")
add(NH+'finite167_photon_eigenvalue',r"In the level-167 finite natural model ($V=\mathbb R^{15}$, photon the Eichler mass vector, Hecke operator $T=B_2^{\top}$) the photon eigenvalue is $p+1=3$ for $p=2$: $T\,H=(2+1)\,H$.",
 r"The certified integer identity $K\cdot\mathrm{mass}=83$-type computations on the explicit $15\times15$ matrices (\texttt{decide +kernel}), transported by \texttt{RingHom.mapMatrix}.")
add(NH+'finite167_even_hodge',r"Level 167, even sector: the photon is $F$-fixed with $B(H,H)>0$, and every $F$-fixed class orthogonal to it has $B(D,D)\le0$.",
 r"Fricke-fixedness of the mass vector, $B(H,H)=83^2>0$, and the Hodge hypothesis from the sealed \texttt{M167R\_quad\_lower} via positive semidefiniteness of $M=3D-BD$.")
add(NH+'finite167_odd_neg',r"Level 167, odd sector: every class $D\in\mathbb R^{15}$ with $F D=-D$ has $B(D,D)\le0$.",
 r"The odd eigenspace is $B$-orthogonal to the photon, so the Hodge hypothesis at level 167 gives it.")
# ---- E8Absorption
add(EA+'hasMellin_P8_epstein',r"For $\operatorname{Re}s>8$ the Mellin transform of the $E_8$ absorption state $P_8$ converges and equals $\tfrac12\pi^{-s/2}\Gamma(s/2)Z_{E_8}(s/2)$, where $Z_{E_8}(w)=\sum_{v\ne0}Q(v)^{-w}$ is the Epstein zeta function of $E_8$.",
 r"Termwise Mellin transform of the Gaussian theta terms and Fubini over the lattice sum.")
add(EA+'hasMellin_P8reg',r"For $0<\operatorname{Re}s<8$ the regularised state $P_8(u)-u^{-8}$ has a convergent Mellin transform equal to $\Lambda_8(s)=\tfrac12\Lambda_{E_8}(s/2)$, the continuation of the Epstein--Mellin expression across the strip.",
 r"The theta functional equation $\Theta(1/t)=t^4\Theta(t)$ in the weak-functional-equation framework (\texttt{WeakFEPair}) gives the continuation.")
add(EA+'Λ8_functional',r"$\Lambda_8(8-s)=\Lambda_8(s)$ for every $s\in\mathbb C$: the Mellin spectrum is symmetric about $\operatorname{Re}s=4$ (weight $4$, $k\leftrightarrow4-k$).",
 r"The functional equation of the weak FE pair.")
add(EA+'mellin_P8reg_eq_zero_iff',r"For $0<\operatorname{Re}s<8$, the regularised Mellin spectrum of $P_8$ vanishes at $s$ exactly when the continued Epstein--theta transform $\Lambda_{E_8}(s/2)$ does.",
 r"\texttt{hasMellin\_P8reg}: the Mellin transform is $\tfrac12\Lambda_{E_8}(s/2)$.")
add(EA+'Λ_E8_residue_four',r"The completed $E_8$ zeta function has a simple pole at $w=4$ with residue $1$: $(w-4)\Lambda_{E_8}(w)\to1$ along punctured neighbourhoods of $4$.",
 r"Residue computation in the weak FE pair framework from the leading term $t^{-4}$ of $\Theta$.")
add(EA+'Λ_E8_residue_zero',r"The completed $E_8$ zeta function has a simple pole at $w=0$ with residue $-1$: $w\,\Lambda_{E_8}(w)\to-1$ along punctured neighbourhoods of $0$.",
 r"As above, from the constant term of $\Theta$.")
# ---- DLadder
add(DL+'thetaE8MF_eq_E4',r"The lattice theta function of $E_8$, a weight-$4$ modular form for $SL_2(\mathbb Z)$, equals the normalised Eisenstein series $E_4$ of Mathlib: $\Theta_{E_8}=E_4$.",
 r"The space $M_4(SL_2(\mathbb Z))$ is one-dimensional (\texttt{levelOne\_weight\_four\_rank\_one}) and both forms have constant $q$-coefficient $1$; modularity of $\Theta_{E_8}$ is the inversion $\Theta(1/t)=t^4\Theta(t)$ extended off the imaginary axis by the identity theorem.")
add(DL+'rE8_eq',r"For $n\ge1$ the number of vectors $v\in\mathbb Z^8$ with $v^{\top}E_8v=2n$ is $240\,\sigma_3(n)$ ($240$ roots at $n=1$, $2160$ at $n=2$).",
 r"$\Theta_{E_8}=E_4$ and Mathlib's $q$-expansion $E_4=1+240\sum\sigma_3(n)q^n$.")
add(DL+'LSeriesHasSum_sigma3',r"For $\operatorname{Re}s>4$, the Dirichlet series $\sum\sigma_3(n)n^{-s}$ converges to $\zeta(s)\zeta(s-3)$ (as an \texttt{LSeriesHasSum}).",
 r"$\sigma_3=\zeta*\mathrm{id}^3$ and the product of the two Dirichlet series.")
add(DL+'ZE8_eq_zeta',r"For $\operatorname{Re}s>4$ the Epstein zeta function of $E_8$ is $Z_{E_8}(s)=240\cdot2^{-s}\,\zeta(s)\,\zeta(s-3)$.",
 r"Group the lattice sum by norm: $r(n)=240\sigma_3(n)$ (\texttt{rE8\_eq}) and $L(\sigma_3,s)=\zeta(s)\zeta(s-3)$.")
add(DL+'ZE8cont_eq_Zfun',r"For $w\notin\{0,1,4\}$: $\pi^{w}\Lambda_{E_8}(w)/\Gamma(w)=240\cdot2^{-w}\zeta(w)\zeta(w-3)$. This is the analytic continuation of the $E_8$ Epstein zeta function.",
 r"Both sides are holomorphic on the connected open set $\mathbb C\setminus\{0,1,4\}$ and agree for $\operatorname{Re}w>4$ (\texttt{ZE8\_eq\_zeta}); apply the identity theorem.")
add(DL+'Λ_E8_eq_zero_iff',r"For $0<\operatorname{Re}w<4$, $w\ne1$: $\Lambda_{E_8}(w)=0$ iff $\zeta(w)=0$ or $\zeta(w-3)=0$. (At $w=1$ the pole of $\zeta$ cancels the trivial zero of $\zeta(w-3)$; that case is excluded.)",
 r"\texttt{ZE8cont\_eq\_Zfun}; $\pi^w/\Gamma(w)\ne0$ and $2^{-w}\ne0$.")
add(DL+'mellin_P8reg_eq_zero_iff_zeta',r"For $0<\operatorname{Re}s<8$, $s\ne2$, the regularised Mellin spectrum of the $E_8$ absorption state $P_8(u)-u^{-8}$ vanishes iff $\zeta(s/2)=0$ or $\zeta(s/2-3)=0$. Under RH these are the lines $\operatorname{Re}(s/2)=\tfrac12$ and $\tfrac72$.",
 r"\texttt{hasMellin\_P8reg} identifies the transform with $\tfrac12\Lambda_{E_8}(s/2)$, then \texttt{Λ\_E8\_eq\_zero\_iff} with $w=s/2\ne1$.")
add(DL+'Z4_inversion',r"For $t>0$: $\vartheta(1/t)^4=t^{2}\,\vartheta(t)^4$ where $\vartheta=\mathtt{evenKernel}\ 0$ is the Jacobi theta function: $\Theta_{\mathbb Z^4}(1/t)=t^2\Theta_{\mathbb Z^4}(t)$, weight $2$.",
 r"Mathlib's inversion for \texttt{evenKernel}, $\vartheta(1/t)=t^{1/2}\vartheta(t)$, raised to the fourth power.")
add(DL+'Z2_inversion',r"For $t>0$: $\vartheta(1/t)^2=t\,\vartheta(t)^2$: $\Theta_{\mathbb Z^2}(1/t)=t\,\Theta_{\mathbb Z^2}(t)$, weight $1$.",
 r"The same, squared.")
add(DL+'e8_lines_of_rh',r"Assume Mathlib's \texttt{RiemannHypothesis}. If $0<\operatorname{Re}s<8$, $s\ne2$ and the regularised Mellin transform of $P_8$ vanishes at $s$, then $\operatorname{Re}s=1$ or $\operatorname{Re}s=7$ (the lines $\operatorname{Re}(s/8)=\tfrac18,\tfrac78$).",
 r"\texttt{mellin\_P8reg\_eq\_zero\_iff\_zeta} and RH for $\zeta(s/2)$ resp. $\zeta(s/2-3)$ (nontrivial zeros; the trivial ones are excluded by $\operatorname{Re}$ in the strip).")
add(DL+'rh_strip_of_e8_lines',r"Conversely, if every zero of the $E_8$ spectrum in the strip $0<\operatorname{Re}s<8$, $s\ne2$, has $\operatorname{Re}s\in\{1,7\}$, then every zero $\rho$ of $\zeta$ with $0<\operatorname{Re}\rho<1$ has $\operatorname{Re}\rho=\tfrac12$.",
 r"For $\rho$ take $s=2\rho$: the spectrum vanishes there (\texttt{mellin\_P8reg\_eq\_zero\_iff\_zeta}), so $\operatorname{Re}2\rho\in\{1,7\}$, and $\operatorname{Re}\rho<1$ leaves $\operatorname{Re}\rho=\tfrac12$.")
add(DL+'hasSum_theta_q',r"For $\tau$ in the upper half-plane, $\Theta_{E_8}(\tau)=\sum_{m\ge0}r_{E_8}(m)\,q^m$ with $q=e^{2\pi i\tau}$ (a \texttt{HasSum}), $r_{E_8}(m)=\#\{v\in\mathbb Z^8:v^{\top}E_8v=2m\}$.",
 r"Group the theta sum by the value $Q_h(v)=v^{\top}E_8v/2$ using the evenness of $E_8$ (\texttt{hasSum\_fibre}).")
# ---- DLadder.Low
add(LO+'two_squares_count',r"For $n\ge1$: $\#\{(a,b)\in\mathbb Z^2:a^2+b^2=n\}=4\sum_{d\mid n}\chi_{-4}(d)$, with $\chi_{-4}$ the nontrivial character mod $4$.",
 r"Built from scratch in the Gaussian integers: multiplicativity of the count, the prime case $p\equiv1\pmod4$ (two representations up to units), $p\equiv3\pmod4$ (none) and the powers of $2$.")
add(LO+'ZZ2_eq_zeta',r"For $\operatorname{Re}s>1$ the Epstein zeta function of $\mathbb Z^2$ is $Z_{\mathbb Z^2}(s)=\sum_{(a,b)\ne0}(a^2+b^2)^{-s}=4\,\zeta(s)\,L(\chi_{-4},s)$.",
 r"Group by norm with \texttt{two\_squares\_count}; $\sum_n\bigl(\sum_{d\mid n}\chi(d)\bigr)n^{-s}=\zeta(s)L(\chi,s)$.")
add(LO+'hasMellin_P2reg',r"For $0<\operatorname{Re}s<2$ the regularised absorption state $P_2(u)-u^{-2}$ of $\mathbb Z^2$ has a convergent Mellin transform equal to $\Lambda_2(s)$.",
 r"The theta inversion $\Theta_{\mathbb Z^2}(1/t)=t\Theta_{\mathbb Z^2}(t)$ in the weak-FE framework (weight $1$).")
add(LO+'mellin_P2reg_eq_zero_iff_zeta',r"For $0<\operatorname{Re}s<2$ the regularised Mellin spectrum of $P_2$ vanishes iff $\zeta(s/2)=0$ or $L(\chi_{-4},s/2)=0$. The line $\operatorname{Re}(s/2)=\tfrac12$ is $\operatorname{Re}s=1$, the centre of the strip.",
 r"\texttt{hasMellin\_P2reg}, \texttt{ZZ2\_eq\_zeta} and continuation by the identity theorem.")
add(LO+'d2_lines_of_grh',r"If every zero of $\zeta$ and of $L(\chi_{-4},\cdot)$ with $0<\operatorname{Re}\rho<1$ has $\operatorname{Re}\rho=\tfrac12$, then every zero $s$ of the $D=2$ regularised spectrum with $0<\operatorname{Re}s<2$ has $\operatorname{Re}s=1$.",
 r"\texttt{mellin\_P2reg\_eq\_zero\_iff\_zeta} and the hypothesis at $\rho=s/2$.")
add(LO+'d2_lines_of_rh',r"Assume Mathlib's \texttt{RiemannHypothesis} and the Riemann hypothesis for $L(\chi_{-4},\cdot)$ in the strip. Then every zero of the $D=2$ spectrum with $0<\operatorname{Re}s<2$ has $\operatorname{Re}s=1$.",
 r"\texttt{d2\_lines\_of\_grh}, with RH for $\zeta$ in the form of Mathlib: nontrivial zeros are those with $\rho$ not a negative even integer and $\rho\ne1$ (excluded by $0<\operatorname{Re}\rho<1$).")
add(LO+'grh_strip_of_d2_lines',r"Conversely, if every zero of the $D=2$ spectrum with $0<\operatorname{Re}s<2$ has $\operatorname{Re}s=1$, then every zero of $\zeta$ and of $L(\chi_{-4},\cdot)$ with $0<\operatorname{Re}\rho<1$ has $\operatorname{Re}\rho=\tfrac12$.",
 r"Take $s=2\rho$ and use \texttt{mellin\_P2reg\_eq\_zero\_iff\_zeta}.")
# ---- DLadder.Four
add(F4+'jacobi_four_squares',r"Jacobi's four-square theorem: for $n\ge1$, $\#\{(a,b,c,d)\in\mathbb Z^4:a^2+b^2+c^2+d^2=n\}=8\sum_{d\mid n,\,4\nmid d}d$.",
 r"Via the Hurwitz order built from scratch in $\mathbb H(\mathbb Q)$: left Euclidean division, $24$ units, $\#S(p)=24(p+1)$ through $\mathbb H(\mathbb F_p)\simeq M_2(\mathbb F_p)$, multiplicativity, and the $2$-part by explicit $\mathbb Z^4$ bijections.")
add(F4+'card_S_prime',r"For an odd prime $p$ the set $S(p)$ of Hurwitz quaternions of norm $p$ has $24(p+1)$ elements: the $p+1$ points of $\mathbb P^1(\mathbb F_p)$ index the left ideals of norm $p$, each with $24$ generators.",
 r"Counting the left ideals of norm $p$ through $\mathbb H(\mathbb F_p)\simeq M_2(\mathbb F_p)$ and the $24$ units of the Hurwitz order.")
add(F4+'card_S_eq',r"For $n\ge1$ the number of Hurwitz quaternions of norm $n$ is $24\sum_{d\mid n,\ d\text{ odd}}d$.",
 r"Multiplicativity of the count over coprime factors and \texttt{card\_S\_prime} with its prime-power analogue; the $2$-part is $24$.")
add(F4+'ZZ4_eq_zeta',r"For $\operatorname{Re}s>2$: $Z_{\mathbb Z^4}(s)=\sum_{v\ne0}|v|^{-2s}=8\,(1-4^{1-s})\,\zeta(s)\,\zeta(s-1)$.",
 r"Group by norm with \texttt{jacobi\_four\_squares}: $\sum_n\sigma^{\flat}(n)n^{-s}=(1-4^{1-s})\zeta(s)\zeta(s-1)$ for $\sigma^{\flat}(n)=\sum_{d\mid n,4\nmid d}d$.")
add(F4+'hasMellin_P4reg',r"For $0<\operatorname{Re}s<4$ the regularised state $P_4(u)-u^{-4}$ of $\mathbb Z^4$ has a convergent Mellin transform equal to $\Lambda_4(s)$.",
 r"Theta inversion $\Theta_{\mathbb Z^4}(1/t)=t^2\Theta_{\mathbb Z^4}(t)$ in the weak-FE framework (weight $2$).")
add(F4+'Λ4_functional',r"$\Lambda_4(4-s)=\Lambda_4(s)$ for all $s\in\mathbb C$: the $D=4$ spectrum is symmetric about $\operatorname{Re}s=2$.",
 r"The functional equation of the weak FE pair.")
add(F4+'mellin_P4reg_eq_zero_iff_zeta',r"For $0<\operatorname{Re}s<4$, $s\ne2$: the regularised Mellin spectrum of $P_4$ vanishes iff $\zeta(s/2)=0$, or $\zeta(s/2-1)=0$, or $4^{1-s/2}=1$ (the last family lies on $\operatorname{Re}s=2$).",
 r"\texttt{ZZ4\_eq\_zeta} and continuation: $\Lambda_4$ vanishes iff $\zeta(w)\zeta(w-1)(1-4^{1-w})$ does, $w=s/2$.")
add(F4+'d4_lines_of_rh',r"Assume Mathlib's \texttt{RiemannHypothesis}. If $0<\operatorname{Re}s<4$, $s\ne2$, $4^{1-s/2}\ne1$ and the regularised $D=4$ spectrum vanishes at $s$, then $\operatorname{Re}s\in\{1,3\}$.",
 r"\texttt{mellin\_P4reg\_eq\_zero\_iff\_zeta} and RH for $\zeta(s/2)$ resp. $\zeta(s/2-1)$.")
add(F4+'re_eq_two_of_four_cpow',r"If $4^{1-s/2}=1$ (complex power) then $\operatorname{Re}s=2$.",
 r"Take absolute values: $|4^{1-s/2}|=4^{1-\operatorname{Re}s/2}=1$.")
add(F4+'d4_zeros_of_rh',r"Assume Mathlib's \texttt{RiemannHypothesis}. Every zero $s$ of the $D=4$ regularised spectrum with $0<\operatorname{Re}s<4$, $s\ne2$ has $\operatorname{Re}s\in\{1,3\}$, or $\operatorname{Re}s=2$ with $4^{1-s/2}=1$.",
 r"Split on $4^{1-s/2}=1$; use \texttt{d4\_lines\_of\_rh} and \texttt{re\_eq\_two\_of\_four\_cpow}.")
add(F4+'rh_strip_of_d4_lines',r"Conversely, if every zero of the $D=4$ spectrum in the strip off the family $4^{1-s/2}=1$ has $\operatorname{Re}s\in\{1,3\}$, then every zero $\rho$ of $\zeta$ with $0<\operatorname{Re}\rho<1$ has $\operatorname{Re}\rho=\tfrac12$.",
 r"Take $s=2\rho$; $4^{1-\rho}\ne1$ by \texttt{re\_eq\_two\_of\_four\_cpow} since $\operatorname{Re}2\rho<2$.")
# ---- CascadeBridge
add(CB+'LSeries_sigmaAway',r"For a prime $q$ and $\operatorname{Re}s>2$: $\sum_n\sigma_1^{(q)}(n)n^{-s}=\zeta(s)\zeta(s-1)(1-q^{1-s})$, where $\sigma_1^{(q)}(n)=\sum_{d\mid n,\,q\nmid d}d$.",
 r"$\sigma_1^{(q)}=\zeta*(d\mapsto d\,[q\nmid d])$ and $\sum_{q\nmid d}d\,d^{-s}=\zeta(s-1)(1-q^{1-s})$.")
add(CB+'photon_carries_zeta',r"THE PHOTON CARRIES $\zeta$. Let $T:\mathbb N\to\mathrm{End}_{\mathbb R}M$ be multiplicative on coprime arguments with the Hecke recursion away from the prime $q$ and $T_{q^k}=T_q^k$, and $v\ne0$ with $T_pv=(p+1)v$ for $p\ne q$ and $T_qv=v$. If $T_nv=c(n)v$ for all $n\ge1$ then $c(n)=\sigma_1^{(q)}(n)$ and, for $\operatorname{Re}s>2$, $\sum c(n)n^{-s}=\zeta(s)\zeta(s-1)(1-q^{1-s})$.",
 r"\texttt{hecke\_photon\_eigen} gives $T_nv=\sigma_1^{(q)}(n)v$ for all $n$; compare coefficients ($v\ne0$) and apply \texttt{LSeries\_sigmaAway}.")
add(CB+'brandtTower_photon_all',r"For the sealed Brandt tower $B$ at the prime level $p$, $B.T_n\,\mathrm{photon}=\sigma_1^{(p)}(n)\,\mathrm{photon}$ for every $n\ge1$ (the sealed photon law only covered $n$ prime to $p$).",
 r"The abstract Hecke lemma with the sealed \texttt{T\_one}, \texttt{T\_mul}, \texttt{T\_rec}, \texttt{T\_level\_pow\_mul} and \texttt{photon\_level} ($T_p\,\mathrm{photon}=\mathrm{photon}$).")
add(CB+'level167_photon_carries_sigma',r"The level-167 cascade level carries $\sigma_1^{(167)}$ on its photon at the two Hecke operators the DAG has: $T_2H=\sigma_1^{(167)}(2)H$ ($=3H$) and $F H=\sigma_1^{(167)}(167)H$ ($=H$), $F=\mathrm{frob}_{167}$.",
 r"\texttt{sigmaAway\_167\_two}, \texttt{sigmaAway\_167\_167} and the model's photon eigenvalue and Fricke-fixedness.")
add(CB+'rank_bound',r"If $T:\mathbb R^m\to V$ is linear into a finite-dimensional space, $B(Tv,Tv)<0$ for $v\ne0$ and $B(H,H)>0$, then $m+1\le\dim V$.",
 r"$T$ is injective, and $H$ of positive square lies outside the range, so range$\,\oplus\,\mathbb RH$ has dimension $m+1$.")
add(CB+'window_rank_bound',r"The rank caveat for windows: let $U:S\to V$ be linear on a space $S$ of test functions with $\mathrm{weilForm}_x(g)=-B(Ug,Ug)$ on $S$, $V$ finite-dimensional, $B(H,H)>0$. If $g_1,\dots,g_m\in S$ have positive Weil form on every nonzero combination, then $m+1\le\dim V$.",
 r"\texttt{rank\_bound} applied to $v\mapsto U(\sum v_ig_i)$.")
add(CB+'level167_window_rank_le_14',r"Level 167 carries at most $14$ Weil-positive photon-free windows: for any linear $U$ from a space of test functions into the level-167 model ($\mathbb R^{15}$, form \texttt{L167.BH}, photon \texttt{L167.massR}) with $\mathrm{weilForm}_x(g)=-B(Ug,Ug)$ and $m$ functions with positive Weil form on every nonzero combination, $m\le14$.",
 r"\texttt{window\_rank\_bound} with $\dim\mathbb R^{15}=15$ and $B(H,H)=83^2>0$.")
add(CB+'rh_of_cascadeBridge',r"THE THEORY AS ONE THEOREM. A cascade bridge (a directed tower of finite natural Hodge levels with isometric transition maps, first level the level-167 Brandt model, and for each support $x>1$ an exhausting family of spaces of photon-free windows with linear maps $U_i$ into the levels such that $\mathrm{weilForm}_x(g)=-B_i(U_ig,U_ig)$ and $B_i(U_ig,H_i)=0$) proves Mathlib's \texttt{RiemannHypothesis}. The bridge maps are a hypothesis of the structure.",
 r"Every photon-free window $g$ is visible at some level $i$; there $U_ig\perp H_i$ and the level's Hodge hypothesis gives $B_i(U_ig,U_ig)\le0$, so $\mathrm{weilForm}_x(g)\ge0$: the sealed photon-free positivity, equivalent to RH through the hub.")
add(CB+'CascadeBridge.level_rank_bound',r"Any single finite level $i$ of a cascade bridge, of dimension $n$, sees at most $n-1$ independent Weil-positive photon-free windows at a support $x>1$: if $g_1,\dots,g_m$ are in the visible space and have positive Weil form on every nonzero combination then $m+1\le\dim(C.L_i).V$.",
 r"\texttt{window\_rank\_bound} for the level's $U_i$ on the visible space.")
add(CB+'CascadeBridge.dimension_unbounded',r"If the levels of a cascade bridge are finite-dimensional and the Weil form has infinite rank on photon-free windows at a support $x>1$ (windows $g_0,g_1,\dots$ with positive Weil form on every nonzero finite combination), then the dimensions of the levels are unbounded: for every $m$ some level has $m+1\le\dim V_i$.",
 r"The $g_k$ are visible at a common level for $k<m$ (directedness and exhaustion), then \texttt{level\_rank\_bound}.")
add(CB+'level167_not_whole_bridge',r"Level 167 alone is not the bridge: if the Weil form has infinite rank on photon-free windows at some support, no linear map $U:S\to$ level-167 model with $\mathrm{weilForm}_x=-B(U\cdot,U\cdot)$ on a space $S$ containing the whole family exists. (The family would have at most $14$ members.)",
 r"\texttt{level167\_window\_rank\_le\_14} with $m=15$.")
add(CB+'D16Rung.thetaPairMF_eq',r"$\Theta_{E_8\oplus E_8}=\Theta_{E_8}^2=E_8$: the theta function of the pair, as a weight-$8$ level-one modular form, equals Mathlib's Eisenstein series $E_8$ (normalised).",
 r"The weight-$8$ level-one space is one-dimensional (\texttt{finrank\_weight\_eight}); $\Theta_{E_8}=E_4$ and $E_4^2=E_8$ (\texttt{E4\_mul\_E4}).")
add(CB+'D16Rung.rPair_eq',r"For $n\ge1$ the number of pairs $(v,w)\in\mathbb Z^8\times\mathbb Z^8$ with $Q(v)+Q(w)=2n$ (the vectors of $E_8\oplus E_8$, equivalently of $D_{16}^{+}$, of norm $2n$) is $480\,\sigma_7(n)$.",
 r"$\Theta_{E_8\oplus E_8}=E_8$ and the $q$-expansion $E_8=1+480\sum\sigma_7(n)q^n$.")
add(CB+'D16Rung.ZPair_eq_zeta',r"For $\operatorname{Re}s>8$ the Epstein zeta function of $E_8\oplus E_8$ is $480\cdot2^{-s}\,\zeta(s)\,\zeta(s-7)$.",
 r"Group by norm with \texttt{rPair\_eq}; $L(\sigma_7,s)=\zeta(s)\zeta(s-7)$.")
add(CB+'D16Rung.mellin_P16reg_eq_zero_iff_zeta',r"For $0<\operatorname{Re}s<16$, $s\ne2$: the regularised Mellin spectrum of the $E_8\oplus E_8$ (equivalently $D_{16}^+$) absorption state $P_{16}(u)-u^{-16}$ vanishes iff $\zeta(s/2)=0$ or $\zeta(s/2-7)=0$; under RH the lines $\operatorname{Re}(s/2)=\tfrac12$ and $\tfrac{15}2$. The exclusion $s=2$ is genuine: there the pole of $\zeta$ cancels the trivial zero $\zeta(-6)=0$.",
 r"Continuation of $Z_{E_8\oplus E_8}$ (\texttt{ZPair\_eq\_zeta}) and the weak-FE framework (\texttt{hasMellin\_periodizedReg}); \texttt{Λ\_pair\_eq\_zero\_iff} at $w=s/2\ne1$.")
# ---- Hum167
add(HM+'cube_bijective_167',r"Cubing $x\mapsto x^3$ is a bijection of $\mathbb Z/167$ (there are no cubic characters mod $167$: $\gcd(3,166)=1$).",
 r"\texttt{decide +kernel}.")
add(HM+'no_order_three_167',r"No element of $\mathbb Z/167$ other than $1$ satisfies $x^3=1$: there is no unit of order $3$, so the sextic characters reduce to the quadratic one.",
 r"\texttt{decide +kernel}.")
add(HM+'inert_omega_167',r"$-3$ is a quadratic non-residue modulo $167$ ($y^2\ne-3$ for all $y\in\mathbb Z/167$): $167$ is inert in $\mathbb Q(\sqrt{-3})$.",
 r"\texttt{decide +kernel}.")
add(HM+'inert_i_167',r"$-1$ is a non-residue modulo $167$: $167$ is inert in $\mathbb Q(i)$.",
 r"\texttt{decide +kernel}.")
add(HM+'inert_sqrt5_167',r"$5$ is a non-residue modulo $167$: $167$ is inert in $\mathbb Q(\sqrt5)$.",
 r"\texttt{decide +kernel}.")
add(HM+'mod_classes_167',r"$167\equiv2\pmod3$, $167\equiv3\pmod4$, $167\equiv11\pmod{12}$ and $167\equiv17\pmod{30}$.",
 r"\texttt{decide}.")
add(HM+'rational_cubic_residue_at_inert',r"For a prime $p\equiv2\pmod3$ and $x\ne0$ in $\mathbb F_p$: $x^{(p^2-1)/3}=1$ (every rational integer is a cubic residue at the inert prime of $\mathbb Z[\omega]$ above $p$).",
 r"$(p^2-1)/3=(p-1)\cdot\frac{p+1}3$ and Fermat's little theorem $x^{p-1}=1$.")
add(HM+'rational_cubic_residue_167',r"Every nonzero element of $\mathbb F_{167}$ satisfies $x^{(167^2-1)/3}=1$: a cubic residue in $\mathbb F_{167^2}$.",
 r"The instance $p=167$ of \texttt{rational\_cubic\_residue\_at\_inert}.")

for k in [k for k in S if not k.isascii()]:
    del S[k]; del K[k]
