S={}; K={}
def add(name,stmt,sketch): S[name]=stmt; K[name]=sketch
B='RH.BerryKeating.'; OP='RH.BerryKeating.Operator.'; TH='RH.BerryKeating.Theta.'; PL='RH.BerryKeating.Plancherel.'; DE='RH.BerryKeating.Density.'; BD='RH.BerryKeating.Boundary.'; MO='RH.BerryKeating.Modular.'; HE='RH.BerryKeating.Heisenberg.'; LM='RH.LaxMilgram.'; LP='RH.LPMargin.'
# ---- BerryKeating
add(B+'hasDerivAt_dilate',r"For differentiable $f:\mathbb R\to\mathbb R$ and $u\in\mathbb R$, $x\mapsto (U_xf)(u)=e^{x/2}f(e^xu)$ has derivative $(U_x(Af))(u)$ at $x$, where $Af(u)=u f'(u)+f(u)/2$. So $H=-iA=\tfrac12(xp+px)$ generates the throat flow.",
 r"Product rule for $e^{x/2}\cdot f(e^xu)$ and the chain rule, then \texttt{ring}.")
add(B+'bk_skew',r"For $C^1$ compactly supported $f,g:\mathbb R\to\mathbb R$: $\int (Af)\,g=-\int f\,(Ag)$ with $Af=uf'+f/2$. So $H=-iA$ is symmetric.",
 r"Integrate $\int u\,g\,f'$ by parts (compact support kills the boundary terms) and cancel the $\tfrac12 fg$ terms.")
add(B+'mellin_dilate',r"For every $x\in\mathbb R$, $f:\mathbb R\to\mathbb R$ and $s\in\mathbb C$: $\mathcal M(U_xf)(s)=e^{x(1/2-s)}\,\mathcal Mf(s)$. The Mellin transform diagonalises the dilation flow.",
 r"Pull out the constant $e^{x/2}$, apply Mathlib's \texttt{mellin\_comp\_mul\_left} for the scaling $u\mapsto e^xu$ and combine the exponentials.")
add(B+'norm_exp_eigen',r"$\|e^{x(1/2-s)}\|=e^{x(1/2-\operatorname{Re}s)}$ for real $x$ and complex $s$.",
 r"\texttt{Complex.norm\_exp}.")
add(B+'eigen_unitary_iff',r"The Mellin multiplier $e^{x(1/2-s)}$ has modulus $1$ for every real $x$ if and only if $\operatorname{Re}s=\tfrac12$: the critical line is exactly the real spectrum of $H$ (eigenvalue $E=\operatorname{Im}s$).",
 r"By \texttt{norm\_exp\_eigen}: take $x=1$ for the forward direction; the converse is $e^0=1$.")
add(B+'mellin_gaussian',r"For $\operatorname{Re}s>0$: $\int_0^\infty e^{-\pi u^2}u^{s-1}\,du=\Gamma_{\mathbb R}(s)/2$.",
 r"Substitute $t=u^2$ (\texttt{mellin\_comp\_rpow}) and use Mathlib's Gamma integral $\int_0^\infty t^{s/2-1}e^{-\pi t}dt=\pi^{-s/2}\Gamma(s/2)$.")
add(B+'mellin_xi',r"The throat's ground state $\xi(u)=2^{1/4}e^{-\pi u^2}$ has Mellin transform $\mathcal M\xi(s)=2^{1/4}\Gamma_{\mathbb R}(s)/2$ for $\operatorname{Re}s>0$: the archimedean factor.",
 r"Pull out the constant $2^{1/4}$ and apply \texttt{mellin\_gaussian}.")
add(B+'tsum_mellin_xi_periodized',r"For $\operatorname{Re}s>1$: $\sum_{n\ge1}\mathcal M(\xi(n\,\cdot))(s)=\tfrac{2^{1/4}}2\,\Lambda(s)$, with $\Lambda$ Mathlib's completed Riemann zeta function. The completed zeta function is the Mellin spectrum of the ground state seen by the lattice $\mathbb Z$.",
 r"Each term is $n^{-s}\mathcal M\xi(s)$ (scaling), sum the Dirichlet series to $\zeta(s)$ and use $\Lambda=\Gamma_{\mathbb R}\zeta$.")
add(B+'bk_area',r"For $\ell,\ell',E>0$: $\int_\ell^{E/\ell'}(E/x-\ell')\,dx=E\log\frac{E}{\ell\ell'}-E+\ell\ell'$, the area of the phase-space region $\{x\ge\ell,\ p\ge\ell',\ xp\le E\}$.",
 r"Split the integral, $\int E/x=E\log$, and simplify with \texttt{field\_simp}.")
add(B+'bk_count',r"With $\ell=1$, $\ell'=2\pi$ (one Planck cell): $\frac1{2\pi}\int_1^{E/2\pi}(E/x-2\pi)\,dx=\frac E{2\pi}\bigl(\log\frac E{2\pi}-1\bigr)+1$, the Berry--Keating semiclassical state count.",
 r"\texttt{bk\_area} with $\ell\ell'=2\pi$.")
add(B+'bk_density',r"For $E>0$ the derivative of the count $E\mapsto\frac E{2\pi}(\log\frac E{2\pi}-1)+1$ is $\log(E/2\pi)/2\pi$, the Berry--Keating density of states (the smooth Riemann--von Mangoldt term).",
 r"Product and logarithm rules, then \texttt{field\_simp; ring}.")
# ---- Operator
add(OP+'eigenvalue_real_of_isSelfAdjoint',r"Let $A$ be an unbounded self-adjoint operator (a \texttt{LinearPMap} with $A^\dagger=A$) on a complex Hilbert space. If $v\in\operatorname{dom}A$, $v\ne0$ and $Av=\mu v$, then $\mu$ is real.",
 r"$\langle Av,v\rangle=\langle v,Av\rangle$ by self-adjointness, i.e. $\mu\|v\|^2=\bar\mu\|v\|^2$.")
add(OP+'riemannHypothesis_of_berryKeating',r"Hilbert--P\'olya for an unbounded operator, in the Berry--Keating normalisation: let $A$ be self-adjoint on a complex Hilbert space such that every non-trivial zero $s$ of $\zeta$ has an eigenvector of $A$ with eigenvalue $-i(s-\tfrac12)$. Then Mathlib's \texttt{RiemannHypothesis} holds. Nothing here supplies such an $A$.",
 r"The eigenvalue $-i(s-\frac12)$ is real by \texttt{eigenvalue\_real\_of\_isSelfAdjoint}, so $\operatorname{Re}s=\frac12$; trivial zeros and $s=1$ are excluded by hypothesis.")
# ---- Theta
add(TH+'periodized_eq',r"The periodized ground state $P(u)=\sum_{n\ge1}\xi(nu)$ satisfies, for $u>0$, $P(u)=2^{1/4}\bigl(\vartheta(u^2)-1\bigr)/2$ with $\vartheta=$ Mathlib's even Hurwitz kernel \texttt{evenKernel 0}.",
 r"The sum of \texttt{hasSum\_xi\_periodized}.")
add(TH+'hasSum_xi_periodized',r"For $u>0$ the dilates $\xi(nu)$, $n\ge1$, are summable with sum $2^{1/4}(\vartheta(u^2)-1)/2$, where $\vartheta(t)=\sum_{n\in\mathbb Z}e^{-\pi n^2t}$ (\texttt{evenKernel 0}).",
 r"Mathlib's \texttt{hasSum\_nat\_cosKernel\_0} for the theta kernel and the identity $\xi(nu)=2^{1/4}e^{-\pi n^2u^2}$.")
add(TH+'hasMellin_strip',r"For any weak functional-equation pair $P$ over $\mathbb C$ and $0<\operatorname{Re}s<k$, the Mellin transform of $f-f_0-\epsilon x^{-k}g_0$ (both constant terms subtracted) converges and equals $\Lambda(s)$.",
 r"Mathlib's strong FE-pair modification $f_{\rm modif}$ (the regularised $\Lambda_0$), the Mellin transform of the correction term on the strip (\texttt{hasMellin\_corr}), and the equality $f_{\rm modif}-{\rm corr}=f-f_0-\epsilon x^{-k}g_0$ off $x=1$.")
add(TH+'hasMellin_thetaReg',r"For $0<\operatorname{Re}s<\tfrac12$ the Mellin transform of $\vartheta-1-t^{-1/2}$ converges and equals the completed even Hurwitz zeta function $\Lambda_{FE}(s)$ of \texttt{hurwitzEvenFEPair 0}.",
 r"\texttt{hasMellin\_strip} for the Hurwitz FE-pair, with $k=\tfrac12$.")
add(TH+'hasMellin_periodized',r"For $\operatorname{Re}s>1$ the plain Mellin transform of $P$ converges and equals $\tfrac{2^{1/4}}2\,\Lambda(s)$: the integral form of \texttt{tsum\_mellin\_xi\_periodized}.",
 r"Termwise Mellin sums (as in \texttt{tsum\_mellin\_xi\_periodized}) together with the convergence of the Mellin integral of $P$.")
add(TH+'hasMellin_periodizedReg',r"For $0<\operatorname{Re}s<1$ the regularised state $P_{\rm reg}(u)=P(u)-2^{1/4}/(2u)$ (the pole at $0$ subtracted) has a convergent Mellin transform, equal to $\tfrac{2^{1/4}}2\Lambda(s)$.",
 r"$P_{\rm reg}$ agrees on $(0,\infty)$ with $\tfrac{2^{1/4}}2\,(\vartheta(u^2)-1-u^{-1})$; apply \texttt{hasMellin\_thetaReg} after the scaling $t=u^2$.")
add(TH+'completedRiemannZeta_eq_mellin_periodizedReg',r"For $0<\operatorname{Re}s<1$: $\Lambda(s)=\frac2{2^{1/4}}\,\mathcal M(P_{\rm reg})(s)$.",
 r"\texttt{hasMellin\_periodizedReg}, solved for $\Lambda$.")
add(TH+'riemannZeta_eq_zero_iff_mellin_periodizedReg',r"Connes' spectral realisation in its simplest form: for $0<\operatorname{Re}s<1$, $\zeta(s)=0$ if and only if the Mellin transform $\mathcal M(P_{\rm reg})(s)$ of the regularised periodized ground state vanishes. The zeros in the strip are the Mellin spectrum of $P_{\rm reg}$.",
 r"$\Lambda(s)=\Gamma_{\mathbb R}(s)\zeta(s)$ with $\Gamma_{\mathbb R}(s)\neq0$ in the strip, and \texttt{completedRiemannZeta\_eq\_mellin\_periodizedReg}.")
# ---- Plancherel
add(PL+'throat_spectral_exp',r"The spectral side of the throat, exponential form. For real $x$: $1/\sqrt{\cosh x}=\frac1\pi\int_{\mathbb R}\|\mathcal M\xi(\tfrac12+it)\|^2e^{-ixt}\,dt$ (as a complex number).",
 r"The throat identity $\int\xi\,U_x\xi=1/\sqrt{\cosh x}$ on the half-line (\texttt{throat\_halfLine}) becomes a Fourier pairing of $\psi$; Parseval for $\psi$ (\texttt{psi\_parseval}, by Fourier inversion with the explicit $O(1/t^2)$ Gamma decay) and $\mathcal F\psi(t/2\pi)=\mathcal M\xi(\tfrac12+it)$.")
add(PL+'throat_spectral',r"The same, real form: $1/\sqrt{\cosh x}=\frac1\pi\int_{\mathbb R}\|\mathcal M\xi(\tfrac12+it)\|^2\cos(xt)\,dt$.",
 r"Real part of \texttt{throat\_spectral\_exp}.")
add(PL+'integral_specM_sq',r"Mellin--Plancherel for the ground state: $\int_{\mathbb R}\|\mathcal M\xi(\tfrac12+it)\|^2dt=\pi$ (that is, $\frac1{2\pi}\int\|\mathcal M\xi\|^2=\int_0^\infty\xi^2=\tfrac12$).",
 r"\texttt{throat\_spectral} at $x=0$.")
add(PL+'throat_spectral_gammaR',r"The spectral side with the $\Gamma_{\mathbb R}$ factor: $1/\sqrt{\cosh x}=\frac{\sqrt2}{4\pi}\int_{\mathbb R}\|\Gamma_{\mathbb R}(\tfrac12+it)\|^2\cos(xt)\,dt$.",
 r"Insert $\mathcal M\xi(s)=2^{1/4}\Gamma_{\mathbb R}(s)/2$ into \texttt{throat\_spectral}.")
add(PL+'throat_spectral_gamma',r"The spectral side with Euler's $\Gamma$: $1/\sqrt{\cosh x}=\frac{\sqrt2}{4\pi\sqrt\pi}\int_{\mathbb R}\|\Gamma(\tfrac14+\tfrac{it}2)\|^2\cos(xt)\,dt$, i.e. $(2\pi)^{-3/2}\int|\Gamma(\frac14+\frac{it}2)|^2\cos(xt)\,dt$. The Gamma/Barnes integral is a consequence of the throat identity here, not an independent proof of it.",
 r"$\Gamma_{\mathbb R}(\tfrac12+it)=\pi^{-1/4-it/2}\Gamma(\tfrac14+\tfrac{it}2)$ has $\|\Gamma_{\mathbb R}\|^2=\pi^{-1/2}\|\Gamma\|^2$.")
add(PL+'fourier_psi_eq_specM',r"For the log-variable ground state $\psi(u)=e^{-u/2}\xi(e^{-u})$ and the Mellin spectrum $\mathrm{specM}(t)=\mathcal M\xi(\tfrac12+it)$: $\mathcal F\psi(w)=\mathrm{specM}(2\pi w)$ (Mathlib's Fourier transform $e^{-2\pi i\cdot}$).",
 r"The log variable $v=e^{-u}$ turns the Mellin transform on $\operatorname{Re}s=\tfrac12$ into a Fourier transform (\texttt{fourier\_psi}).")
add(PL+'norm_Gamma_le',r"For $\operatorname{Re}z>0$: $\|\Gamma(z)\|\le\Gamma(\operatorname{Re}z)$ (not in Mathlib at the pin).",
 r"Bound the Gamma integral $\int_0^\infty t^{z-1}e^{-t}dt$ in norm by the integral of the norm.")
add(PL+'psi_parseval',r"Parseval for $\psi$: $\int\psi(u+y)\psi(u)\,du=\int e^{2\pi iyw}\,\mathcal F\psi(w)\,\mathcal F\psi(-w)\,dw$ for every real $y$.",
 r"Fourier inversion for $\psi$ (integrable, with integrable $\mathcal F\psi$) and the self-adjointness $\int\mathcal Ff\cdot g=\int f\cdot\mathcal Fg$.")
add(PL+'throat_halfLine',r"The throat pairing over $\mathbb R$ is twice the half-line pairing: $\int_0^\infty\xi(v)\,(U_y\xi)(v)\,dv=\tfrac12\cdot\frac1{\sqrt{\cosh y}}$ (since $\xi$ is even).",
 r"The sealed identity $\int_{\mathbb R}\xi\,U_y\xi=1/\sqrt{\cosh y}$ and evenness of $\xi$.")
# ---- Density
add(DE+'re_digamma_sub_half_log_le',r"For $y\ge1$: $\bigl|\operatorname{Re}\psi(\tfrac14+iy)-\tfrac12\log(y^2+\tfrac1{16})\bigr|\le\mathrm{tailB}(y)$, with $\mathrm{tailB}(y)=\sum_{m\ge0}\frac2{(m-1/4)^2+y^2}$ (unit 27's frozen definition, reused).",
 r"The sealed digamma series gives $\operatorname{Re}\psi(\frac14+iy)+\gamma=\sum_m[\frac1{m+1}-\frac{m+1/4}{(m+1/4)^2+y^2}]$; the midpoint logs telescope (\texttt{partial\_sum\_bound}) up to the tail.")
add(DE+'re_digamma_sub_log_le',r"Quantitative Stirling on the line $\operatorname{Re}z=\tfrac14$: for $y\ge1$, $|\operatorname{Re}\psi(\tfrac14+iy)-\log y|\le\mathrm{tailB}(y)+\frac1{32y^2}$.",
 r"\texttt{re\_digamma\_sub\_half\_log\_le} and $0\le\tfrac12\log(y^2+\tfrac1{16})-\log y\le\tfrac1{32y^2}$.")
add(DE+'tendsto_re_digamma_sub_log',r"$\operatorname{Re}\psi(\tfrac14+iy)-\log y\to0$ as $y\to+\infty$: Stirling for the digamma on the line $\operatorname{Re}z=\tfrac14$ (Mathlib has none at the pin).",
 r"The bound of \texttt{re\_digamma\_sub\_log\_le} with $\mathrm{tailB}(y)\to0$ (dominated convergence, majorant $8/(m+1)^2$).")
add(DE+'archKernel_sub_log_le',r"For $\tau\ge2$: $|k(\tau)-\log\frac\tau{2\pi}|\le\mathrm{tailB}(\tau/2)+\frac1{32(\tau/2)^2}$, with $k=$ \texttt{RH.Thesis.archKernel}.",
 r"$k(\tau)=\operatorname{Re}\psi(\tfrac14+i\tau/2)-\log\pi$ and \texttt{re\_digamma\_sub\_log\_le} at $y=\tau/2$.")
add(DE+'archKernel_sub_log_tendsto',r"The Weil archimedean kernel is the Berry--Keating logarithm: $k(\tau)-\log\frac\tau{2\pi}\to0$ as $\tau\to+\infty$ (the limit constant is exactly $0$).",
 r"\texttt{tendsto\_re\_digamma\_sub\_log} at $y=\tau/2$ and $\log(\tau/2)-\log\pi=\log(\tau/2\pi)$.")
add(DE+'archKernel_div_sub_bk_tendsto',r"$k(\tau)/2\pi-\log(\tau/2\pi)/2\pi\to0$ as $\tau\to+\infty$.",
 r"\texttt{archKernel\_sub\_log\_tendsto} divided by $2\pi$.")
add(DE+'archKernel_div_sub_deriv_bkCount_tendsto',r"The Weil kernel against the Berry--Keating semiclassical density: $k(\tau)/2\pi-\frac{d}{dE}\bigl[\frac E{2\pi}(\log\frac E{2\pi}-1)+1\bigr]_{E=\tau}\to0$ as $\tau\to+\infty$.",
 r"The derivative of \texttt{bkCount} is $\log(E/2\pi)/2\pi$ (\texttt{hasDerivAt\_bkCount}); apply \texttt{archKernel\_div\_sub\_bk\_tendsto}.")
# ---- Boundary
add(BD+'fricke_fricke',r"The Fricke reflection $(Rf)(u)=u^{-1}f(u^{-1})$ is an involution off $u=0$: $R(Rf)(u)=f(u)$ for $u\ne0$.",
 r"Unfold twice: $u^{-1}\cdot(u^{-1})^{-1}f(u)=f(u)$.")
add(BD+'fricke_pairing',r"$R$ is an isometry of the throat pairing on $(0,\infty)$: $\int_0^\infty(Rf)(Rg)\,du=\int_0^\infty fg\,du$, with no integrability assumed.",
 r"The change of variables $w=1/u$, $dw=u^{-2}du$, as an identity of Bochner integrals.")
add(BD+'fricke_dilate',r"$RU_x=U_{-x}R$ exactly, at every $u$: the Fricke reflection inverts the dilation flow.",
 r"Unfold both sides, use $(e^{-x}u)^{-1}=e^xu^{-1}$ and $e^{-x/2}e^x=e^{x/2}$, and close by \texttt{ring}.")
add(BD+'bk_fricke',r"$A(Rf)=-R(Af)$ at $u\ne0$ when $f$ is differentiable at $u^{-1}$: the generator $A$ anticommutes with $R$.",
 r"Differentiate $u^{-1}f(u^{-1})$ by the chain rule and compare with $-u^{-1}\bigl(u^{-1}f'(u^{-1})+f(u^{-1})/2\bigr)$.")
add(BD+'bk_swaps_sectors',r"For $f$ differentiable on $(0,\infty)$: $f$ even ($Rf=f$) implies $Af$ odd ($R(Af)=-Af$), and $f$ odd implies $Af$ even. So $H=-iA$ swaps the Fricke sectors; the sector-preserving operators are the even functions of $H$.",
 r"\texttt{bk\_fricke} on each sector.")
add(BD+'dirichlet_of_isOdd',r"Dirichlet datum: an odd-sector function ($Rf=-f$) satisfies $f(1)=0$, i.e. $\varphi_f(0)=0$ for the log chart $\varphi_f(v)=e^{v/2}f(e^v)$.",
 r"$Rf(1)=f(1)=-f(1)$.")
add(BD+'neumann_of_isEven',r"Neumann datum: an even-sector function that is differentiable on $(0,\infty)$ has $(Af)(1)=f'(1)+f(1)/2=0$, i.e. $\varphi_f'(0)=0$.",
 r"Differentiate $Rf=f$ at $u=1$.")
add(BD+'halfLine_adjoint_eigen_plus',r"On the half-line $(0,\infty)$ let $T=-i\,d/dv$ with domain $C_c^\infty(0,\infty)$ in $L^2(0,\infty)$. Then $\psi_+=e^{-v}$ lies in the domain of the unbounded adjoint $T^\dagger$ and $T^\dagger\psi_+=i\psi_+$.",
 r"For a test function $\varphi$: $\langle T\varphi,\psi_+\rangle=\langle\varphi,i\psi_+\rangle$ by one integration by parts (\texttt{mem\_adj}).")
add(BD+'halfLine_ker_plus',r"Every $\psi\in\operatorname{dom}T^\dagger$ with $T^\dagger\psi=i\psi$ on the half-line is a constant multiple of $e^{-v}$: $\ker(T^\dagger-i)$ is the line spanned by $e^{-v}$ (dimension $1$).",
 r"A weak solution of $-i\psi'=i\psi$ is a.e. $ce^{-v}$ (du Bois--Reymond, \texttt{adj\_eigen\_form}).")
add(BD+'halfLine_ker_minus',r"Every $\psi\in\operatorname{dom}T^\dagger$ with $T^\dagger\psi=-i\psi$ on the half-line is zero. With \texttt{halfLine\_ker\_plus}: deficiency indices $(1,0)$.",
 r"The only candidate is $e^{+v}$, which is not in $L^2(0,\infty)$.")
add(BD+'halfLine_adjoint_not_isSelfAdjoint',r"The adjoint $T^\dagger$ of the half-line operator is not self-adjoint (it has the non-real eigenvalue $i$), so $T$ is not essentially self-adjoint. By von Neumann's theorem (cited, not formalised) unequal deficiency indices then leave no self-adjoint extension at all.",
 r"A self-adjoint operator has only real eigenvalues, but \texttt{halfLine\_adjoint\_eigen\_plus} gives the eigenvalue $i$.")
add(BD+'fullLine_ker_plus',r"On the full line $\mathbb R$ (no boundary) every $\psi\in\operatorname{dom}T^\dagger$ with $T^\dagger\psi=i\psi$ is zero: neither $e^{-v}$ nor $e^{v}$ is in $L^2(\mathbb R)$. Deficiency $(0,0)$, plus side.",
 r"As on the half-line, a solution is $ce^{-v}$, which blows up at $-\infty$.")
add(BD+'fullLine_ker_minus',r"On the full line, every $\psi\in\operatorname{dom}T^\dagger$ with $T^\dagger\psi=-i\psi$ is zero: $e^{+v}$ blows up at $+\infty$. Deficiency $(0,0)$, minus side.",
 r"As above with $e^{+v}$.")
# ---- Modular
add(MO+'dist_iy_dilate',r"On the imaginary axis of the upper half-plane the dilation $y\mapsto e^xy$ is a translation: $d_{\mathbb H}(iy,ie^xy)=|x|$.",
 r"Mathlib's distance between two points of one vertical line, $|\log(y'/y)|$, with $\log(e^xy/y)=x$.")
add(MO+'diagMat_isometry',r"$D_x=\operatorname{diag}(e^{x/2},e^{-x/2})\in SL_2(\mathbb R)$ acts on $\mathbb H$ as an isometry.",
 r"$SL_2(\mathbb R)$ acts isometrically on $\mathbb H$ (Mathlib).")
add(MO+'dilation_is_geodesic_translation',r"The dilation $iy\mapsto ie^xy$ is the action of $D_x$, an isometry, and moves every point of the imaginary axis by hyperbolic distance exactly $|x|$: the throat flow is the geodesic flow along the axis.",
 r"$D_x\cdot iy=ie^xy$ by direct computation and \texttt{dist\_iy\_dilate}.")
add(MO+'S_smul_axisPt',r"$S\cdot ie^v=ie^{-v}$ for the modular generator $S$: $S$ acts on the imaginary axis as $y\mapsto1/y$, i.e. $v\mapsto-v$ in the log chart.",
 r"Mathlib's \texttt{modular\_S\_smul}: $S\cdot z=-z^{-1}$, and $-1/(ie^v)=ie^{-v}$.")
add(MO+'Sr_conj_diagMat',r"$S\,D_x\,S^{-1}=D_{-x}$ in $SL_2(\mathbb R)$: the exact analogue of $RU_x=U_{-x}R$.",
 r"Matrix multiplication.")
add(MO+'fricke_dictionary',r"Dictionary between the Berry--Keating throat and the modular geodesic. In the log chart $v=\log u$ of the point $ie^v$: the throat flow $U_x$ is the action of $D_x$ and $R$ is the action of $S$ (the chart values of $U_xf$ and $Rf$ are the chart values of $f$ at the log-height of $D_x\cdot ie^v$ and $S\cdot ie^v$); $RU_x=U_{-x}R$ corresponds to $SD_x=D_{-x}S$; $D_x$ moves the axis by $|x|$; and $S$ fixes $i$, the chart origin $u=1$.",
 r"Each clause is a computation with \texttt{S\_smul\_axisPt}, \texttt{diagMat\_smul\_axisPt}, \texttt{dist\_iy\_dilate} and \texttt{fricke\_dilate}.")
add(MO+'fricke_eq_slash',r"The weight factor $u^{-1}$ of $R$ is the automorphy factor of $S$: for $u>0$, $(Rf)(u)=|j(S,iu)|^{-1}\,f(\operatorname{Im}(S\cdot iu))$ with $j(S,z)=z$.",
 r"$\operatorname{denom}(S,iu)=iu$ and $\operatorname{Im}(S\cdot iu)=u^{-1}$.")
add(MO+'evenKernel_inv_of_S',r"The theta functional equation, derived from \texttt{jacobiTheta\_S\_smul}: for $t>0$, $\vartheta(1/t)=\sqrt t\,\vartheta(t)$ with $\vartheta=$ \texttt{evenKernel 0}.",
 r"Evaluate $\theta(S\cdot\tau)=\sqrt{-i\tau}\,\theta(\tau)$ at $\tau=it$ and identify the even kernel with $\theta(it)$.")
add(MO+'periodizedReg_isEven',r"The regularised periodized ground state $P_{\rm reg}=P-2^{1/4}/(2u)$ is exactly Fricke-even: $RP_{\rm reg}=P_{\rm reg}$, with no defect. The dropped $n=0$ term and the pole term cancel the defect of $P$.",
 r"$P=\mathrm{groundZ}-2^{1/4}/2$ with $\mathrm{groundZ}=\tfrac{2^{1/4}}2\vartheta(u^2)$ Fricke-even by the theta functional equation (\texttt{evenKernel\_inv\_of\_S}); then $RP_{\rm reg}=P_{\rm reg}$ by \texttt{field\_simp} and \texttt{nlinarith}.")
add(MO+'mellin_fricke',r"For every $f:\mathbb R\to\mathbb C$ and $s\in\mathbb C$ (no convergence hypothesis): $\mathcal M\bigl(t\mapsto t^{-1}f(t^{-1})\bigr)(s)=\mathcal Mf(1-s)$. The Fricke reflection is the Mellin symmetry $s\mapsto1-s$.",
 r"The substitution $w=1/t$ as an identity of Bochner integrals.")
add(MO+'mellin_periodizedReg_symm',r"The Mellin spectrum of the regularised periodized ground state is symmetric under $s\mapsto1-s$: $\mathcal M(P_{\rm reg})(s)=\mathcal M(P_{\rm reg})(1-s)$ for every $s$.",
 r"\texttt{mellin\_fricke} with the Fricke-evenness \texttt{periodizedReg\_isEven}.")
add(MO+'axisPt_mem_fd_iff',r"The imaginary axis meets the standard fundamental domain $\mathcal D$ exactly in the ray $\{iy:y\ge1\}$: $ie^v\in\mathcal D\iff v\ge0$.",
 r"Unfold the membership conditions $|\operatorname{Re}|\le\tfrac12$, $|\tau|\ge1$.")
add(MO+'dirichlet_on_axis',r"Dirichlet on the whole axis (the Hartnoll--Yang wall): if $F:\mathbb H\to\mathbb R$ is odd under the reflection $\sigma\tau=-\bar\tau$, then $F(ie^v)=0$ for every $v$.",
 r"$\sigma$ fixes the axis pointwise, so $F=-F$ there.")
add(MO+'orderOf_S',r"$S$ has order $4$ in $SL_2(\mathbb Z)$.",
 r"$S^4=(S^2)^2=1$ and $S^2=-1\neq1$, by Mathlib's \texttt{orderOf\_eq\_prime\_pow}.")
add(MO+'orderOf_ST',r"$ST$ has order $6$ in $SL_2(\mathbb Z)$.",
 r"$(ST)^6=((ST)^3)^2=1$, and neither $(ST)^3=-1$ nor $(ST)^2$ is $1$ (\texttt{orderOf\_eq\_of\_pow\_and\_pow\_div\_prime} for the primes $2,3$).")
add(MO+'stabilizer_I_eq_pow',r"The stabiliser of the corner $\tau=i$ in $SL_2(\mathbb Z)$ is the cyclic group $\langle S\rangle$ of order $4$: $g\cdot i=i\iff g=S^k$ for some $k<4$.",
 r"Mathlib's \texttt{stabilizer\_I} ($\{\pm1,\pm S\}$) rewritten with $S^2=-1$.")
add(MO+'stabilizer_rho_eq_pow',r"The stabiliser of the corner $\tau=\rho=e^{2\pi i/3}$ is the cyclic group $\langle ST\rangle$ of order $6$: $g\cdot\rho=\rho\iff g=(ST)^k$ for some $k<6$.",
 r"Mathlib's \texttt{stabilizer\_rho} rewritten with $(ST)^3=-1$.")
# ---- Heisenberg
add(HE+'logDeriv_tate_critical',r"The logarithmic derivative of the Tate multiplier $\mathrm{tate}(s)=\Gamma_{\mathbb R}(s)/\Gamma_{\mathbb R}(1-s)$ on the critical line is the archimedean kernel: $(\gamma'/\gamma)(\tfrac12+it)=k(t)$ exactly, in particular real.",
 r"Differentiate $\Gamma_{\mathbb R}$ via the digamma function: its log-derivative is $-\tfrac12\log\pi+\tfrac12\psi(s/2)$; on the line the sum of the terms for $s$ and $1-s$ is the real number $k(t)$ (\texttt{lg\_add\_critical}).")
add(HE+'norm_tate_critical',r"The Tate multiplier is unitary on the critical line: $|\mathrm{tate}(\tfrac12+it)|=1$.",
 r"$|\Gamma_{\mathbb R}(1-s)|=|\Gamma_{\mathbb R}(s)|$ on $\operatorname{Re}s=\tfrac12$ (conjugate Gamma arguments).")
add(HE+'tate_gaussC',r"Tate's local functional equation for the dilated Gaussians $g_c(u)=e^{-\pi c^2u^2}$: for $c>0$ and $0<\operatorname{Re}s<1$, $\mathcal M(\hat g_c)(s)=\bigl[\Gamma_{\mathbb R}(s)/\Gamma_{\mathbb R}(1-s)\bigr]\,\mathcal M(g_c)(1-s)$. Only the Gaussian family is proved, not general even Schwartz functions.",
 r"$\hat g_c=c^{-1}g_{1/c}$, the Mellin transform of a Gaussian (\texttt{mellin\_gaussC}) and the scaling rule.")
add(HE+'heis_xi',r"The operator identity for the Gaussian ground state: $\int\ln|u|\,\xi(u)^2du+\int\ln|w|\,(\mathcal F\xi)(w)^2dw=\frac1\pi\int_{\mathbb R}k(t)\,\|\mathcal M\xi(\tfrac12+it)\|^2dt$. The quadratic form of Heisenberg's $\ln|x|+\ln|p|$ on $\xi$ is the quadratic form of the Mellin multiplier $k=$ \texttt{archKernel}.",
 r"$\mathcal F\xi=\xi$ and $\ln v\leftrightarrow d/ds$ (\texttt{mellin\_log\_xi}), the log variable (\texttt{mellin\_eq\_fourier}), Parseval against $\psi$ and $\operatorname{Re}(\Gamma_{\mathbb R}'/\Gamma_{\mathbb R})(\frac12+it)=k(t)/2$; the normalisation is \texttt{integral\_specM\_sq}.")
add(HE+'heis_dilate_xi_eq_specQuad',r"The same identity on the whole family $U_x\xi$ (every normalised centred Gaussian): $\mathrm{heis}(U_x\xi)=\mathrm{specQuad}(U_x\xi)$, with $\mathrm{specQuad}(f)=\frac1\pi\int k\,\|\mathcal Mf(\tfrac12+it)\|^2dt$.",
 r"Dilation invariance of both sides (\texttt{heis\_dilate\_xi}, \texttt{specQuad\_dilate}) and \texttt{heis\_xi}.")
add(HE+'archKernel_mono',r"Monotonicity of the archimedean kernel in $|t|$: $|t|\le|u|$ implies $k(t)\le k(u)$.",
 r"Each term of the digamma series increases with $|t|$.")
add(HE+'archKernel_zero_le',r"$k(t)\ge k(0)=\operatorname{Re}\psi(\tfrac14)-\log\pi$ for every real $t$.",
 r"\texttt{archKernel\_mono} with $|0|\le|t|$.")
add(HE+'archKernel_zero_le_heis_xi',r"Heisenberg's logarithmic uncertainty principle with the Weil constant, for $\xi$: $\int\ln|u|\,\xi^2+\int\ln|w|\,(\mathcal F\xi)^2\ge\psi(\tfrac14)-\log\pi$. Sharpness of the constant (that it is the infimum over $L^2$) is not proved.",
 r"$k\ge k(0)$ against the probability density $\|\mathcal M\xi\|^2/\pi$ in \texttt{heis\_xi}.")
add(HE+'specQuad_dilate',r"The multiplier $k$ commutes with the Berry--Keating dilation flow: $\mathrm{specQuad}(U_xf)=\mathrm{specQuad}(f)$ for every real $f$ and every $x$.",
 r"$\mathcal M(U_xf)(\frac12+it)=e^{-ixt}\mathcal Mf(\frac12+it)$ has the same modulus (\texttt{mellin\_dilate}).")
add(HE+'heis_dilate',r"Dilation invariance of Heisenberg's logarithmic functional $\mathrm{heis}(f)=\int\ln|u|f^2+\int\ln|w|(\mathcal Ff)^2$: under $U_x$ the term $\ln|u|$ shifts by $-x$ and $\ln|w|$ by $+x$, so $\mathrm{heis}(U_xf)=\mathrm{heis}(f)$, given the integrability of the four integrands and Plancherel $\|\mathcal Ff\|_2=\|f\|_2$ as hypotheses.",
 r"\texttt{lnMoment\_dilate} and \texttt{fhat\_dilate} ($|\mathcal FU_xf|=U_{-x}|\mathcal Ff|$) and the equality of the two norms.")
# ---- LaxMilgram
add(LM+'lax_milgram',r"Lax--Milgram (the Prove2me statement): a coercive continuous bilinear form $B$ on a real Hilbert space $V$ induces a continuous linear isomorphism $V\simeq V$.",
 r"Mathlib's \texttt{IsCoercive.continuousLinearEquivOfBilin}.")
add(LM+'operator_of_coercive',r"For a coercive continuous bilinear form $B$ on a real Hilbert space there is an invertible bounded operator $T$ with $\langle Tv,w\rangle=B(v,w)$ and a margin $C>0$ with $C\|v\|^2\le\langle Tv,v\rangle$. The hypothesis (coercivity of a Weil form) would be of RH strength: this runs from positivity to the operator, not towards positivity.",
 r"Riesz representation for $T$, and the coercivity constant.")
add(LM+'norm_realisation_of_coercive',r"A coercive form is a squared norm: there is $C>0$ with $C\|v\|^2\le B(v,v)$ for all $v$, and $B(v,v)=0\iff v=0$; so $v\mapsto\sqrt{B(v,v)}$ is a norm equivalent to the Hilbert norm.",
 r"The coercivity constant gives the lower bound; $B(v,v)=0$ forces $\|v\|=0$.")
# ---- LPMargin
add(LP+'flux_identity',r"The cusp flux is rank one. For resonance states $f=\sum c_ik_i$ with $k_i(w)=1/(w+\overline{w_i})$ and $\operatorname{Re}w_i>0$: $2\operatorname{Re}\langle Bf,f\rangle=-\bigl|\sum_ic_i\bigr|^2$.",
 r"With $\langle Bk_i,k_j\rangle=-\overline{w_i}\,\mathrm{kpair}_{ij}$: add the complex conjugate of $\langle Bf,f\rangle$ and use $(w_j+\overline{w_i})\,\mathrm{kpair}_{ij}=1$, so the double sum collapses to $-|\sum c_i|^2$.")
add(LP+'margin_eq',r"The literal margin form $Q_a(f)=-\operatorname{Re}\langle Bf,f\rangle-a\|f\|^2$ on resonance states is $Q_a=\tfrac12\bigl|\sum_ic_i\bigr|^2-a\,\operatorname{Re}\,\mathrm{energy}(w,c)$.",
 r"\texttt{flux\_identity}.")
add(LP+'margin_single',r"The diagonal of the margin form is RH zero by zero: on the single resonance state $k_j$, $Q_a(k_j)=\dfrac{\operatorname{Re}w_j-a}{2\operatorname{Re}w_j}$. With $a=\tfrac14$ and $w_j=\rho/2$ this vanishes exactly on the line.",
 r"\texttt{margin\_eq} with $\sum c_i=1$ and $\|k_j\|^2=1/(2\operatorname{Re}w_j)$.")
add(LP+'margin_single_nonneg_iff',r"$Q_a(k_j)\ge0\iff a\le\operatorname{Re}w_j$.",
 r"\texttt{margin\_single}, since $\operatorname{Re}w_j>0$.")
add(LP+'energy_pair_pos',r"Two distinct resonance states with $c=(1,-1)$ have positive norm: $\operatorname{Re}\,\mathrm{energy}(w,(1,-1))>0$ when $w_0\ne w_1$.",
 r"The energy is $\frac1{2\operatorname{Re}w_0}+\frac1{2\operatorname{Re}w_1}-2\operatorname{Re}\frac1{w_1+\overline{w_0}}$; positivity is an explicit real inequality, strict when $w_0\neq w_1$ (\texttt{nlinarith}).")
add(LP+'margin_pair_neg',r"A NEGATIVE result. The literal margin form is indefinite, and this does not depend on RH: for every $a>0$ and any two distinct resonance data with $\operatorname{Re}w_i>0$, the zero-flux state $k_0-k_1$ has $Q_a<0$. So the Lax--Phillips margin form is not a positivity statement, and not the Weil form.",
 r"Zero flux ($\sum c_i=0$) makes $Q_a=-a\|f\|^2$, and $\|k_0-k_1\|^2>0$ (\texttt{energy\_pair\_pos}).")
add(LP+'margin_line',r"On the unitary-zero line the margin form has no diagonal: for $w_j=\tfrac14+i\delta_j$ and real $c$, $Q_{1/4}\bigl(\sum c_jk_j\bigr)=\tfrac12\sum_{i,j}c_ic_j\,\dfrac{u_{ij}^2}{1+u_{ij}^2}$ with $u_{ij}=2(\delta_i-\delta_j)$. The kernel vanishes at $u=0$, so the diagonal $\sum c_j^2$ of the Weil form does not occur.",
 r"\texttt{margin\_eq} with $\operatorname{Re}w=\frac14$: $\frac1{w_j+\overline{w_i}}=\frac1{\frac12+iu_{ij}/2}$ and the flux $1$ minus the Poisson--Cauchy Gram.")
add(LP+'energy_eq_integral',r"Observability: the Lax--Phillips energy of a resonance state is the energy of its cusp output signal: $\|\sum c_ik_i\|^2=\int_0^\infty\bigl|\sum_ic_ie^{-\overline{w_i}u}\bigr|^2du$.",
 r"Expand the square and integrate $\int_0^\infty e^{-(w_j+\overline{w_i})u}du=1/(w_j+\overline{w_i})$.")
add(LP+'logDeriv_phi',r"The explicit formula for $\varphi'/\varphi$ in the convergent region, with $\varphi(s)=\Lambda(2s-1)/\Lambda(2s)$: for $\operatorname{Re}s>1$, $\frac{\varphi'}\varphi(s)=\psi(s-\tfrac12)-\psi(s)-2\bigl(\sum\Lambda(n)n^{1-2s}-\sum\Lambda(n)n^{-2s}\bigr)$. The archimedean part is $\psi(s-\frac12)-\psi(s)$; the $\log\pi$ terms cancel. Not proved on the line $\operatorname{Re}s=\tfrac12$.",
 r"Logarithmic derivative of $\Lambda=\Gamma_{\mathbb R}\zeta$ at $2s-1$ and $2s$, with the Dirichlet series of $\zeta'/\zeta$.")
add(LP+'logDeriv_phi_hasSum',r"The same as a convergent series: for $\operatorname{Re}s>1$, $\sum_n\Lambda(n)(n-1)n^{-2s}$ has sum $\bigl(\psi(s-\tfrac12)-\psi(s)-\varphi'/\varphi(s)\bigr)/2$.",
 r"\texttt{logDeriv\_phi} and the summability of the von Mangoldt series.")
add(LP+'digamma_duplication',r"Legendre duplication for the digamma function: $\psi(2z)=\tfrac12\psi(z)+\tfrac12\psi(z+\tfrac12)+\log2$ for $\operatorname{Re}z>0$.",
 r"Logarithmic derivative of the Gamma duplication formula, for $\operatorname{Re}z>0$.")
add(LP+'arch_split',r"The archimedean part of $-\varphi'/\varphi$ on the unitary line is the even Weil kernel plus the odd one plus $2\log2$: $2\operatorname{Re}\psi(\tfrac12+ir)-2\log\pi=k_{\rm even}(r)+k_{\rm odd}(r)+2\log 2$, where $k_{\rm even}=$ \texttt{archKernel} (for $\Gamma_{\mathbb R}(\frac12+it)$) and $k_{\rm odd}(\tau)=\operatorname{Re}\psi(\tfrac34+i\tau/2)-\log\pi$ (for $\Gamma_{\mathbb R}(\frac32+it)$). The scattering phase sees both parities.",
 r"\texttt{digamma\_duplication} at $z=\frac14+ir/2$.")
