import json,re,sys
sys.path.insert(0,'.')
from stmts import S
G='RH.GhostDigamma.'; L='RH.Thesis.LevyEnergy.'; A='RH.Plans.DigammaFix.ArchLogSharp.'; D='RH.Plans.DigammaFix.DigammaQuarter.'; B='RH.Plans.DigammaFix.BalanceResidue.'
K={
G+'negExists_level':r"The bump $u$ is a window of every level $\ge3$ (support $[-\tfrac12,\tfrac12]\subset[-\tfrac{\log y}2,\tfrac{\log y}2]$ since $\log3>1$), so \texttt{Aq\_bump\_le} gives $A_q(n,u)\le-0.0575<0$ for $n\ge2$. Only the non-circular half of \texttt{ghost\_approx}: the circular half $\mathrm{PF}_q=\mathrm{WidenCore}$ is untouched.",
G+'Aq_bump_le':r"The prime term is $\ge0$ because $u\ge0$, so only the arch term is bounded: \texttt{archBilin\_bump\_le} with $\int u^2\ge\tfrac9{16}$ and $\int u'^2\le16$ gives $-0.62\cdot\tfrac9{16}+0.0182\cdot16=-0.05755<0$. The estimate holds at every cut $x$, with little slack (the true value is about $-0.15$).",
G+'archKernel_le_quad':r"A Jensen-type bound: $k(\tau)=k(0)+\sum_n\mathrm{termK}_n(\tau)$ is concave in $s=(\tau/2)^2$; each Lorentzian term lies below its tangent at $s_0=7$, the first eight terms are kept exactly, the tail is telescoped, and $k(0)\le-5.3175$ closes it. It replaces the sealed bound $k\le k(0)+\tfrac{2\pi^2}3|\tau|$, which was too weak.",
G+'archKernel_zero_le':r"By the sealed series $k(0)+\log\pi+\gamma=\sum_nt_0(n)$ with every $t_0(n)\le0$, cut at 31 terms; Mathlib's $\gamma>H_{31}-\log32$, $\log\pi>1.13$ and $\log2<0.6931471808$.",
G+'moment2_window':r"Plancherel for the derivative: $\tau\hat g(\tau)$ is, up to normalisation, the Fourier transform of $g'$ (Mathlib's \texttt{Real.fourier\_deriv} and the Schwartz-space Plancherel). The sealed \texttt{plancherel\_window} is the $\tau^0$ case.",
G+'nine_sixteenths_le_integral_bump_sq':r"$u^2\ge1$ on $[-\tfrac14,\tfrac14]$ (width $\tfrac12$) and $u^2\ge\tfrac14$ on $[-\tfrac38,\tfrac38]$ (width $\tfrac34$), so $\int u^2\ge\tfrac14\cdot\tfrac34+\tfrac34\cdot\tfrac12=\tfrac9{16}$.",
G+'integral_bump_deriv_sq_le':r"On $w>0$, $-8\le u'\le0$, so $u'^2\le-8u'$; $\int_{(0,\infty)}u'=-1$ (as $u(0)=1$ and $u=0$ beyond $\tfrac12$), so the half-line integral is $\le8$, and evenness doubles it to $16$.",
G+'deriv_smoothTransition_le_two':r"From the explicit derivative: $S'\le1/(1-2x(1-x))\le2$, using $\cosh d\ge1+d^2/2$.",
G+'archBilin_bump_le':r"The sealed Plancherel and integrability facts, the second moment (\texttt{moment2\_window}) and the quadratic bound \texttt{archKernel\_le\_quad}, integrated against $\hat u^2\ge0$ on $(0,\infty)$.",
L+'autocorr_eq_spectral_real':r"Mathlib's Schwartz Plancherel $\langle\hat f,\hat h\rangle=\langle f,h\rangle$ applied to $g$ and its translate $g(\cdot+u)$, with the sealed \texttt{fourier\_window}.",
L+'sq_sub_autocorr_nonneg':r"$\|g\|^2-A_g(u)=\tfrac12\|g(\cdot+u)-g\|^2\ge0$.",
L+'termK_eq_integral':r"$\int_0^\infty e^{-bu}\,du=1/b$ and $\int_0^\infty e^{-bu}\cos(\tau u)\,du=b/(b^2+\tau^2)$ with $b=2n+\tfrac12$.",
L+'pairing_term':r"Insert \texttt{termK\_eq\_integral}, swap the two integrals (Fubini, using the sealed integrability of $\hat g^2$), and use Wiener--Khinchin at the shift $u$.",
L+'arch_eq_levy':r"The sealed series $k(\tau)=k(0)+\sum_n\mathrm{termK}_n(\tau)$ is summed against $\hat g^2$ term by term; each pairing is a Levy term (\texttt{pairing\_term}) and Plancherel gives the $k(0)\|g\|^2$ part. Every Levy term is $\ge0$.",
L+'arch_ge_k0':r"The jump energy $E(g)=\sum_n\mathrm{levyTerm}_n(g)$ is a sum of nonnegative terms.",
L+'weilForm_eq_ground_state':r"Unfold \texttt{weilForm}, replace the arch term by \texttt{arch\_eq\_levy}, and rewrite the prime comb as $2S_x\|g\|^2-C_x(g)$ (pure algebra).",
A+'tailB_le':r"$\frac2{(m-\frac14)^2+y^2}\le4\bigl(\frac1{m+y-\frac34}-\frac1{m+y+\frac14}\bigr)$ because $(a+y)^2\le2(a^2+y^2)$; the right side telescopes.",
A+'abs_archKernel_sub_log_le':r"Stirling comparison of $\operatorname{Re}\psi(\tfrac14+iy)$ with $\log y$ through the series for $\operatorname{Re}\psi$, with the tail rate \texttt{tailB\_le}, at $y=\tau/2$.",
A+'archKernel_ge_log_sharp':r"The lower half of \texttt{abs\_archKernel\_sub\_log\_le}. It replaces the old bound $-5.39+\tfrac12\log(\tau/2)$, which lost a factor $2$ in the exponent, for $\tau\ge3$.",
A+'archKernel_le_log_sharp':r"The upper half of \texttt{abs\_archKernel\_sub\_log\_le}.",
A+'uv_dominance_sharp':r"$\tau\ge2\pi e^{1+2S}\ge17$ gives $\log\frac\tau{2\pi}\ge1+2S$ and $17/\tau\le1$, so \texttt{archKernel\_ge\_log\_sharp} yields $k(\tau)\ge2S\ge2P$. The old cut was $2e^{10.78+4S}$.",
A+'archKernel_nonneg_of_ge':r"The case $S=P=0$ of \texttt{uv\_dominance\_sharp}.",
D+'digamma_one_quarter':r"Take $\operatorname{logDeriv}$ of the duplication formula $\Gamma(s)\Gamma(s+\tfrac12)=\Gamma(2s)2^{1-2s}\sqrt\pi$ and of the reflection formula $\Gamma(z)\Gamma(1-z)=\pi/\sin\pi z$, both at $\tfrac14$, and use Mathlib's $\psi(\tfrac12)$.",
D+'digamma_one_quarter_re':r"The real part of \texttt{digamma\_one\_quarter}.",
D+'digamma_one_quarter_sub_three_quarters':r"The reflection step: $\psi(1-z)-\psi(z)=\pi\cot\pi z$ at $z=\tfrac14$.",
D+'digamma_one_quarter_add_three_quarters':r"The duplication step at $s=\tfrac14$.",
D+'archKernel_zero_closed':r"$k(0)=\operatorname{Re}\psi(\tfrac14)-\log\pi$ and \texttt{digamma\_one\_quarter\_re}.",
D+'archKernel_zero_add_gamma':r"Rearrange \texttt{archKernel\_zero\_closed}.",
D+'hasSum_t0_closed':r"The sealed \texttt{hasSum\_t0} says the series sums to $k(0)+\log\pi+\gamma$; rewrite with \texttt{archKernel\_zero\_add\_gamma}.",
D+'tsum_t0':r"The sum of the \texttt{HasSum} of \texttt{hasSum\_t0\_closed}.",
D+'archKernel_zero_gt_sharp':r"The closed form with $\gamma<0.5851$ (from $H_{64}-\log64$), $\log\pi<1.1448$, $\log2<0.6931471808$, $\pi<3.1416$. The gain over $-5.39$ is only $0.009$: Mathlib's constants, not the digamma, limit it.",
D+'archKernel_zero_lt_sharp':r"The closed form with $\gamma>0.5615$, $\log\pi>1.13$, $\log2>0.6931471803$, $\pi>3.1415$.",
B+'euler_gt_harmonic_31':r"Mathlib's increasing sequence $H_n-\log(n+1)<\gamma$ at $n=31$, with $32=2^5$.",
B+'euler_gt':r"\texttt{euler\_gt\_harmonic\_31} with $H_{31}=290774257297357/72201776446800$ evaluated by \texttt{norm\_num} and $\log2<0.6931471808$.",
B+'log_pi_lt':r"$\pi<e^{1.1448}$ from $e>2.7182818283$ and the order-4 Taylor bound on $e^{0.1448}$.",
B+'balance_constant':r"Pure algebra with $\log(4\pi)=2\log2+\log\pi$.",
B+'balance_residue_gt':r"$\gamma>0.5615$ and $\log\pi<1.1448$ give $2+\gamma-2\log2-\log\pi>0.03$.",
B+'balance_residue_pos':r"Weakening of \texttt{balance\_residue\_gt}. The margin is a harmonic-number fact: Mathlib's $\gamma>\tfrac12$ is too weak (the gap is $\log4\pi-2\approx0.53$ against $\gamma\approx0.5772$).",
}
C=json.load(open('/Users/tomblackburn/Developer/rh-lean/scripts/pipeline/units/unit27.json'))
labels=json.load(open('labels.json'))
assert set(S)=={n['rh'] for n in C['nodes']}==set(K), (set(S)^set(K))
intro={
'GhostDigamma':(r"Part 1: the ghost door. The digamma estimate behind \texttt{negExists\_level} (intake/raw/plans\_2026-11-02/ghost\_digamma, \texttt{GhostDigamma.lean}): a smooth even bump window $u(w)=S(4(\tfrac12-w))S(4(\tfrac12+w))$, the sharpened upper bound $k(\tau)\le-0.62+0.0182\tau^2$, $k(0)\le-5.3175$ and the second Plancherel moment together give $A_q(x,u)\le-0.0575$ at every cut. This is the non-circular half of \texttt{ghost\_approx}; the circular half is untouched."),
'LevyEnergy':(r"Part 2: the L\'evy tower. The archimedean term is a L\'evy jump energy (digamma\_fix/\texttt{LevyEnergy.lean}, the port of the thesis file): $\frac1\pi\int_0^\infty\hat g^2k\,d\tau=k(0)\|g\|^2+E(g)$, every term $\ge0$, and the Weil form takes the ground-state form $W_x(g)=2M_0^2+E(g)+C_x(g)+(k(0)-2S_x)\|g\|^2$."),
'ArchLogSharp':(r"Part 3: the sharp logarithm. The archimedean kernel grows with coefficient $1$ and an explicit rate, $|k(\tau)-\log\frac\tau{2\pi}|\le17/\tau$ for $\tau\ge3$ (digamma\_fix/\texttt{ArchLogSharp.lean}); the sharp UV-dominance cut is $2\pi e^{1+2S}$ in place of $2e^{10.78+4S}$."),
'DigammaQuarter':(r"Part 4: Gauss $\psi(\tfrac14)$ (digamma\_fix/\texttt{DigammaQuarter.lean}). $\psi(\tfrac14)=-\gamma-\frac\pi2-3\log2$, hence $k(0)=-\gamma-\frac\pi2-3\log2-\log\pi\approx-5.3722$ exactly, and the series $\sum t_0(n)=-\frac\pi2-3\log2$."),
'BalanceResidue':(r"Part 5: the $\gamma$-margin (digamma\_fix/\texttt{BalanceResidue.lean}). RH is ``barely true'': $2+\gamma$ and $\log4\pi$ agree to $0.046$, and the margin $2+\gamma-\log4\pi>0$ is a harmonic-number inequality ($\gamma>H_{31}-\log32$)."),
}
TITLE={'GhostDigamma':'The ghost door','LevyEnergy':r"The L\'evy tower",'ArchLogSharp':'The sharp logarithm','DigammaQuarter':r"Gauss $\psi(\tfrac14)$",'BalanceResidue':r"The $\gamma$-margin"}
out=[r"\chapter{Unit 27: the digamma work --- the ghost door, the L\'evy tower, the sharp log, Gauss $\psi(\tfrac14)$, the $\gamma$-margin (2026-11-02)}",
r"From intake/raw/plans\_2026-11-02/ghost\_digamma and digamma\_fix (unit 27; Tom: ``seems like we forgot alot of stuff'', ``yeah you got to add it all if it can help''). Five modules, 38 proved nodes, all with only the three standard axioms. None of them closes the root: they sharpen the archimedean kernel $k(\tau)=\operatorname{Re}\psi(\tfrac14+\tfrac{i\tau}2)-\log\pi$ and give the ghost door its negative vector.",""]
bymod={}
for n in C['nodes']: bymod.setdefault(n['module'].split('.')[-1],[]).append(n['rh'])
for m,ns in bymod.items():
    out+=[r"\section*{"+TITLE[m]+"}",intro[m].split(': ',1)[1].split('. ',1)[1],""]
    for rh in ns:
        lab=labels[[n['rh'] for n in C['nodes']].index(rh)]
        out+=[r"\inputleannode{"+lab+"}",r"\begin{quote}",r"\textbf{In words.} "+S[rh],r"\par \textbf{Sketch.} "+K[rh],r"\end{quote}",""]
open('/Users/tomblackburn/Developer/rh-lean/blueprint/src/chapters/c28_unit27_digamma.tex','w').write('\n'.join(out))
