import json,re,sys
sys.path.insert(0,'.')
from stmts import S,K
REPO='/Users/tomblackburn/Developer/rh-lean'
C=json.load(open(REPO+'/scripts/pipeline/units/unit32.json'))
labels={n['rh']:re.search(r'@\[blueprint "([^"]+)"',open(REPO+'/Theorems/Thm_'+n['rh'].replace('.','_')+'.lean',encoding='utf-8').read()).group(1) for n in C['nodes']}
assert set(S)==set(K)==set(labels)
P='RH.Hardy.'
SEC=[
(r"The cusp: $\Theta_4$ and its derivatives vanish",r"$\Theta_4(\sigma)=\theta_2(\tfrac12,\sigma)$; by the flip it is $\sigma^{-1/2}e^{-\pi/(4\sigma)}$ times a bounded series near $0$, and Cauchy estimates carry the decay to every derivative inside the sector $\|\sigma\|\le2\operatorname{Im}\sigma$.",
 'theta4_flip norm_theta_tail_le theta4_tendsto_zero theta_shift_half theta4_eq_packet_at_cusp norm_theta4_le iteratedDeriv_theta4_tendsto_zero norm_iteratedDeriv_theta4_sector_le iteratedDeriv_theta4_edge norm_iteratedDeriv_theta4_sector_le_nat iteratedDeriv_theta_zero_eq'),
(r"P\'olya's kernel off the real line",r"$\Phi_{\mathbb C}(w)=-e^{9w/2}\theta''(0,ie^{2w})+\tfrac{3i}2e^{5w/2}\theta'(0,ie^{2w})$ (definitions frozen in \texttt{Def\_RH\_Hardy}) is the frozen $\Phi$ on $\mathbb R$, holomorphic and even on $|\operatorname{Im}w|<\pi/4$, and every derivative vanishes at the edge point $i\pi/4$, where $1+ie^{2w}$ enters the cusp.",
 'iteratedDeriv_jacobiTheta2_zero PhiC_ofReal PhiC_eq_Phi sigma_sector edge_sigma_eq norm_PhiC_near_edge differentiableOn_PhiC iteratedDeriv_PhiC_edge im_I_mul_cexp_two isOpen_PhiStrip PhiStrip_sub analyticOnNhd_PhiC differentiableAt_PhiC PhiC_neg'),
(r"The Fourier side: contour shift and inversion",r"$\Phi$ decays on closed substrips; the repo's sealed \texttt{vertical\_line\_shift}, rotated by $i$, moves its Fourier integral between horizontal lines; Mathlib's Fourier inversion and differentiation under the integral give $\Phi^{(m)}(w)=\int(2\pi i\xi)^me^{2\pi i\xi w}\hat\Phi(\xi)\,d\xi$.",
 'norm_iteratedDeriv_theta_zero_le PhiC_decay horizontal_line_shift exp_neg_abs_le tendsto_inv_one_add_sq_atTop tendsto_inv_one_add_sq_atBot fourier_PhiC_shift PhiC_line_bound continuous_PhiC_line integrable_PhiC_line norm_fourier_le_integral_norm norm_fourier_PhiC_le PhiC_I_mul_eq integrable_pow_abs_mul_exp_neg continuous_PhiHat PhiC_eq_integral norm_moment_integrand_le iteratedDeriv_PhiC_eq_integral'),
(r"$\hat\Phi$ is $\Xi$, and the sign argument",r"$\hat\Phi(\xi)=\tfrac12\Xi(2\pi\xi)$ through \texttt{H\_zero\_vendored}. If $\Xi$ kept one sign beyond $T$, the even moments against $e^{-2\pi\xi y}$ would stay above a fixed $D>0$ as $y\to\pi/4^-$, while they are $\pm\Phi^{(2n)}(iy)\to0$.",
 'PhiHat_eq_xiLine PhiHat_eq_Bx continuous_Bx Bx_neg integrable_moment moment_real not_eventually_signed hardy_xiLine hardy_zeta'),
]
allsec=[P+x for _,_,ns in SEC for x in ns.split()]
assert sorted(allsec)==sorted(labels), (set(labels)-set(allsec), set(allsec)-set(labels))
out=[r"\chapter{Unit 32: Hardy's theorem, infinitely many zeros on the critical line (2026-11-05)}",
r"From intake/raw/plans\_2026-11-05/hardy, \texttt{Hardy.lean}, namespace \texttt{RH.Hardy} (unit 32; Tom: ``Yes, set it up'', ``Merged, run unit 31'', ``Stack on intake/hardy''). Hardy (1914) by Titchmarsh's route through P\'olya's kernel. One file vendored, 52 proved nodes, all with only the three standard axioms. It does not close the root: it puts infinitely many zeros on the line, not all of them.",""]
for title,intro,ns in SEC:
    out+=[r"\section*{"+title+"}",intro,""]
    for x in ns.split():
        rh=P+x
        out+=[r"\inputleannode{"+labels[rh]+"}",r"\begin{quote}",r"\textbf{In words.} "+S[rh],r"\par \textbf{Sketch.} "+K[rh],r"\end{quote}",""]
open(REPO+'/blueprint/src/chapters/c34_unit32_hardy.tex','w').write('\n'.join(out))
print('chapter written',len(labels))
