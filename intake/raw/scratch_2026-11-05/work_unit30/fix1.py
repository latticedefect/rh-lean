t=open('stmts.py').read()
R=[
(r'''r"Mathlib's regularised $\Lambda_0$ plus the explicit transforms of the two subtracted terms (\texttt{hasMellin\_corr}) on the strip, using the identity on $x\neq1$.")''',
 r'''r"Mathlib's strong FE-pair modification $f_{\rm modif}$ (the regularised $\Lambda_0$), the Mellin transform of the correction term on the strip (\texttt{hasMellin\_corr}), and the equality $f_{\rm modif}-{\rm corr}=f-f_0-\epsilon x^{-k}g_0$ off $x=1$.")'''),
(r'''r"Unfold the two definitions and use $e^{-x}\cdot e^x u^{-1}=u^{-1}$, $\exp(-x/2)$ bookkeeping, by \texttt{ring}.")''',
 r'''r"Unfold both sides, use $(e^{-x}u)^{-1}=e^xu^{-1}$ and $e^{-x/2}e^x=e^{x/2}$, and close by \texttt{ring}.")'''),
(r'''r"$S^2=-1$ and $S\ne\pm1$.")''',r'''r"$S^4=(S^2)^2=1$ and $S^2=-1\neq1$, by Mathlib's \texttt{orderOf\_eq\_prime\_pow}.")'''),
(r'''r"$(ST)^3=-1$ and $(ST)^2,(ST)^3\ne1$.")''',r'''r"$(ST)^6=((ST)^3)^2=1$, and neither $(ST)^3=-1$ nor $(ST)^2$ is $1$ (\texttt{orderOf\_eq\_of\_pow\_and\_pow\_div\_prime} for the primes $2,3$).")'''),
(r'''r"Mathlib's formula for the distance between points of the imaginary axis, $d=|\log(y'/y)|$.")''',r'''r"Mathlib's distance between two points of one vertical line, $|\log(y'/y)|$, with $\log(e^xy/y)=x$.")'''),
(r'''r"$S\cdot z=-1/z$ and $-1/(ie^v)=ie^{-v}$.")''',r'''r"Mathlib's \texttt{modular\_S\_smul}: $S\cdot z=-z^{-1}$, and $-1/(ie^v)=ie^{-v}$.")'''),
(r'''r"$P=\mathrm{groundZ}-2^{1/4}/2$ and $\mathrm{groundZ}=\tfrac{2^{1/4}}2\vartheta(u^2)$ is Fricke-even by the theta functional equation; the defect $\tfrac{2^{1/4}}2(1-u^{-1})$ of $P$ is removed by the pole term.")''',
 r'''r"$P=\mathrm{groundZ}-2^{1/4}/2$ with $\mathrm{groundZ}=\tfrac{2^{1/4}}2\vartheta(u^2)$ Fricke-even by the theta functional equation (\texttt{evenKernel\_inv\_of\_S}); then $RP_{\rm reg}=P_{\rm reg}$ by \texttt{field\_simp} and \texttt{nlinarith}.")'''),
(r'''r"Differentiate $\Gamma_{\mathbb R}$ (\texttt{hasDerivAt\_Gamma\_R}); on the line $\operatorname{Re}\psi(\frac14+it/2)-\log\pi$ appears twice and the imaginary parts cancel (\texttt{lg\_add\_critical}).")''',
 r'''r"Differentiate $\Gamma_{\mathbb R}$ via the digamma function: its log-derivative is $-\tfrac12\log\pi+\tfrac12\psi(s/2)$; on the line the sum of the terms for $s$ and $1-s$ is the real number $k(t)$ (\texttt{lg\_add\_critical}).")'''),
(r'''r"$\Gamma_{\mathbb R}(1-s)=\overline{\Gamma_{\mathbb R}(s)}$ on $\operatorname{Re}s=\tfrac12$.")''',r'''r"$|\Gamma_{\mathbb R}(1-s)|=|\Gamma_{\mathbb R}(s)|$ on $\operatorname{Re}s=\tfrac12$ (conjugate Gamma arguments).")'''),
(r'''r"$\langle Bk_i,k_j\rangle=-\overline{w_i}/(w_j+\overline{w_i})$; add the conjugate pair and use $\overline{w_i}+w_j=(w_j+\overline{w_i})$ to collapse the double sum to $-|\sum c_i|^2$.")''',
 r'''r"With $\langle Bk_i,k_j\rangle=-\overline{w_i}\,\mathrm{kpair}_{ij}$: add the complex conjugate of $\langle Bf,f\rangle$ and use $(w_j+\overline{w_i})\,\mathrm{kpair}_{ij}=1$, so the double sum collapses to $-|\sum c_i|^2$.")'''),
(r'''r"The energy is $\frac1{2\operatorname{Re}w_0}+\frac1{2\operatorname{Re}w_1}-2\operatorname{Re}\frac1{w_1+\overline{w_0}}$; positivity is the strict Cauchy--Schwarz inequality for distinct kernels.")''',
 r'''r"The energy is $\frac1{2\operatorname{Re}w_0}+\frac1{2\operatorname{Re}w_1}-2\operatorname{Re}\frac1{w_1+\overline{w_0}}$; positivity is an explicit real inequality, strict when $w_0\neq w_1$ (\texttt{nlinarith}).")'''),
(r'''r"Logarithmic derivative of the Gamma duplication formula.")''',r'''r"Logarithmic derivative of the Gamma duplication formula, for $\operatorname{Re}z>0$.")'''),
]
for a,b in R:
    assert t.count(a)==1,a[:70]
    t=t.replace(a,b)
open('stmts.py','w').write(t)
print('ok')
