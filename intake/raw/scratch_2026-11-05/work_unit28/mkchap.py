import json,re,sys
sys.path.insert(0,'.')
from stmts import S
H='RH.BandHM.'; A='RH.ArchEnclosure.'
K={
H+'hM_of_minorant':r"Unfold \texttt{HM}; the continuity of $m-\mu=k-2D_{x_0}-\mu$ follows from $D_{x_0}=\frac{\log2}{\sqrt2}\cos(\tau\log2)$ (\texttt{dirichletKernel\_x0}) and the assumed continuity of $k$. Then \texttt{sum\_blockF\_mono} gives $c^\top M_\ell c\le c^\top Mc$, and the hypothesis supplies $\lambda\,c^\top Gc\le c^\top M_\ell c$. The continuity of $k$ is a \emph{hypothesis} of the statement (it is supplied by \texttt{continuous\_archKernel}, unit 28, but not wired into this node); the digamma enters only through the pointwise bound $\ell\le m-\mu$, never through an integral of $k$.",
H+'sum_blockF_eq':r"Expand $\sum_{j,k}c_jc_k\,\mathrm{blockF}_{jk}$ into its three summands; $\sum_jc_jM_{0,j}=\int p\cosh\frac w2$, $\sum_{j,k}c_jc_kG_{jk}=\int p^2$ and $\sum_jc_j\hat c_j(\tau)=\hat p(\tau)$ by linearity of the integral, and the double sum against $f$ collapses to $\int\hat p^2f$ (all integrands are continuous, so integrable on the compact sets).",
H+'sum_blockF_mono':r"By \texttt{sum\_blockF\_eq} the two forms differ only in $\frac1\pi\int_{(0,T]}\hat p(\tau)^2\,(\cdot)\,d\tau$, and $\hat p^2\ge0$ with $\ell\le f$ pointwise.",
H+'ldl_psd':r"Swap the order of summation: $\sum_{i,j}c_ic_j\sum_kD_kL_{ik}L_{jk}=\sum_kD_k\bigl(\sum_ic_iL_{ik}\bigr)^2\ge0$.",
H+'combMass_x0':r"$\lfloor2.99\rfloor=2$, so the sum runs over $n\in\{0,1,2\}$ and only $n=2$ has $2\le n$; $\Lambda(2)=\log2$ and $2^{-1/2}=1/\sqrt2$.",
H+'dirichletKernel_x0':r"The same: only $n=2$ contributes, $\Lambda(2)\,2^{-1/2}\cos(\tau\log2)$.",
A+'continuous_archKernel':r"Mathlib's digamma is continuous on $\operatorname{Re}z>0$; restrict to the line $\operatorname{Re}z=\tfrac14$, take the real part and subtract the constant $\log\pi$. Copied from the intake \texttt{Counting.lean}; the thesis name is \texttt{archKernel\_continuous}.",
A+'tail_enclosure':r"Termwise, $1-x+x^2-x^3\le\frac1{1+x}\le1-x+x^2-x^3+x^4$ ($x=v/A^2$ resp.\ $u/A^2$) bounds $e_n$ by $(u-v)A^{-3}-(u^2-v^2)A^{-5}+(u^3-v^3)A^{-7}\pm\{v^4,u^4\}A^{-9}$. The sums $\sum_{n\ge N}A_n^{-k}$ are enclosed by the exactly telescoping Gosper family $\rho_m(A)=1/((A-m)\cdots(A+m))$, $2m\rho_m(5+s)=Q_m(s)-Q_m(s+1)$, via seven rational inequalities, each closed by \texttt{field\_simp; ring\_nf; positivity} on non-negative shifted numerators.",
A+'archKernel_enclosure_aux':r"The sealed series \texttt{hasSum\_termK} gives $k(45)-k(\tau)=\sum_ne_n(\tau)$; split at $N$ into the exact head and the tail, and apply \texttt{tail\_enclosure} with $u=(45/2)^2$, $v=(\tau/2)^2$.",
A+'archKernel_enclosure':r"The cut $N=1000$ of \texttt{archKernel\_enclosure\_aux}; the width is bounded by $\frac{5Q_3}6(u+u^2)+\frac{14Q_4}8u^3+\frac{Q_4}4u^4\le2.5\cdot10^{-13}$ at $s_0=1000-\tfrac{19}4$ (evaluated by \texttt{norm\_num}).",
A+'continuous_lowerK':r"Finite sum of continuous terms (the head) minus a polynomial in $v=(\tau/2)^2$.",
A+'continuous_upperK':r"As \texttt{continuous\_lowerK}, with \texttt{tailLo} in place of \texttt{tailHi}.",
A+'archKernel_mono':r"Each Lorentzian term $A/(A^2+(\tau/2)^2)$ of $k(\tau)-k(0)=\sum_n\mathrm{termK}_n$ is increasing in $\tau\ge0$ (\texttt{termK\_mono}); sum with the sealed \texttt{hasSum\_termK} and compare.",
A+'Band.ell_enclosure':r"$m-\mu=(k(\tau)-k(45))+2S(1-\cos(\tau\log2))$ (\texttt{mMinusMu\_eq}, from \texttt{combMass\_x0} and \texttt{dirichletKernel\_x0}); add the enclosure \texttt{archKernel\_enclosure} to the cosine term.",
A+'Band.hle_band':r"The first inequality of \texttt{ell\_enclosure} on $(0,45]\subset[0,45]$.",
A+'Band.continuous_ell':r"$\ell$ is \texttt{lowerK} plus a continuous function of $\tau$.",
A+'Exact.table_check':r"A computation: by \texttt{decide +kernel} the kernel evaluates $\mathrm{lowerQ}(i)$, $\mathrm{upperQ}(i)$ (rational sums of 1000 terms) at $i=0,\dots,45$ and compares them with the table. Not \texttt{native\_decide}; the table is data produced by \texttt{gen\_table.py} (receipt \texttt{compute/receipts/2026-11-02\_arch\_enclosure}).",
A+'step_enclosure':r"The rational \texttt{lowerQ}, \texttt{upperQ} equal \texttt{lowerK}, \texttt{upperK} at integer arguments (cast lemmas); \texttt{table\_check} compares them with the table; $k$ is increasing (\texttt{archKernel\_mono}) so the values at $i$ and $i+1$ enclose $k$ on $[i,i+1]$.",
}
C=json.load(open('/Users/tomblackburn/Developer/rh-lean/scripts/pipeline/units/unit28.json'))
labels=[re.search(r'@\[blueprint "([^"]+)"',open('/Users/tomblackburn/Developer/rh-lean/Theorems/Thm_'+n['rh'].replace('.','_')+'.lean',encoding='utf-8').read()).group(1) for n in C['nodes']]
assert set(S)=={n['rh'] for n in C['nodes']}==set(K), (set(S)^set(K))
intro={
'BandHM':(r"Part 1: the band base's $h_M$ (intake/raw/plans\_2026-11-02/band\_hM, \texttt{BandHM.lean}, namespace \texttt{RH.BandHM}). $h_M$ is the $45\times45$ matrix inequality $\lambda\,G\le M$ at $x_0=2.99$, $T_0=45$, $\lambda=2.437\cdot10^{-8}$. The pencil is the quadratic form of the even polynomial $p=\sum c_jw^{2j}$; any continuous pointwise minorant $\ell\le m-\mu$ of the multiplier suffices, so the digamma enters through one-sided function bounds only. At $x_0=2.99$ the comb is the single prime $2$. $h_M$ itself is \emph{not} proved here: it needs the piecewise-polynomial minorant, about $1035$ exact pencil entries and the $45\times45$ rational $LDL^\top$ (the receipt \texttt{compute/receipts/2026-11-02\_band\_hM} gives the margin $\lambda_{\min}=2.486863\cdot10^{-8}$ against $\lambda=2.437\cdot10^{-8}$, slack $4.99\cdot10^{-10}$, double precision)."),
'ArchEnclosure':(r"Part 2: the certified enclosure of the archimedean kernel (intake/raw/plans\_2026-11-02/arch\_enclosure, \texttt{ArchEnclosure.lean}, namespace \texttt{RH.ArchEnclosure}, sub-namespaces \texttt{Band}, \texttt{Exact}). $k(\tau)-k(45)$ on $[0,45]$ is enclosed by two explicit continuous functions of width at most $2.5\cdot10^{-13}$ (the numerical worst case, at $\tau=0$, is $2.23\cdot10^{-13}$; receipt \texttt{compute/receipts/2026-11-02\_arch\_enclosure}), which gives the continuous minorant $\ell$ and the hypotheses \texttt{h$\ell$}, \texttt{hle} of \texttt{BandHM.hM\_of\_minorant}; $k$ is increasing, and the same enclosure in exact rational arithmetic is checked at the 46 integer nodes in the kernel. The minorant $\ell$ contains a $1000$-term sum of Lorentzians; it is not a piecewise polynomial and the pencil entries $\frac1\pi\int\hat c_j\hat c_k\ell$ are not computed."),
}
TITLE={'BandHM':r"The band base $h_M$: the reduction",'ArchEnclosure':r"The certified enclosure of the archimedean kernel"}
out=[r"\chapter{Unit 28: the band base $h_M$ reduction and the certified archimedean-kernel enclosure (2026-11-02)}",
r"From intake/raw/plans\_2026-11-02/band\_hM and arch\_enclosure (unit 28; Tom: ``I think we should move to importing and sealing''). Two modules, 18 proved nodes, all with only the three standard axioms. They do not close the root and they do not close $h_M$: they prove the reduction of $h_M$ to a pointwise minorant of $m-\mu$ and a certified enclosure of $k$ that supplies the minorant's continuity and one-sided bound. The two modules share one frozen copy of $x_0,T_0,\mathrm{dirichletKernel},\mathrm{collapsedMultiplier},\mathrm{combMass},\mathrm{farFloor}$ (\texttt{Def\_RH\_BandHM}).",""]
bymod={}
for n in C['nodes']: bymod.setdefault(n['module'].split('.')[-1],[]).append(n['rh'])
for m,ns in bymod.items():
    out+=[r"\section*{"+TITLE[m]+"}",intro[m].split(': ',1)[1].split('. ',1)[1],""]
    for rh in ns:
        lab=labels[[n['rh'] for n in C['nodes']].index(rh)]
        out+=[r"\inputleannode{"+lab+"}",r"\begin{quote}",r"\textbf{In words.} "+S[rh],r"\par \textbf{Sketch.} "+K[rh],r"\end{quote}",""]
open('/Users/tomblackburn/Developer/rh-lean/blueprint/src/chapters/c29_unit28_band_enclosure.tex','w').write('\n'.join(out))
print('chapter written',len(labels))
