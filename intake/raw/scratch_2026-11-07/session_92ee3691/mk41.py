import sys
H="rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH)"
P="zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2)"
W="widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n)"
C="rh_of_cascadeBridge (a cascade bridge implies RH; ShedIsWeil is its weaker existential form)"
S="rh_of_shedIsWeil (ShedIsWeil implies RH)"
m={}
def a(k,v): m[k]=v
a("Part A-C: order-n elliptic term of Selberg trace formula for Delta(2,3,n) tends to log n/pi + Re psi(1/2+ir)-part (ellipticKernel_limit)", H+" — the limit of the order-n elliptic term of the trace formula for the (2,3,n) triangle group, the geometric-side limit input to the Horn limit")
a("Parts 1-5: triKernel - pslKernel exact; integrated limit of (2,3,n) geometric side vs PSL2(Z) cusp (copy of TriangleGeometric)", H+" — the exact difference of the triangle-group and PSL2(Z) kernels and the integrated limit of the (2,3,n) geometric side against the PSL2(Z) cusp, the geometric-side limit input to the Horn limit")
a("Part 6: nhKernel p q s for every triangle group; corners cancel in (p,q,n)-(p,q,inf); nh_geometric_limit", H+" — the non-hyperbolic kernel of every (p,q) triangle group, with the corner terms cancelling between (p,q,n) and (p,q,∞), giving the geometric-side limit input to the Horn limit")
a("Part 8: HyperbolicData/SpectralData/TraceFormula as named structures; conditional ladder identity and limit; what the hyperbolic difference must carry for zeta'/zeta(1+2ir)", H+" — the hyperbolic, spectral and trace-formula data as named structures, with the conditional ladder identity and limit, stating what the hyperbolic difference must carry for ζ′/ζ(1+2ir)")
a("Lambda'/Lambda, phi'/phi(1/2+ir) and the Gamma/zeta split of the continuous-spectrum density (cont_density_split)", H+" — the logarithmic derivatives of Λ and φ at 1/2+ir and the Gamma/zeta split of the continuous-spectrum density of PSL2(Z)")
a("Part 1: spectral triple of a compact orbifold (lam_j, D=sqrt Delta), trace H=sum H(r_j^2), positivity of the triple", H+" — the spectral triple of a compact orbifold, with trace of H as the sum of H(r_j²) over the eigenvalues and positivity of the triple")
a("Part 2: TraceData/trace formula as Props; exact ladder identity muN_eq; HornLimit <=> hyperbolic terms converge", H+" — the trace data and trace formula as hypotheses, the exact ladder identity, and the equivalence of HornLimit with convergence of the hyperbolic terms")
a("Part 3: GeomLimit (Prop) and regularised spectral limit reg_limit", H+" — the geometric limit hypothesis and the regularised spectral limit")
a("Part 4: continuous measure of PSL2(Z), Gamma-parts cancel, horn_regularised_zeta", H+" — the continuous measure of PSL2(Z), the cancellation of the Gamma parts, and the regularised zeta limit pairing")
a("Part 5: positivity: disc_nonneg, pileup_lower_bound, pileup_vacuous (log n pile-up absorbs the sign), HornPositivity <=> zeta form on Re=1", H+" — the positivity estimates, with the log n pile-up absorbing the sign, and the equivalence of HornPositivity with positivity of the zeta form on Re s = 1")
a("Part 6: the limit pairing against Weil's form (needs ZetaPartIsPrimeSum Prop)", H+" — the limit pairing expressed as the archimedean term minus the Lefschetz term of Weil's form, given that the zeta part is a prime sum")
a("RH from HornLimit, PositivityDescends, HornBridge (all universally quantified over adm Dn Dc); the three Props compose to PhotonFreePositivity (hb (hd hL))", H+" — the statement itself: the three hypotheses compose to photon-free positivity, which gives RH")
a("condition (3) of FRAMING C: CompanionUnitary (Q_p psd) implies RH/leaf/PFP; PFP+Ramanujan+WeilTriangle imply CompanionUnitary", P+" — window and pole-moment algebra for the companion-unitarity condition, which implies photon-free positivity and follows from photon-free positivity together with a Ramanujan bound and the Weil triangle inequality")
a("CompanionUnitary => PFP (take v=0: Q(u,0)=W(u))", P+" — companion unitarity implies photon-free positivity, by taking v = 0 so that Q(u,0) = W(u)")
a("CompanionUnitary => Ramanujan-type bound W_y(T_p v) <= 4p W_y(v) on photon-free windows", W+" — companion unitarity implies the Ramanujan-type bound W_y(T_p v) ≤ 4p W_y(v) on photon-free windows, the bound taken as input by the widening step")
a("PFP + RamanujanBound + WeilTriangle => CompanionUnitary", P+" — photon-free positivity together with the Ramanujan bound and the Weil triangle inequality implies companion unitarity")
a("Part 3 photon shedding on a Brandt-type Level: only the photon is hyperbolic, odd vectors vanish at fixed vertices, shed Hodge form <=0", C+" — photon shedding on a Brandt-type level: only the photon is hyperbolic, odd vectors vanish at fixed vertices, and the shed Hodge form is nonpositive")
a("Part 4: ShedIsWeil (open step) => PFP => RH; Door packaging", C+" — ShedIsWeil implies photon-free positivity and hence RH, and the packaging of the jitterbug, cusp and shed-ladder statements with ShedIsWeil into one structure that gives RH")
a("ShedIsWeil L => PhotonFreePositivity (shed Hodge form is -Lap<=0, so W=-Q>=0)", C+" — ShedIsWeil implies photon-free positivity, since the shed Hodge form is −Lap ≤ 0 so that W = −Q ≥ 0")
a("RH from ShedIsWeil L (open step: every photon-free window W_x(g) = -Q_k(D) for a shed vector D)", S+" — the statement itself: every photon-free window satisfies W_x(g) = −Q_k(D) for a shed vector D at some level, which gives RH")
a("RH from the packaged Door (jitterbug, cuspWick proofs + shed ladder per level + openStep)", "rh_of_door (the packaged Door structure implies RH; its ShedIsWeil field gives rh_of_shedIsWeil) — the statement itself: the jitterbug and cusp statements, the shed ladder on each level and the ShedIsWeil field together give RH")
a("window / integrability housekeeping","")
roles_exp=57
out=[];n=0;used=set();empty=0
lines=open('work_unit41/proofpath_pairs.tsv',encoding='utf-8').read().split('\n')
out.append("raw_route\traw_role\tclean")
for l in lines[1:]:
    if not l.strip(): continue
    f=l.split('\t'); n+=1
    c=m.get(f[1],""); 
    if f[1] in m: used.add(f[1])
    if not c: empty+=1
    out.append(f[0]+"\t"+f[1]+"\t"+c)
missing=set(m)-used
print(n,empty,missing)
open('dag/triage/proofpath_u41.tsv','w',encoding='utf-8').write("\n".join(out)+"\n")
