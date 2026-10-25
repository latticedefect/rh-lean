#!/usr/bin/env sage
# EXPERIMENT: sweep many closed forms for the lepton-mass corrections Δ.
# Δ_μ = n_required(muon) - 144/13 ;  Δ_τ = n_required(tau) - 305/18.
# Try: 1/q, a/q, a/q^2 for framework q in {107(=n_e), 197(=p_e), 137(=α⁻¹),
# 263, 144, 384, ...}; report closest matches. This is exploratory.
RF=RealField(120); phi=(1+RF(5).sqrt())/2; lnphi=phi.log()
m_e=RF('0.51099895')
targets={'muon':((RF('105.6583755')/m_e).log()/lnphi - RF(144)/13),
         'tau' :((RF('1776.86')/m_e).log()/lnphi - RF(305)/18)}
# framework integers / scales to try as denominators
qs={'n_e=107':107,'p_e=197':197,'a⁻¹=137':137,'p_μ=263':263,'NB6=144':144,
    'n_c·2^b=384':384,'2^4·3^5=3888':3888,'Z_A=12':12,'107²':107**2,'197²':197**2,
    '137²':137**2,'144²':144**2,'p_e·a⁻¹=197·137':197*137,'n_e·a⁻¹=107·137':107*137}
named={1,2,3,4,5,6,7,8,9,11,12,13,14,16,17,18,19,23,29,30,34,47,48,49,50,56,72,107,128,137,144}
for L,D in targets.items():
    print("\n%s: Δ = %.9f   (1/Δ = %.4f)"%(L,float(D),float(1/D)))
    best=[]
    for label,q in qs.items():
        a=D*q                                   # Δ = a/q  ->  a = Δq
        ar=a.round()
        if ar!=0:
            err=abs(D-RF(ar)/q)/D
            best.append((float(err),"%d/%s"%(ar,label),float(a)))
    best.sort()
    for err,form,a in best[:6]:
        flag=" <-- framework numerator" if abs(round(a)) in named else ""
        print("   Δ ≈ %-22s  (a=%.3f)  rel.err %.2e%s"%(form,a,err,flag))
