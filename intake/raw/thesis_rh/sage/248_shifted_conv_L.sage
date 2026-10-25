"""
248_shifted_conv_L.sage (2026-08-31) — the shifted convolution L-function on
level-167 weight-2 newforms (the transfer's analytic term, DMO 2406.14280).
L-hat(f,m;s) = Sum a(n)a(n+m)/n^s - Sum a(n)a(n-m)/n^s. s=2, T=600.
Finding: sign-indefinite per form and per m (matches DMO); unweighted
assembly sign-indefinite. RH-relevant object = Petersson-weighted assembly.
"""
import json, os
p=167; T=600
NF=Newforms(p,2,names='a')
res={'p':int(p),'T':int(T),'orbits':[],'assembled':{}}
for idx,f in enumerate(NF):
    qexp=f.qexp(T+5); K=f.hecke_eigenvalue_field()
    emb=K.embeddings(CC)[0] if K.degree()>1 else None
    a=[0.0]*(T+1)
    for n in range(1,T+1):
        c=qexp[n]; a[n]=float(emb(c).real()) if emb is not None else float(c)
    row={'orbit':int(idx),'deg':int(K.degree())}
    for m in [1,2,3,4,5]:
        Lp=sum(a[n]*a[n+m]/n**2 for n in range(1,T-m))
        Lm=sum(a[n]*a[n-m]/n**2 for n in range(m+1,T-m))
        row['m%d'%m]=float(Lp-Lm)
    res['orbits'].append(row)
for m in [1,2,3,4,5]:
    tot=float(sum(o['m%d'%m] for o in res['orbits']))
    res['assembled']['m%d'%m]={'sum':tot}
os.makedirs('sage/_out',exist_ok=True)
json.dump(res,open('sage/_out/248_shifted_conv_L.json','w'),indent=1)
