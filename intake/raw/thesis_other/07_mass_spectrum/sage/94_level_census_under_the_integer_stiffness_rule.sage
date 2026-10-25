"""
94_level_census_under_the_integer_stiffness_rule.sage — 2026-09-07. Hypothesis registered before the run.
Receipt 05/30: with b, c, delta FIXED at the muon's values, the muon mass is reproduced at p = 263 alone of 74 primes; the tau's
bar admits 20 levels. Receipt 93 (iv): candidate rule k(p) = (H(p) - 17)/2, c(p) = k(p) b/144. Here the census is rerun with
c(p) from the rule at every prime 11 <= p < 400 (b and delta held at the particle's values), for the muon and the tau.
Hypothesis: the muon still selects 263 alone; the tau's admissible set shrinks from 20 (a prediction of fewer, no number registered).
Also reported: the census with k restricted to integers (H(p) odd) and the sigma at the true level.
Outputs: _out/94_*.txt / .json (rows appended as they land)
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/94_level_census_under_the_integer_stiffness_rule.txt', 'w'); rows = open('_out/94_level_census_under_the_integer_stiffness_rule.rows.jsonl', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
RF = RealField(200); phi = (1 + RF(5).sqrt())/2; lphi = log(phi); T = polygen(QQ); m_e = RF('0.51099895000')
lept = {'muon': dict(b=QQ(144)/13, dig=[0,-1,-22,35,9,-85,-53,116], m=RF('105.6583755'), dm=RF('0.0000023'), level=263),
        'tau':  dict(b=QQ(305)/18, dig=[0,-21,-34,-49,89,-103,-116,86], m=RF('1776.86'), dm=RF('0.12'), level=349)}
primes = [p for p in prime_range(11, 400)]
spectra = {}
for p in primes:
    B = BrandtModule(p).hecke_matrix(2).change_ring(ZZ)
    spectra[p] = (B.nrows(), [RF(root) for root, multiplicity in B.charpoly(T).roots(AA)
                            for repeat in range(multiplicity)])
    assert len(spectra[p][1]) == B.nrows()
def fixed(eigs, H, b, c, delta):
    n = RF(b)
    for _ in range(400):
        x = phi**n; nn = RF(b) + RF(c)*(sum(x/(x - l) for l in eigs) - H) + delta
        if abs(nn - n) < RF(2)**(-160): return nn
        n = nn
    raise ArithmeticError('Fixed-point iteration did not converge at the requested precision')
summary = {}
for name, L in lept.items():
    delta = sum(RF(L['dig'][k])/RF(240)**(k+1) for k in range(8))
    P(f'== {name}: b = {L["b"]}, c(p) = ((H(p)-17)/2) b/144; admissible = within 1 sigma of PDG {L["m"]} +- {L["dm"]}')
    adm = []; adm_int = []
    for p in primes:
        H, eigs = spectra[p]; k = QQ(H - 17)/2; c = k*L['b']/144
        n = fixed(eigs, H, L['b'], c, delta); m = m_e*phi**n; sig = float((m - L['m'])/L['dm'])
        rec = dict(particle=name, p=int(p), H=int(H), k=str(k), c=str(c), n=n.str(digits=16), m=m.str(digits=12), sigma=sig)
        rows.write(json.dumps(rec) + '\n'); rows.flush()
        if abs(sig) <= 1: adm.append((p, H, k, sig)); 
        if abs(sig) <= 1 and k in ZZ: adm_int.append((p, H, k, sig))
        if p == L['level']: P(f'  at the true level {p}: H = {H}, k = {k}, c = {c} = {RF(c).str(digits=10)}, m = {m.str(digits=11)}, sigma = {sig:+.4f}')
    P(f'  admissible levels (|sigma| <= 1): {len(adm)} -> {[(p,H,str(k),round(s,3)) for p,H,k,s in adm]}')
    P(f'  admissible with integer k:        {len(adm_int)} -> {[(p,H,str(k),round(s,3)) for p,H,k,s in adm_int]}')
    summary[name] = dict(admissible=[(int(p),int(H),str(k),s) for p,H,k,s in adm], admissible_int=[(int(p),int(H),str(k),s) for p,H,k,s in adm_int])
json.dump(summary, open('_out/94_level_census_under_the_integer_stiffness_rule.json', 'w'), indent=1); out.close(); rows.close()
