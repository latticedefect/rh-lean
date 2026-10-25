"""
93_family_tests_place_weight_hadron.sage — 2026-09-07 (free-time experiments, hypotheses registered before the run).
The lepton equation n = b + delta + c [Z(x) - H], x = phi^n, with c = k b/144 (receipt 92; k = 3 muon exact, k = 6 tau at 0.07 sigma).
 (1) PLACE TEST. For q in {2,3,5,7,11,13} use B_q(p) in Z and solve for the c that reproduces the PDG mass; report k_q = 144 c_q/b
     and the PDG bar in k. Hypothesis: k_q is an integer only at q = 2 (the place is selected by the data).
 (2) WEIGHT-TWO HOPPING. Same at q = 2 but with x = phi^(2n) (u = phi^(-2n), the weight-two factor). Hypothesis: k is not an integer.
 (3) HADRON MEMBERS. The alpha-type (x-coordinate) form x = bb + delta + c [Z_167(x) - H] for proton, neutron, pion with the
     June engine's backbones and digit arrays: c = (x_PDG - bb - delta)/(Z - H), k = 144 c/bb. Hypothesis: no prediction registered.
 (4) INVARIANT TABLE for k at the lepton levels 197, 263, 349 and the vacuum 167: H, N+, N-, tr B, det B, genus, and simple combinations.
Outputs: _out/93_family_tests_place_weight_hadron.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/93_family_tests_place_weight_hadron.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
RF = RealField(300); phi = (1 + RF(5).sqrt()) / 2; lphi = log(phi); T = polygen(QQ)
m_e = RF('0.51099895000')
lept = {'muon': dict(p=263, b=QQ(144)/13, dig=[0,-1,-22,35,9,-85,-53,116], m=RF('105.6583755'), dm=RF('0.0000023')),
        'tau':  dict(p=349, b=QQ(305)/18, dig=[0,-21,-34,-49,89,-103,-116,86], m=RF('1776.86'), dm=RF('0.12'))}
def eig(p, q):
    B = BrandtModule(p).hecke_matrix(q).change_ring(ZZ)
    return B, [RF(r) for r in B.charpoly(T).roots(AA, multiplicities=False)]
def Z(x, eigs): return sum(x/(x - l) for l in eigs)
P('== (1) place test: k_q = 144 c_q/b with c_q reproducing PDG at the Hecke place q')
J['place'] = {}
for name, L in lept.items():
    delta = sum(RF(L['dig'][k]) / RF(240)**(k+1) for k in range(8))
    n_pdg = log(L['m']/m_e)/lphi; dn = (L['dm']/L['m'])/lphi; x = phi**n_pdg
    P(f'  {name}: p = {L["p"]}, n_PDG = {n_pdg.str(digits=14)}, b = {L["b"]}, delta = {delta.str(digits=10)}')
    J['place'][name] = {}
    for q in [2, 3, 5, 7, 11, 13]:
        B, eigs = eig(L['p'], q); H = B.nrows(); ZmH = Z(x, eigs) - H
        c = (n_pdg - RF(L['b']) - delta)/ZmH; k = 144*c/RF(L['b']); dk = 144/RF(L['b']) * dn/ZmH
        P(f'    q = {q:2d}: Perron {max(eigs).str(digits=4):>6}  Z-H = {ZmH.str(digits=10):>14}  c_q = {c.str(digits=10):>14}  k_q = {k.str(digits=9):>12} +- {abs(dk).str(digits=3)}   nearest-int gap {abs(k - k.round()).str(digits=4)}')
        J['place'][name][str(q)] = {'ZmH': ZmH.str(digits=15), 'c': c.str(digits=15), 'k': k.str(digits=12), 'dk': abs(dk).str(digits=6)}
P('== (2) weight-two hopping at q = 2: x = phi^(2n)')
J['weight2'] = {}
for name, L in lept.items():
    delta = sum(RF(L['dig'][k]) / RF(240)**(k+1) for k in range(8))
    n_pdg = log(L['m']/m_e)/lphi; dn = (L['dm']/L['m'])/lphi
    B, eigs = eig(L['p'], 2); H = B.nrows()
    for label, x in [('x = phi^n', phi**n_pdg), ('x = phi^(2n)', phi**(2*n_pdg)), ('x = 2^s (s = log2 x_n, pure 2-adic)', phi**n_pdg)]:
        ZmH = Z(x, eigs) - H; c = (n_pdg - RF(L['b']) - delta)/ZmH; k = 144*c/RF(L['b']); dk = 144/RF(L['b']) * dn/ZmH
        P(f'  {name:5s} {label:38s} Z-H = {ZmH.str(digits=10):>14}  k = {k.str(digits=9):>12} +- {abs(dk).str(digits=3)}')
        J['weight2'][f'{name} {label}'] = k.str(digits=12)
P('== (3) hadron members in the x-coordinate form at 167: x = bb + delta + c [Z_167(x) - H]')
B, eigs = eig(167, 2); H = 15
had = {'proton': (1836, [37,-86,-37,37,119,55,-120,35], RF('938.27208816')/m_e),
       'neutron': (1839, [-76,19,-55,64,-15,68,115,56], RF('939.56542052')/m_e),
       'pion':    (273,  [32,-51,-116,20,13,-69,82,85],  RF('139.57039')/m_e),
       'alpha (control, bb=137, c=1)': (137, [1,-2,16,-8,-97,113,35,-26], RF('137.035999084'))}
J['hadron'] = {}
for name, (bb, dig, xq) in had.items():
    delta = sum(RF(dig[k]) / RF(240)**(k+1) for k in range(8))
    ZmH = Z(xq, eigs) - H; c = (xq - bb - delta)/ZmH; k = 144*c/bb
    P(f'  {name:30s} bb = {bb:5d}  delta = {delta.str(digits=12)}  x_PDG - bb - delta = {(xq-bb-delta).str(digits=6):>12}  Z-H = {ZmH.str(digits=8)}  c = {c.str(digits=8):>12}  k = 144c/bb = {k.str(digits=8)}')
    J['hadron'][name] = {'c': c.str(digits=12), 'k': k.str(digits=12), 'x_minus_bb_minus_delta': (xq-bb-delta).str(digits=12)}
P('== (4) invariants at the levels (for k = 1 at 197 [g-2], 3 at 263, 6 at 349)')
J['inv'] = {}
for p in [167, 197, 263, 349]:
    BM = BrandtModule(p); B = BM.hecke_matrix(2).change_ring(ZZ); H = B.nrows(); U = BM.hecke_matrix(p).change_ring(ZZ)
    Np = (U + 1).rank(); Nm = H - Np; g = Gamma0(p).genus(); h = QuadraticField(-p).class_number()
    P(f'  p = {p}: H = {H}, N+ = {Np}, N- = {Nm}, tr B2 = {B.trace()}, det B2 = {B.det()}, genus = {g}, h(-p) = {h}, (H-17)/2 = {QQ(H-17)/2}, H-15 = {H-15}, N+ - 13 = {Np-13}, (p-11)/12 = {QQ(p-11)/12}, (p-167)/... = {p-167}')
    J['inv'][str(p)] = dict(H=int(H), Nplus=int(Np), Nminus=int(Nm), trB=int(B.trace()), detB=int(B.det()), genus=int(g), h=int(h))
json.dump(J, open('_out/93_family_tests_place_weight_hadron.json', 'w'), indent=1); out.close()
