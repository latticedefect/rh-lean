"""
92_stiffness_as_generation_times_base_over_cavity.sage — 2026-09-07.
Hypothesis registered before the run: the lepton stiffness is c = k * b / N_B6 with N_B6 = 144 and
k = 1 (g-2 member, exact by construction), k = 3 (muon: 3/13 = 3*(144/13)/144, an identity),
k = 6 (tau: predicted c = 6*(305/18)/144 = 305/432 = 0.70602, against the June value 33/46 = 0.71739).
Test: the tau fixed point n* with c = 305/432 and the June digits, mass m_e phi^n* against PDG 1776.86 +- 0.12 MeV;
the same with c = 33/46 for comparison; sensitivity dm/dc; and the k that reproduces the PDG central value exactly.
Also: k = 2 and k = 4..8 for the tau, and k = 2, 4 for the muon, to see how sharply the muon pins k = 3.
Outputs: _out/92_stiffness_as_generation_times_base_over_cavity.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/92_stiffness_as_generation_times_base_over_cavity.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
RF = RealField(400); phi = (1 + RF(5).sqrt()) / 2
m_e = RF('0.51099895000'); m_mu_pdg = RF('105.6583755'); dm_mu = RF('0.0000023'); m_tau_pdg = RF('1776.86'); dm_tau = RF('0.12')
T = polygen(QQ)
def fixed(level, b, c, digits):
    B = BrandtModule(level).hecke_matrix(2).change_ring(ZZ); H = B.nrows()
    eigs = [RF(r) for r in B.charpoly(T).roots(AA, multiplicities=False)]
    delta = sum(RF(digits[k]) / RF(240)**(k+1) for k in range(8))
    n = RF(b)
    for _ in range(600):
        x = phi**n
        nn = RF(b) + RF(c) * (sum(x/(x - l) for l in eigs) - H) + delta
        if abs(nn - n) < RF(10)**(-300): break
        n = nn
    return n
P('== tau at 349, b = 305/18, digits [0,-21,-34,-49,89,-103,-116,86]')
b_t = QQ(305)/18; dig_t = [0,-21,-34,-49,89,-103,-116,86]
rows = []
for label, c in [('June 33/46', QQ(33)/46)] + [(f'k={k}: c = k b/144', k*b_t/144) for k in [2,3,4,5,6,7,8]]:
    n = fixed(349, b_t, c, dig_t); m = m_e * phi**n; sig = (m - m_tau_pdg)/dm_tau
    P(f'  {label:22s} c = {RF(c).str(digits=12)}  n* = {n.str(digits=16)}  m = {m.str(digits=12)} MeV  ({sig.str(digits=4)} sigma)')
    rows.append((label, str(c), n.str(digits=20), m.str(digits=14), sig.str(digits=6)))
J['tau'] = rows
# k reproducing the PDG central value exactly
n_target = log(m_tau_pdg / m_e) / log(phi)
# solve c from n_target: c = (n_target - b - delta)/(Z(x_target) - H)
B = BrandtModule(349).hecke_matrix(2).change_ring(ZZ); H = B.nrows(); eigs = [RF(r) for r in B.charpoly(T).roots(AA, multiplicities=False)]
delta_t = sum(RF(dig_t[k]) / RF(240)**(k+1) for k in range(8)); x = phi**n_target
c_star = (n_target - RF(b_t) - delta_t) / (sum(x/(x - l) for l in eigs) - H)
P(f'  c reproducing PDG central value exactly: {c_star.str(digits=12)}  ->  k = 144 c/b = {(144*c_star/RF(b_t)).str(digits=8)}')
P(f'  PDG bar in k units: dk = 144/b * dc, dc = (dm/m)/log(phi) / (Z-H) -> dk = {(144/RF(b_t) * (dm_tau/m_tau_pdg)/log(phi) / (sum(x/(x - l) for l in eigs) - H)).str(digits=6)}')
J['tau_k_star'] = (144*c_star/RF(b_t)).str(digits=12)
P('== muon at 263, b = 144/13, digits [0,-1,-22,35,9,-85,-53,116]')
b_m = QQ(144)/13; dig_m = [0,-1,-22,35,9,-85,-53,116]; rows = []
for label, c in [('June 3/13 (= 3 b/144)', QQ(3)/13)] + [(f'k={k}: c = k b/144', k*b_m/144) for k in [1,2,4,5,6]]:
    n = fixed(263, b_m, c, dig_m); m = m_e * phi**n; sig = (m - m_mu_pdg)/dm_mu
    P(f'  {label:22s} c = {RF(c).str(digits=12)}  n* = {n.str(digits=16)}  m = {m.str(digits=13)} MeV  ({sig.str(digits=6)} sigma)')
    rows.append((label, str(c), n.str(digits=20), m.str(digits=14), sig.str(digits=6)))
J['muon'] = rows
P('== g-2 member: c/b = (alpha/288pi)/(alpha/2pi) = 1/144 exactly, k = 1 (identity)')
json.dump(J, open('_out/92_stiffness_as_generation_times_base_over_cavity.json', 'w'), indent=1); out.close()
