# Turok notebook 155 (2026-09-07) — copy of thesis receipt `07_mass_spectrum/sage/91_electron_rung_what_would_fix_it.sage`; outputs in _out/ under this notebook's name.
"""
155_electron_rung_what_would_fix_it.sage — 2026-09-07.
The electron's rung on the 167 ladder is undetermined because mass^2 = K * h1 * phi^(2(n + n_e)) fixes only
K*phi^(2 n_e) from m_e; a second absolute mass-height datum is needed. This receipt records the numbers
the obvious candidates give:
 (1) the Planck rung n_Pl = log_phi(m_Pl/m_e) (CODATA 2018 G) and its offset from the integers, from the
     Heegner origin 0 and from the height minimum +-0.117356718974 (receipt 90), with the G uncertainty;
     the same for the reduced Planck mass;
 (2) the masses m_e phi^k at the integer rungs k = -2..2 (the Heegner rungs of receipt 141) against PDG;
 (3) log_phi of h1, h2, h1 h2 = Reg/5 and h2/h1 — recorded as numbers only.
Outputs: _out/155_electron_rung_what_would_fix_it.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/155_electron_rung_what_would_fix_it.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
R = RealField(120)
phi = (1 + sqrt(R(5))) / 2
lphi = log(phi)
m_e = R('9.1093837015e-31'); m_Pl = R('2.176434e-8'); dm_Pl = R('0.000024e-8')   # CODATA 2018, kg
P('== (1) Planck rung')
n_Pl = log(m_Pl / m_e) / lphi
dn = (dm_Pl / m_Pl) / lphi
n_red = log(m_Pl / sqrt(8 * R(pi)) / m_e) / lphi
n0 = R('0.117356718974')
for label, n in [('m_Pl', n_Pl), ('m_Pl/sqrt(8 pi)', n_red)]:
    fr = n - floor(n)
    P(f'{label:18s} n = {n.str(digits=12)} +- {dn.str(digits=3)};  fractional part {fr.str(digits=8)};  offset from nearest integer {min(fr, 1 - fr).str(digits=8)};  from +-{n0} : {min(abs(fr - n0), abs(fr - (1 - n0))).str(digits=8)}')
    J[label] = {'n': n.str(digits=14), 'dn': dn.str(digits=3), 'frac': fr.str(digits=10)}
P('Chapter 12 reads n_e = 107 = Z_A n_c^2 - 1; measured n_Pl - 107 =', (n_Pl - 107).str(digits=8), ' (', ((n_Pl - 107) / dn).str(digits=4), 'sigma of G)')
P('== (2) integer rungs as masses (MeV)')
me_MeV = R('0.51099895000')
for k in range(-2, 3):
    P(f'k = {k:2d}: m_e phi^k = {(me_MeV * phi**k).str(digits=10)} MeV   (no particle; nearest: e 0.511, mu 105.658)')
J['rungs_MeV'] = {str(k): (me_MeV * phi**k).str(digits=10) for k in range(-2, 3)}
P('== (3) heights in golden units (numbers only)')
h1, h2 = R('0.176895449810'), R('0.141127694506')
for label, v in [('h1', h1), ('h2', h2), ('h1 h2 = Reg/5', h1 * h2), ('h2/h1', h2 / h1), ('2 sqrt(h1 h2)', 2 * sqrt(h1 * h2))]:
    P(f'{label:16s} = {v.str(digits=12)}   log_phi = {(log(v) / lphi).str(digits=10)}   ln = {log(v).str(digits=10)}')
    J['log_phi_' + label] = (log(v) / lphi).str(digits=12)
json.dump(J, open('_out/155_electron_rung_what_would_fix_it.json', 'w'), indent=1)
out.close()
