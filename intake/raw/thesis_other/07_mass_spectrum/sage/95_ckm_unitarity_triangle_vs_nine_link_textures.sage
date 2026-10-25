"""
95_ckm_unitarity_triangle_vs_nine_link_textures.sage — 2026-09-07. Hypothesis registered before the run.
The framework's CKM (Ch7 §7.7, Ch10 §10.8 table): |V_us| = (phi^2 + 1/12)/12, |V_cb| = 47/1152, |V_ub| = 11/2880, delta_CP = pi/phi^2,
and the fifth quoted magnitude |V_td| = 3/377 (not independent). Build V in the PDG standard parametrization (s12, s23, s13, delta),
compute every |V_ij|, the Jarlskog J, and the unitarity-triangle angles alpha, beta, gamma of Arkani-Hamed–Figueiredo–Hall–Manzari
2026 (arXiv:2607.27315), eq. (1). Compare with (i) PDG 2026 as quoted there: beta = 22.6 +- 0.5, gamma = 66.4 +2.7/-2.8, alpha(UT) = 91.0 +- 2.8;
(ii) their 9-link-texture islands (Fig. 4 tables, +-0.02 deg): alpha classes 88.957, 88.914, 89.965, 89.954, 88.737, 90.028, 88.842, 89.811, 89.801;
beta classes 21.512, 21.503, 22.435, 22.683, 21.481, 21.481, 21.651, 21.514, 22.493, 22.672; gamma classes 67.464, 67.454, 68.371, 68.360,
66.253, 67.452, 67.474, 67.464, 68.549, 68.562; (iii) their leading-order relations alpha ~ pi/2 - |V_td V_ub/(V_cb V_ts)| and
gamma ~ 3pi/8 - (1/2) sqrt(2+sqrt2) |V_cb V_ub/V_us|.
Hypotheses: (a) gamma_fw = delta - O(lambda^2), i.e. within 0.1 deg of 68.754 and outside every 3pi/8 island by > 0.15 deg;
(b) |V_td| computed from the four parameters vs the quoted 3/377 — no prediction registered; (c) no prediction registered for beta.
Outputs: _out/95_*.txt / .json
"""
import json, os
os.makedirs('_out', exist_ok=True)
out = open('_out/95_ckm_unitarity_triangle_vs_nine_link_textures.txt', 'w'); J = {}
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s + '\n'); out.flush()
R = RealField(100); C = ComplexField(100); pi_ = R.pi(); phi = (1 + R(5).sqrt())/2
s12 = (phi**2 + R(1)/12)/12; s23 = R(47)/1152; s13 = R(11)/2880; delta = pi_/phi**2
c12 = (1 - s12**2).sqrt(); c23 = (1 - s23**2).sqrt(); c13 = (1 - s13**2).sqrt(); e = C(0, delta).exp(); em = C(0, -delta).exp()
V = matrix(C, [[c12*c13, s12*c13, s13*em],
               [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
               [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]])
names = [['ud','us','ub'],['cd','cs','cb'],['td','ts','tb']]
P('== framework CKM, standard parametrization: s12 = %s, s23 = %s, s13 = %s, delta = %s deg' % (s12.str(digits=8), s23.str(digits=8), s13.str(digits=8), (delta*180/pi_).str(digits=8)))
for i in range(3):
    P('   ' + '  '.join('|V_%s| = %s' % (names[i][j], abs(V[i,j]).str(digits=8)) for j in range(3)))
P('   quoted |V_td| = 3/377 = %s ; computed %s ; ratio %s' % ((R(3)/377).str(digits=8), abs(V[2,0]).str(digits=8), (abs(V[2,0])/(R(3)/377)).str(digits=6)))
P('   unitarity check |V V^dag - I| max = %s' % max(abs(x) for x in (V*V.conjugate_transpose() - identity_matrix(C,3)).list()).str(digits=3))
Jarl = (V[0,1]*V[1,2]*V[0,2].conjugate()*V[1,1].conjugate()).imag()
P('   Jarlskog J = %s  (thesis quotes 3.19e-5; PDG 3.12e-5)' % Jarl.str(digits=6))
def arg(z): return C(z).arg()
alpha = arg(-V[2,0]*V[2,2].conjugate()/(V[0,0]*V[0,2].conjugate()))
beta  = arg(-V[1,0]*V[1,2].conjugate()/(V[2,0]*V[2,2].conjugate()))
gamma = arg(-V[0,0]*V[0,2].conjugate()/(V[1,0]*V[1,2].conjugate()))
deg = lambda x: (x*180/pi_)
P('== unitarity-triangle angles of the framework CKM')
P('   alpha = %s deg, beta = %s deg, gamma = %s deg, sum = %s deg' % (deg(alpha).str(digits=8), deg(beta).str(digits=8), deg(gamma).str(digits=8), deg(alpha+beta+gamma).str(digits=8)))
P('   delta = %s deg ; gamma - delta = %s deg' % (deg(delta).str(digits=8), deg(gamma - delta).str(digits=6)))
P('   PDG 2026 (as quoted in 2607.27315): beta 22.6 +- 0.5 -> %s sigma ; gamma 66.4 +2.7/-2.8 -> %s sigma ; alpha(UT) 91.0 +- 2.8 -> %s sigma' % (((deg(beta)-R(22.6))/R(0.5)).str(digits=3), ((deg(gamma)-R(66.4))/R(2.7)).str(digits=3), ((deg(alpha)-R(91.0))/R(2.8)).str(digits=3)))
P('   simple fractions: pi/2 = 90, pi/8 = 22.5, 3pi/8 = 67.5 ; framework offsets: alpha-90 = %s, beta-22.5 = %s, gamma-67.5 = %s deg' % ((deg(alpha)-90).str(digits=4), (deg(beta)-R(22.5)).str(digits=4), (deg(gamma)-R(67.5)).str(digits=4)))
isl = {'alpha': [88.957, 88.914, 89.965, 89.954, 88.737, 90.028, 88.842, 89.811, 89.801],
       'beta':  [21.512, 21.503, 22.435, 22.683, 21.481, 21.481, 21.651, 21.514, 22.493, 22.672],
       'gamma': [67.464, 67.454, 68.371, 68.360, 66.253, 67.452, 67.474, 67.464, 68.549, 68.562]}
fw = {'alpha': deg(alpha), 'beta': deg(beta), 'gamma': deg(gamma)}
P('== distance of the framework angles from the nearest 9-link island (islands +- 0.02 deg)')
J['islands'] = {}
for k, lst in isl.items():
    d = sorted((abs(fw[k] - R(v)), v) for v in lst)
    P('   %s: framework %s ; nearest islands %s ; nearest distance %s deg' % (k, fw[k].str(digits=7), [(v, (abs(fw[k]-R(v))).str(digits=3)) for _, v in d[:3]], d[0][0].str(digits=3)))
    J['islands'][k] = {'fw': fw[k].str(digits=10), 'nearest': float(d[0][1]), 'dist': d[0][0].str(digits=6)}
P('== their leading-order relations evaluated on the framework CKM')
lo_alpha = 90 - deg(abs(V[2,0]*V[0,2]/(V[1,2]*V[2,1])))
lo_gamma = R(67.5) - deg(R(0.5)*(2 + R(2).sqrt()).sqrt()*abs(V[1,2]*V[0,2]/V[0,1]))
P('   alpha ~ pi/2 - |V_td V_ub/(V_cb V_ts)| = %s deg (exact framework alpha %s)' % (lo_alpha.str(digits=6), deg(alpha).str(digits=6)))
P('   gamma ~ 3pi/8 - (1/2)sqrt(2+sqrt2)|V_cb V_ub/V_us| = %s deg (exact framework gamma %s) — their relation assumes phi = 5pi/8 textures' % (lo_gamma.str(digits=6), deg(gamma).str(digits=6)))
P('== the Yukawa-triangle ratio of their eq. (7): |U12/D12| = tan(pi/8) = %s ; framework tan(beta) = %s, |V_td V_tb/(V_ud V_ub)| = %s' % (tan(pi_/8).str(digits=6), tan(beta).str(digits=6), abs(V[2,0]*V[2,2]/(V[0,0]*V[0,2])).str(digits=6)))
J.update({'alpha': deg(alpha).str(digits=10), 'beta': deg(beta).str(digits=10), 'gamma': deg(gamma).str(digits=10), 'delta': deg(delta).str(digits=10), 'Vtd': abs(V[2,0]).str(digits=10), 'J': Jarl.str(digits=8)})
json.dump(J, open('_out/95_ckm_unitarity_triangle_vs_nine_link_textures.json', 'w'), indent=1); out.close()
