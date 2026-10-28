# os_photon.py: the OS test on the photon route's limit object Lambda_*(s) = Y^s Gamma(s) L_*(s),
# L_* = zeta(s) L(s, chi_-3)(1 + 2 4^-s)(1 - 3^-s + 3 9^-s) (front_law fl_xi_common.py, PHOTON_RESULTS), Y = sqrt108/2pi:
# Q_* = pole(s = 1, 0) + arch108 - sum c_*(n) n^{-1/2} (A(log n) + A(-log n)), c_* the coefficients of -L_*'/L_*.
# (The finite photon levels Xi_p are not Euler products; their explicit-formula form is not built here -- see RESULTS.md.)
import sys, json, math, os
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oscore import *
OUT = os.environ.get('OS_OUT', '.')
def lstar_coeffs(Mx):
    a = np.zeros(Mx + 1); chi = np.array([0, 1, -1])
    for d in range(1, Mx + 1):          # zeta * L(chi_-3): sum_{d | n} chi(d)
        a[d::d] += chi[d % 3]
    a[0] = 0
    def mul(a, q, c):                  # a * (1 + c q^-s)
        b = a.copy(); b[q::q] += c * a[1:(Mx // q) + 1][:len(b[q::q])]; return b
    a = mul(a, 4, 2.0)
    a = mul(a, 3, -1.0); a = mul(a, 9, 3.0)
    return a
out = {}
SUP = {'f8': math.log(46) / 8, 'f4': math.log(46) / 4, 'f2': math.log(46) / 2, 'own2(20021)': math.log(185) / 2, 'own2(50021)': math.log(463) / 2}
for tag, a in SUP.items():
    sp = OSSpan(a); P = pieces(sp, 5003)
    Mx = int(math.exp(2 * a)) + 2
    c = logderiv_coeffs(lstar_coeffs(Mx + 1), Mx)
    comb = np.zeros((NF, NF))
    for n in range(2, Mx + 1):
        if c[n] == 0.0 or math.log(n) >= 2 * a: continue
        comb += c[n] / math.sqrt(n) * 2 * sp.corr_sym(math.log(n))
    comb = tterm(comb)
    gz = sp.ghat(np.array([-0.5j, 0.5j]))
    pole = (gz @ gz.T).real          # sum over z = -i/2, i/2 of ghat_i ghat_j (C convention)
    Qs = pole + P['arch108'] - comb
    G1 = sp.A0[:M, :M]; R = dict(a=a, theta_defect=theta_defect(Qs), first_c=[(n, float(c[n])) for n in range(2, min(Mx, 40)) if c[n] != 0][:12])
    for spn, idx in OSSPANS.items():
        cond = float(np.linalg.cond(G1[np.ix_(idx, idx)]))
        def sm(Q):
            ev = geneig(Q, G1, idx); tol = max(1e-12, 1e-14 * cond) * np.max(np.abs(ev))
            return dict(inertia=inertia(ev, tol), lmin=float(ev[0]), lmax=float(ev[-1]), ev=[float(x) for x in ev])
        R[spn] = dict(gram_cond=cond, Qstar_os=sm(os_block(Qs)), Qstar_weil=sm(weil_block(Qs)),
                      terms={'pole(photon)': sm(os_block(pole)), 'arch(K part)': sm(os_block(P['archK'])), '-comb_*': sm(os_block(-comb)),
                             'arch+pole': sm(os_block(P['archK'] + pole))})
        r = R[spn]
        print("L_* %-12s a=%.4f %-7s | Q_*^OS inertia %s lmin %.4g lmax %.4g | Weil %s lmin %.4g | pole %s arch %s comb %s arch+pole %s"
              % (tag, a, spn, r['Qstar_os']['inertia'], r['Qstar_os']['lmin'], r['Qstar_os']['lmax'], r['Qstar_weil']['inertia'], r['Qstar_weil']['lmin'],
                 r['terms']['pole(photon)']['inertia'], r['terms']['arch(K part)']['inertia'], r['terms']['-comb_*']['inertia'], r['terms']['arch+pole']['inertia']))
    out[tag] = R
json.dump(out, open(os.path.join(OUT, "os_photon_limit.json"), "w"), indent=1)
