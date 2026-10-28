# os_diff.py p tags: does the OS block of Q^(2.5) converge to Q_eta's (as the Weil block does)? Norms of the differences
# (generalised eigenvalues against the one-sided Gram), split into Gamma, the S-comb minus Q_eta's comb, and the dual term.
import sys, json, math, os
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oscore import *
p = int(sys.argv[1]); tags = sys.argv[2].split(','); X = 2.5
OUT = os.environ.get('OS_OUT', '.')
N = p // 108
SUP = {'f8': math.log(46) / 8, 'f4': math.log(46) / 4, 'f2': math.log(46) / 2}
S, D = rows(p); N1, lr, r = series_from_row(D)
out = {}
def nrm(Mt, G1, idx): return float(np.max(np.abs(geneig(Mt, G1, idx))))
for tag in tags:
    a = SUP[tag]; sp = OSSpan(a); P = pieces(sp, p); cS = comb_S(sp, S)
    loc = math.log(p / 108) - math.log(N1)
    I, info = I_X(sp, lr, r, X)
    QX = P['arch108'] + loc * P['A0'] + P['Gamma'] - cS - I; Qeta = P['arch108'] - P['comb_eta2']
    G1 = sp.A0[:M, :M]; R = {}
    for spn, idx in OSSPANS.items():
        R[spn] = dict(os_diff=nrm(os_block(QX - Qeta), G1, idx), os_Qeta=nrm(os_block(Qeta), G1, idx),
                      weil_diff=nrm(weil_block(QX - Qeta), G1, idx), weil_Qeta=nrm(weil_block(Qeta), G1, idx),
                      os_Gamma_minus_I=nrm(os_block(P['Gamma'] - I), G1, idx), os_Gamma=nrm(os_block(P['Gamma']), G1, idx),
                      os_I=nrm(os_block(I), G1, idx), os_comb_diff=nrm(os_block(-cS + P['comb_eta2']), G1, idx),
                      osplus_diff=nrm(os_plus(QX - Qeta), G1, idx), osminus_diff=nrm(os_minus(QX - Qeta), G1, idx))
        print(p, tag, spn, {k: '%.4g' % v for k, v in R[spn].items()})
    out[tag] = R
json.dump(out, open(os.path.join(OUT, "os_diff_%d.json" % p), "w"), indent=1)
