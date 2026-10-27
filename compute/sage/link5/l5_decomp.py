# l5_decomp.py -- R_level = Q_level - Q_eta against its zero-side reading: Z_far (34 located far-left zeros) + (Z_strip - Z_eta)
# (strip cut at height ~40). Reports the norm of the unexplained rest and the inertia of Q_eta + Z_far.
import numpy as np, json
from l5core import gen_eig, inertia, sub, SPANS
W = np.load("weil_5003.npz"); out = {}
for tag in ('L/2', 'L/4', 'L/8'):
    for spn, idx in SPANS.items():
        A0 = sub(W[tag + '_A0'], idx); S = lambda k: sub(W[tag + '_' + k], idx)
        R = S('Qlevel') - S('Qeta'); Zf = S('Zfar'); Zd = S('Zstrip') - S('Zeta')
        nR = np.max(np.abs(gen_eig(R, A0))); rest = np.max(np.abs(gen_eig(R - Zf - Zd, A0)))
        ev = gen_eig(S('Qeta') + Zf, A0); evf = gen_eig(Zf, A0)
        out[tag + ' ' + spn] = dict(normR=nR, rest=rest, kappa_Qeta_plus_Zfar=int(np.sum(ev < -1e-9 * np.abs(ev).max())), Zfar_inertia=inertia(evf, 1e-12 * np.abs(evf).max()), Zfar_lmin=evf[0])
        print("%s %-6s |R_level| %.4g  |R - Zfar - (Zstrip-Zeta)| %.4g  kappa(Q_eta + Zfar) %d  Zfar inertia %s lmin %.4g"
              % (tag, spn, nR, rest, out[tag + ' ' + spn]['kappa_Qeta_plus_Zfar'], out[tag + ' ' + spn]['Zfar_inertia'], evf[0]))
json.dump(out, open("decomp_5003.json", "w"), indent=1, default=lambda x: x.tolist() if hasattr(x, 'tolist') else float(x))
