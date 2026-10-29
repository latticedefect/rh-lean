# fv_qx.py -- Q^(X) of the positive_chase harness (pcore.LevelForms, unchanged) on the ODD span of fp_window_mp:
# sin(2 pi k w / L) beta(w), k = 1..15, |w| < a = L/2, L = log N (the 22 slots of l5core.Span are filled with k = 1..22;
# only k = 1..15 are used). Usage: sage -python fv_qx.py p  -> ../../receipts/2026-10-29_fricke_parity_v2/data/qx_<p>.npz
import sys, os, math, json, time
import numpy as np
REPO = "/Users/tomblackburn/Developer/rh-lean/"
sys.path.insert(0, REPO + "compute/sage/link5"); sys.path.insert(0, REPO + "compute/sage/positive_chase")
import l5core, pcore
SCR = "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/"
pcore.EXT5003 = SCR + "exp_link5/rows_ext_5003_20000.npz"


def f_sine(self, w):
    a = self.a; L = 2 * a
    b = l5core.Sx((a - np.abs(w)) / self.delta)
    return np.array([np.sin(2 * math.pi * k * w / L) * b for k in range(1, 23)])


l5core.Span.f = f_sine
p = int(sys.argv[1]); N = {1013: 9, 5003: 46, 20021: 185}[p]
t0 = time.time()
if p == 1013:
    Z = np.load(SCR + "exp_positive/rows_1013.npz"); S = Z["S"].copy(); D = Z["D"].copy(); S[0] = 0; D[0] = 0
else:
    S, D = pcore.load_rows(p)
a = math.log(N) / 2
LF = pcore.LevelForms(p, a, S, D)
idx = list(range(15))
A0 = l5core.sub(LF.A0, idx)
out = dict(A0=A0, Qeta=l5core.sub(LF.Qeta, idx))
info = {}
for X in (2.5, 3.5, 5.0):
    Q, inf = LF.QX(X)
    out['QX_%g' % X] = l5core.sub(Q, idx)
    ev = l5core.gen_eig(out['QX_%g' % X], A0)
    info[str(X)] = dict(eig_low=[float(x) for x in ev[:3]], floor=inf['floor'], nterms=inf['nterms'], min_den=inf['min_den'])
    print("p=%d X=%g lowest gen eig %s  floor %.1e  (%.0fs)" % (p, X, ev[:3], inf['floor'], time.time() - t0), flush=True)
print("Qeta (float, this span) lowest", l5core.gen_eig(out['Qeta'], A0)[:3])
dst = REPO + "compute/receipts/2026-10-29_fricke_parity_v2/data/"
np.savez(dst + "qx_%d.npz" % p, **out)
json.dump(dict(p=p, N=N, a=a, info=info, seconds=time.time() - t0), open(dst + "qx_%d.json" % p, "w"), indent=1)
