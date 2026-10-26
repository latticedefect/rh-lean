# ss_qrcheck.py -- float64 rotated-split quadrature (fz_common.QR, used for the grids/zeros) against the mpmath real-A
# incomplete-Gamma split (dps 30 + height) for the two sectors, at 6 points per level.   -> qrcheck.log
import sys, os, math, numpy as np
sys.dont_write_bytecode = True; sys.path.insert(0, os.getcwd())
import fz_common as fz
NP = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz"
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.32)]
out = open("qrcheck.log", "w")
for p in (1013, 5003, 20021):
    if p == 1013:
        Z = np.load("rows_%d.npz" % p); S, D = Z["S"].copy(), Z["D"].copy()
    else:
        Z = np.load(NP % p); S = Z["G"][1][1].real.copy(); D = Z["D_f%d_r1" % {5003: 0, 20021: 2}[p]].real.copy()
    S[0] = 0; D[0] = 0
    for name, (a, b) in (("plus", ((S + D) / 2, (S + D) / 2)), ("minus", ((S - D) / 2, -(S - D) / 2))):
        d = dict(p=p, row="obj", S=a, D=b); errs = []
        for s in (0.55 + 0.3j, 1.0 + 4.7j, 1.4 + 9.1j, 0.8 + 16.2j, 1.0 + 27.3j, 0.3 + 39.6j):
            k = [i for i, (lo, hi) in enumerate(BANDS) if lo <= s.imag < hi][0]
            q = fz.QR(d, fz.band_alpha(BANDS[k][1]))
            v = q.lam([s])[0]; w = fz.lam_mp(d, s, A=1.0, dps=int(30 + s.imag * math.pi / 2 / math.log(10)))
            errs.append(abs(v / w - 1) if abs(w) > 0 else abs(v))
        line = "p=%d %s: |QR/mpmath - 1| at 6 points: %s (max %.1e)" % (p, name, " ".join("%.1e" % e for e in errs), max(errs))
        print(line, flush=True); out.write(line + "\n")
