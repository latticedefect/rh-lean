# fl_limit.py -- E2: the limit p -> infinity with m0 = 108 N0 - p fixed.  Zeros of Q_inf^{(m0)}(e^{-tau}) in the tau-box
# [5/47, 32/47] x (0, 2 pi], against tau = w/N0 for the zeros of P_D^{I5} at primes p = 108 N0 - m0 (box scaled by N0).
import sys, json, time, math, numpy as np
sys.path.insert(0, '.')
from sage.all import is_prime
from fl_rows import i5_series, qinf_series
import fl_core
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a, flush=True)
TB = (5 / 47, 32 / 47, 2 * math.pi)
def zeros_in(ds, scale):
    X = np.linspace(TB[0] * scale, TB[1] * scale, 28); Y = np.linspace(1e-4 * scale, TB[2] * scale, 31)
    zs, st = fl_core.find_zeros(ds, X, Y, hcap=0.5 * scale, scale=(X[1] - X[0]))
    return [complex(z['w_re'], z['w_im']) / scale for z in zs], st, [z['resid'] for z in zs]
out = {}
LADDER = [47, 186, 464, 1000, 2000, 5000, 10000, 20000]
for m0 in (73, 67, 91):
    ds, k0 = qinf_series(m0, K=1000)
    zq, st, rs = zeros_in(ds, 1.0)
    log("m0 = %d: Q_inf zeros in tau-box: %d (winding %d), max resid %.1e" % (m0, len(zq), st['total_winding'], max(rs) if rs else 0))
    for t in zq: log("    tau_inf = %.8f %+.8fi" % (t.real, t.imag))
    rec = dict(qinf=[[t.real, t.imag] for t in zq], levels=[])
    for N0t in LADDER:
        N0 = N0t
        while not (is_prime(108 * N0 - m0)): N0 += 1
        p = 108 * N0 - m0
        info, dsi = i5_series(p)
        zi, sti, rsi = zeros_in(dsi, float(N0))
        # match each Q_inf zero to nearest I5 zero (tau units)
        dmax = 0.0; pairs = []
        for t in zq:
            if zi:
                j = int(np.argmin([abs(u - t) for u in zi])); d = abs(zi[j] - t); pairs.append(d); dmax = max(dmax, d)
        log("  p = %d (N0 = %d, %d terms): %d zeros (winding %d); max |tau - tau_inf| over Q_inf zeros %.3e, median %.3e" % (
            p, N0, len(info['n']), len(zi), sti['total_winding'], dmax, float(np.median(pairs)) if pairs else float('nan')))
        rec['levels'].append(dict(p=p, N0=N0, n_terms=len(info['n']), tau=[[u.real, u.imag] for u in zi], count=len(zi),
                                  max_dist=dmax, dists=pairs, max_resid=max(rsi) if rsi else None))
    out[m0] = rec
json.dump(out, open("limit_E2.json", "w"), indent=1)
log("done")
