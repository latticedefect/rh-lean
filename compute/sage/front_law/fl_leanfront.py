# fl_leanfront.py -- the front certified by the sealed RH.CMStrip.norm_F_sub_L_le (target-theta term C_f taken as 0, its best case):
# |F - L| <= |1/Gamma(s)| * 480 X_s^3 e^{-N/(4 X_s)} tailConst(R), X_s = sqrt p/2pi, R = 1, tailConst(1) = int_1^oo t e^{-t/4} dt.
# First t (sigma = 1/2) where this bound exceeds delta; and the smallest p for which it certifies a front of height >= 1.
import math, mpmath as mp
tail = float(mp.quad(lambda t: t * mp.exp(-t / 4), [1, mp.inf]))
def bound(p, t, sig=0.5):
    Xs = math.sqrt(p) / (2 * math.pi); N = p // 108
    return float(1 / abs(mp.gamma(mp.mpc(sig, t)))) * 480 * Xs ** 3 * math.exp(-N / (4 * Xs)) * tail
out = open("leanfront.log", "w")
for p in (5003, 10007, 20021, 50021, 100019):
    for dl in (1e-6, 1e-3):
        b0 = bound(p, 0.0)
        tf = None
        if b0 < dl:
            lo, hi = 0.0, 60.0
            for _ in range(60):
                mid = 0.5 * (lo + hi); (lo, hi) = (mid, hi) if bound(p, mid) < dl else (lo, mid)
            tf = lo
        s = "p=%6d delta=%g: sealed-bound value at t=0: %.2e; certified front t = %s (true F2 front from E: see main log)" % (p, dl, b0, "none (bound > delta already at t = 0)" if tf is None else "%.2f" % tf)
        print(s); out.write(s + "\n")
# smallest p with a certified front at delta = 1e-6 (t >= 0) and the height at 1e8, 1e9
for p in (10**6, 10**7, 3 * 10**7, 10**8, 10**9):
    for dl in (1e-6,):
        b0 = bound(p, 0.0)
        if b0 < dl:
            lo, hi = 0.0, 400.0
            for _ in range(60):
                mid = 0.5 * (lo + hi); (lo, hi) = (mid, hi) if bound(p, mid) < dl else (lo, mid)
            tf = lo
        else: tf = None
        s = "p=%.0e delta=%g: certified front %s; 2X = 4 pi sqrt p/108 = %.1f; record 8 sqrt p/108 = %.1f" % (p, dl, "none" if tf is None else "%.2f" % tf, 4 * math.pi * math.sqrt(p) / 108, 8 * math.sqrt(p) / 108)
        print(s); out.write(s + "\n")
