# l5_highzero_mp.py -- mpmath (dps 50, oscillation-resolved pieces) single-zero ghat_0 (cos0 basis function) at the 50021
# zeros that the float code ranked on top, and at one low zero as a control; a = L/2, L/4, L/8.
import math, mpmath as mp
mp.mp.dps = 50
Z = [(65.3581027618618, 7730.7932051998905), (61.796, 10680.09), (61.196, 4781.57), (51.87, 1831.29), (20.015, 200.34)]
for frac in (2, 4, 8):
    A = mp.log(46) / frac; dl = min(A / 2, mp.mpf(1) / 4)
    def S(t):
        if t <= 0: return mp.mpf(0)
        if t >= 1: return mp.mpf(1)
        e1 = mp.e ** (-1 / t); e2 = mp.e ** (-1 / (1 - t)); return e1 / (e1 + e2)
    for (x, y) in Z:
        Y = mp.mpf(x) - mp.mpf(1.5); T = -mp.mpf(y)
        f = lambda w: S((A - abs(w)) / dl) * mp.e ** (1j * T * w + Y * (-w - A))
        npc = int(float(2 * A * abs(T) / (2 * mp.pi))) * 2 + 50
        v = mp.quad(f, mp.linspace(-A, A, npc))
        lg = float(Y * A / mp.log(10) + mp.log10(abs(v))) if v != 0 else float('-inf')
        print("a=log46/%d zero w=%.3f+%.2fi: log10|ghat_0| = %.3f  (=> single-zero term ~ 2|ghat|^2: 1e%.1f)" % (frac, x, y, lg, 2 * lg + math.log10(2)), flush=True)
