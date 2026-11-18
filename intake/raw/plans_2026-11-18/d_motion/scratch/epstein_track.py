"""Quick test (not a receipt): the rung D moved continuously from 2 to 36 (Tom 2026-11-18: "I think it actually transforms
from D2 - D36 in one smooth motion and that creates the wick rotation and the swaps").

The family: Theta_D(v) = theta(iv)^D with theta(iv) = sum_n exp(-pi n^2 v), defined for every real D > 0; at integer D it is
the theta function of Z^D. Its completed Epstein zeta, for every real D,
    Lambda_D(s) = int_1^oo (Theta_D(v) - 1) (v^(s-1) + v^(D/2-s-1)) dv - 1/s - 1/(D/2 - s),
equals pi^(-s) Gamma(s) sum_{n>=1} r_D(n) n^(-s), and Lambda_D(D/2 - s) = Lambda_D(s) (theta(i/v) = sqrt(v) theta(iv)).
Here s is the variable of r_D(n) n^(-s); the record's variable is w = 2s (RH.DLadder: the lines Re w = 1 and D - 1 are
Re s = 1/2 and D/2 - 1/2; the centre Re w = D/2 is Re s = D/4). Checks: D = 2 gives 4 zeta(s) L(s, chi_4), D = 4 gives
8 (1 - 4^(1-s)) zeta(s) zeta(s-1), D = 8 gives 16 (1 - 2^(1-s) + 2^(4-2s)) zeta(s) zeta(s-3).

Measured: (1) on the centre line s = D/4 + it, where Lambda_D is real, the zeros with 0 < t <= T, D from 2 to 36;
(2) the zeros off the line, followed by Newton's method in s as D moves, starting from the known zeros at D = 2, 4, 8.
Run: sage -python epstein_track.py   (writes epstein_track.json beside it)
"""
import json, os, sys, time
import mpmath as mp

mp.mp.dps = 40
HERE = os.path.dirname(os.path.abspath(__file__))
T = 16.0

# Gauss-Legendre nodes on panels of [1, 96]
PANELS = [(1, 1.5), (1.5, 2), (2, 3), (3, 4), (4, 6), (6, 8), (8, 12), (12, 16), (16, 24), (24, 32), (32, 48), (48, 64), (64, 96)]
NG = 36


def gl_nodes(n):
    xs, ws = [], []
    # Legendre roots by Newton
    for i in range(1, n + 1):
        x = mp.cos(mp.pi * (i - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 2):
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


X0, W0 = gl_nodes(NG)
V, W = [], []
for a, b in PANELS:
    for x, w in zip(X0, W0):
        V.append((b - a) / 2 * x + (a + b) / 2)
        W.append((b - a) / 2 * w)
LOGV = [mp.log(v) for v in V]
TH = [1 + 2 * mp.nsum(lambda n: mp.exp(-mp.pi * n * n * v), [1, mp.inf]) for v in V]


class Fam:
    def __init__(self, D):
        self.D = mp.mpf(D)
        self.g = [w * (th ** self.D - 1) for w, th in zip(W, TH)]   # weights times Theta_D - 1

    def Lam(self, s):
        D = self.D
        acc = mp.mpc(0)
        for g, lv in zip(self.g, LOGV):
            acc += g * (mp.exp((s - 1) * lv) + mp.exp((D / 2 - s - 1) * lv))
        return acc - 1 / s - 1 / (D / 2 - s)

    def line(self, t):   # Lambda_D(D/4 + it), real
        D = self.D
        acc = mp.mpf(0)
        for g, lv in zip(self.g, LOGV):
            acc += g * mp.exp((D / 4 - 1) * lv) * mp.cos(t * lv)
        return 2 * acc - (D / 2) / ((D / 4) ** 2 + t * t)


def check():
    out = {}
    s = mp.mpf(2)
    f2 = Fam(2).Lam(s)
    ref2 = mp.pi ** -s * mp.gamma(s) * 4 * mp.zeta(s) * mp.dirichlet(s, [0, 1, 0, -1])
    f4 = Fam(4).Lam(mp.mpf(3))
    ref4 = mp.pi ** -3 * mp.gamma(3) * 8 * (1 - mp.mpf(4) ** (1 - 3)) * mp.zeta(3) * mp.zeta(2)
    s8 = mp.mpc(0.7, 3.1)
    f8 = Fam(8).Lam(s8)
    ref8 = mp.pi ** -s8 * mp.gamma(s8) * 16 * (1 - mp.mpf(2) ** (1 - s8) + mp.mpf(2) ** (4 - 2 * s8)) * mp.zeta(s8) * mp.zeta(s8 - 3)
    out['D2_rel_err'] = float(abs(f2 / ref2 - 1)); out['D4_rel_err'] = float(abs(f4 / ref4 - 1)); out['D8_rel_err'] = float(abs(f8 / ref8 - 1))
    return out


def line_zeros(F, dt=0.04):
    zs, t, prev = [], mp.mpf(0.05), None
    vals = []
    while t <= T:
        v = F.line(t)
        if prev is not None and mp.sign(v) != mp.sign(prev[1]) and v != 0:
            a, b = prev[0], t
            fa = prev[1]
            for _ in range(40):
                m = (a + b) / 2; fm = F.line(m)
                if mp.sign(fm) == mp.sign(fa): a, fa = m, fm
                else: b = m
            zs.append(float((a + b) / 2))
        prev = (t, v)
        t += dt
    return zs


def newton(F, s, it=40):
    for _ in range(it):
        h = mp.mpf(10) ** -12
        f = F.Lam(s)
        df = (F.Lam(s + h) - F.Lam(s - h)) / (2 * h)
        ds = f / df
        s -= ds
        if abs(ds) < mp.mpf(10) ** -18:
            return s, True
    return s, False


def main():
    t0 = time.time()
    res = {'note': __doc__.strip().split('\n')[0], 'T': T, 'check': check()}
    print('check', res['check'], flush=True)
    # D from 2 to 8 by 0.05, with 2 sqrt 2 (Tom: "can we go down to D2, 2 sqrt2, 3, 4, etc as well"), then to 36 by 0.5
    Ds = sorted(set([round(2 + 0.05 * k, 4) for k in range(0, 121)] + [round(8 + 0.5 * k, 4) for k in range(1, 57)] + [float(2 * mp.sqrt(2))]))
    res['line'] = []
    for D in Ds:
        F = Fam(D)
        z = line_zeros(F)
        res['line'].append({'D': round(D, 4), 'zeros_t': z})
        print(f'D={D:.2f} line zeros t<={T}: {len(z)}  {[round(x, 3) for x in z]}', flush=True)
    # off-line tracks: start from the pair from zeta's first zero at D = 4 (s = 1/2 + i 14.1347 and its mirror 3/2 + ...)
    g1 = mp.mpf('14.134725141734693790457')
    tracks = []
    for start_D, s0 in [(4, mp.mpc(0.5, g1)), (8, mp.mpc(0.5, g1))]:
        for direction in (-1, 1):
            D, s, tr = mp.mpf(start_D), s0, []
            step = mp.mpf('0.05')
            while 2 <= D <= 36:
                F = Fam(D)
                s, ok = newton(F, s)
                if not ok:
                    tr.append({'D': float(D), 'fail': True}); break
                tr.append({'D': float(D), 're': float(s.real), 'im': float(s.imag), 'dist_from_line': float(s.real - D / 4)})
                if abs(s.real - D / 4) < mp.mpf('1e-6'):
                    tr[-1]['on_line'] = True
                D += direction * step
                if D > 8: step = mp.mpf('0.25')
            tracks.append({'from_D': start_D, 'dir': direction, 'pts': tr})
            print(f'track from D={start_D} dir {direction}: {len(tr)} points, last {tr[-1]}', flush=True)
    res['tracks'] = tracks
    res['seconds'] = round(time.time() - t0, 1)
    json.dump(res, open(os.path.join(HERE, 'epstein_track.json'), 'w'), indent=1)
    print('done', res['seconds'], 's')


if __name__ == '__main__':
    main()
