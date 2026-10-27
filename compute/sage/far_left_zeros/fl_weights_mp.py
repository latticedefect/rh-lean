# fl_weights_mp.py -- weights of the zeros whose float64 weight is below resolution (fl_weights.py reliable = False):
# same basis and formula, trapezoid in mpmath (dps 60), M chosen with h * |Im w| <= 1; the top K by crude factor per file.
# v_k = (Bhat(gamma + k Om) + Bhat(gamma - k Om))/2 with Bhat(g) = int bump(u) e^{i g u} du.  Usage: N weights.json K [validate]
import sys, json, math
import mpmath as mp
mp.mp.dps = 60
N = int(sys.argv[1]); W = json.load(open(sys.argv[2])); K = int(sys.argv[3])
L = mp.log(N); L2 = L / 2; DEL = min(L / 4, mp.mpf(1) / 4); OM = 2 * mp.pi / L
def Sx(x):
    if x <= 0: return mp.mpf(0)
    if x >= 1: return mp.mpf(1)
    a = mp.exp(-1 / x); b = mp.exp(-1 / (1 - x)); return a / (a + b)
cache = {}
def grid(M):
    if M not in cache:
        h = L / M; us = [-L2 + i * h for i in range(M + 1)]
        bs = [Sx((L2 - abs(u)) / DEL) for u in us]
        cache[M] = (h, us, bs)
    return cache[M]
def weight(wre, wim):
    M = 2 ** max(12, int(math.ceil(math.log2(float(L) * abs(wim) + 1)) + 1))
    h, us, bs = grid(M)
    gam = mp.mpc(wim, wre - 1.5)
    def Bh(g):
        acc = mp.mpc(0)
        e0 = mp.exp(1j * g * us[0]); st = mp.exp(1j * g * h); e = e0
        for i in range(M + 1):
            if bs[i] != 0: acc += (bs[i] if 0 < i < M else bs[i] / 2) * e
            e *= st
        return acc * h
    v = []
    for k in range(16):
        if k == 0: v.append(Bh(gam))
        else: v.append((Bh(gam + k * OM) + Bh(gam - k * OM)) / 2)
    # A0 in mp (same trapezoid, real)
    if 'A0' not in cache:
        h2, us2, bs2 = grid(4096)
        A = mp.matrix(16, 16)
        for a in range(16):
            for b in range(a, 16):
                s = mp.mpf(0)
                for i in range(4097):
                    if bs2[i] != 0:
                        t = bs2[i] ** 2 * mp.cos(a * OM * us2[i]) * mp.cos(b * OM * us2[i]); s += t if 0 < i < 4096 else t / 2
                A[a, b] = A[b, a] = s * h2
        cache['A0'] = mp.inverse(A)
    vv = mp.matrix(v)
    q = (vv.H * cache['A0'] * vv)[0].real
    return float(mp.log10(q)), M
rows = []
sel = [r for r in W['zeros'] if not r['reliable']]
sel.sort(key=lambda r: -r['log10_crude'])
if len(sys.argv) > 4:  # validation on the dominant reliable zero
    r = [r for r in W['zeros'] if r['reliable']][0]
    lw, M = weight(r['w_re'], r['w_im']); print("validate s = %.2f%+.1fi: mp log10 weight %.4f vs float %.4f (M = %d)" % (r['s_re'], r['w_im'], lw, r['log10_weight'], M), flush=True)
for r in sel[:K]:
    lw, M = weight(r['w_re'], r['w_im'])
    rows.append(dict(w_re=r['w_re'], w_im=r['w_im'], s_re=r['s_re'], log10_weight_mp=lw, log10_weight_float_noise=r['log10_weight'], log10_crude=r['log10_crude'], M=M))
    print("s = %.2f%+.1fi: mp log10 weight %.2f (float noise gave %.2f; crude log10 e^{|b-1/2|L/2} %.2f; M = %d)" % (r['s_re'], r['w_im'], lw, r['log10_weight'], r['log10_crude'], M), flush=True)
json.dump(rows, open(sys.argv[2].replace("weights_", "weights_mp_"), "w"), indent=1)
