# fl_weights.py -- P4: single-zero weight on the cosine span (M = 16) of dual_remainder, max_V |ghat(gamma)|^2/||g||^2
# = v^H A0^{-1} v, v_k = ghat_k(gamma) = int g_k(u) e^{i gamma u} du, gamma = -i(rho - 1/2), rho = (2 - Re w) + i Im w.
# Basis as dr_zeroside.py / dr_forms.py: g_k(u) = cos(k 2pi u/L) * Sx((L/2 - |u|)/Delta), L = log N, Delta = min(L/4, 1/4).
# numpy float64 with log scaling: ghat = e^{b L/2} int g e^{i t u} e^{-b (u + L/2)} du, b = Re w - 3/2.
# Weights with |v|/int|g ker| < 1e-12 are float noise (flag reliable = False); the dominant zero is taken among reliable ones.
# Usage: sage -python fl_weights.py N out.json zeros1.json [zeros2.json ...]   (MF2 = 17 trapezoid)
import sys, json, math, numpy as np
N = int(sys.argv[1]); outfn = sys.argv[2]; files = sys.argv[3:]
L = math.log(N); L2 = L / 2; DEL = min(L / 4, 0.25); OM = 2 * math.pi / L
MF = 2 ** 17; u = np.linspace(-L2, L2, MF + 1); h = L / MF
def Sx(x):
    x = np.asarray(x, float); out = np.where(x >= 1, 1.0, 0.0)
    m = (x > 0) & (x < 1); xm = x[m]; a = np.exp(-1 / xm); b = np.exp(-1 / (1 - xm)); out[m] = a / (a + b); return out
bump = Sx((L2 - np.abs(u)) / DEL)
G = np.array([np.cos(k * OM * u) * bump for k in range(16)])          # 16 x (MF+1)
wt = np.full(MF + 1, h); wt[0] = wt[-1] = h / 2
A0 = (G * wt) @ G.T
A0i = np.linalg.inv(A0)
res = dict(N=N, L=L, A0_00=A0[0, 0], A0_01=A0[0, 1], A0_cond=float(np.linalg.cond(A0)), zeros=[])
for fn in files:
    Z = json.load(open(fn))
    for z in Z['zeros']:
        wre, wim = z['w_re'], z['w_im']
        b = wre - 1.5; t = wim
        ker = np.exp(1j * t * u - b * (u + L2))                      # |ker| <= 1
        v = (G * (wt * ker)) @ np.ones(1) if False else (G * wt) @ ker
        scale_mag = float(np.sum(np.abs(G[0]) * wt * np.abs(ker)))
        q = float(np.real(np.conj(v) @ A0i @ v))
        log10w = b * L / math.log(10) + (math.log10(q) if q > 0 else float('-inf'))
        res['zeros'].append(dict(src=fn, w_re=wre, w_im=wim, s_re=2 - wre, beta_minus_half=abs(2 - wre - 0.5),
                                 log10_crude=abs(1.5 - wre) * L / 2 / math.log(10), log10_weight=log10w,
                                 cancellation=float(np.max(np.abs(v)) / scale_mag) if scale_mag > 0 else None))
for r in res['zeros']: r['reliable'] = bool(r['cancellation'] is not None and r['cancellation'] >= 1e-12)   # float64 trapezoid: |v|/int|g ker| below 1e-12 is noise
res['zeros'].sort(key=lambda r: (not r['reliable'], -r['log10_weight']))
json.dump(res, open(outfn, 'w'), indent=1)
print("N = %d, L = %.10f, A0[0,0] = %.15f, A0[0,1] = %.15f, cond %.2e" % (N, L, A0[0, 0], A0[0, 1], res['A0_cond']))
for r in res['zeros'][:8]:
    print("  s = %.2f%+.1fi  w = %.4f%+.2fi  log10 weight %.2f (weight %.2e)  log10 e^{|b-1/2|L/2} %.2f  %s" % (
        r['s_re'], r['w_im'], r['w_re'], r['w_im'], r['log10_weight'], 10 ** min(r['log10_weight'], 300), r['log10_crude'], 'reliable' if r['reliable'] else 'BELOW FLOAT RESOLUTION'))
