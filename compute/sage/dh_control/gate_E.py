"""
gate_E.py -- explicit-formula gate.  For function F with zero list {rho} (all zeros with 0 < Im <= H, both members 1/2 +- delta of an off-line pair),
test g(w) = cos(pi w/L)^8 cos(omega w) on |w| < L/2 (L = log N):
   LHS = sum_{rho: Im>0} 2 Re[ ghat(tau_rho)^2 ],  tau_rho = Im rho - i (Re rho - 1/2),  ghat(tau) = int g cos(tau w) dw  (+ real-axis zeros if any)
   RHS = Pole + Arch - Comb  from fl_windows machinery (same code path as the window forms), un-normalised by ||g||^2.
Usage: sage -python gate_E.py NAME N omega
"""
import sys, json, math
import numpy as np
import jw_copy as jw
import fl_windows as fw
import funcs

name = sys.argv[1]; N = int(sys.argv[2]); omega = float(sys.argv[3])
p = int(sys.argv[4]) if len(sys.argv) > 4 else 8
zf = {'DH': 'zeros_DH.json', 'B3': 'zeros_B3.json', 'B0.5': 'zeros_B0.5.json', 'zK20': 'zeros_ZK.json', 'L2_20': 'zeros_L2.json'}
L = math.log(N)

def basis_gate(Lx, kind):
    if kind == 'gate':
        return [lambda w: np.where(np.abs(w) < Lx / 2, np.cos(np.pi * w / Lx) ** p, 0.0) * np.cos(omega * w)], ['g']
    return fw._basis_orig(Lx, kind)
jw.basis = basis_gate

R = funcs.build(60)
if name == 'zeta':
    import mpmath as mp
    mp.mp.dps = 20
    zl = [float(mp.zetazero(k).imag) for k in range(1, 400)]
    zeros = [(0.5, g) for g in zl]; H = zl[-1]
    note = ''
else:
    Z = json.load(open(zf[name])); H = Z['H']
    zeros = [(0.5, g) for g in Z['line_zeros']]
    for (b, g, m) in Z['offline_right_halfplane']:
        zeros += [(b, g), (1 - b, g)]
    real_axis = Z.get('real_axis_zeros', [])
    note = ' (offline pairs: %d)' % len(Z['offline_right_halfplane'])

win = fw.make_window(L, 'gate', 'hi')
sc = float(win.scale[0])
w = np.linspace(0, L / 2, 20001)
gw = np.cos(np.pi * w / L) ** p * np.cos(omega * w)
def ghat(tau):
    # 2 int_0^{L/2} g cos(tau w) dw, Simpson
    from scipy.integrate import simpson
    return 2 * simpson(gw * np.cos(tau * w), x=w)
S = 0.0; tail = 0.0; Soff = 0.0
for (b, g) in zeros:
    tau = g - 1j * (b - 0.5)
    c = 2 * (ghat(tau) ** 2).real
    S += c
    if abs(b - 0.5) > 1e-8: Soff += c
    if g > H - 10: tail += abs(c)
if name != 'zeta' and real_axis:
    for b in real_axis:
        S += (ghat(-1j * (b - 0.5)) ** 2).real * 1.0   # real zero beta: tau = -i(beta-1/2); (rho and 1-rho counted by caller)
spec = R[name]['arch']; lam = [float(x) for x in R[name]['lam']]
Q = fw.arch(win, spec) - fw.comb(win, lam, N)
pole = win.pole if R[name]['pole'] else 0 * win.pole
RHS = (Q + pole)[0, 0] * sc ** 2
print('%-6s N=%d omega=%.2f: zero side (zeros Im<=%.0f)%s = %.10e ; Pole+Arch-Comb = %.10e ; diff = %.3e ; rel = %.2e ; (|top-10 band terms| %.1e)' % (
      name, N, omega, H, note, S, RHS, S - RHS, abs(S - RHS) / max(abs(RHS), abs(S), 1e-300), tail))
print('   off-line zeros contribute %.6e of the zero side (line zeros: %.6e)' % (Soff, S - Soff))
print('   parts: pole %.6e  arch %.6e  comb %.6e (unnormalised)' % ((pole[0, 0] * sc ** 2), (fw.arch(win, spec))[0, 0] * sc ** 2, fw.comb(win, lam, N)[0, 0] * sc ** 2))
