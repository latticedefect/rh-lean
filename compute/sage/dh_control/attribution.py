"""
attribution.py -- for the negative direction of the window form, split the explicit-formula zero side
   W(g) = sum_{line zeros} 2 ghat(gamma)^2 + sum_{off-line pairs} 4 Re ghat(gamma + i delta)^2  (- Pole handled: W = Q + Pole)
for the unit-norm eigenvector g of the most negative eigenvalue; the line part is >= 0, so a negative W(g) can only come from the off-line zeros.
Usage: sage -python attribution.py DH_HF N oc   |   sage -python attribution.py B0.5 N cosine
"""
import sys, json, math
import numpy as np
import jw_copy as jw
import fl_windows as fw, funcs
what = sys.argv[1]; N = int(sys.argv[2])
R = funcs.build(60)
if what == 'DH_HF':
    nm = 'DH'; kind = 'hf'; fw.HF['omega_c'] = float(sys.argv[3]); Z = json.load(open('zeros_DH.json'))
else:
    nm = what; kind = sys.argv[3]; Z = json.load(open('zeros_%s.json' % what))
L = math.log(N)
win = fw.make_window(L, kind, 'hi')
Q = fw.arch(win, R[nm]['arch']) - fw.comb(win, [float(x) for x in R[nm]['lam']], N)
Wm = Q + (win.pole if R[nm]['pole'] else 0)
ev, V = jw.geig(Wm, win.Nm)
v = V[:, 0]
print('%s N=%d %s: lowest eigenvalue of W = %.6g (Rayleigh quotient, unit L2 norm)' % (nm, N, kind, ev[0]))
g = v @ win.G           # grid values of the unit-norm eigenfunction (G rows are normalised basis on win.w)
w = win.w; h = win.h
def ghat(tau): return h * np.sum(g * np.cos(tau * w))
line = 0.0; off = 0.0; offlist = []
for gm in Z['line_zeros']:
    line += 2 * (ghat(gm) ** 2).real
for (b, gm, m) in Z['offline_right_halfplane']:
    c = 4 * (ghat(gm + 1j * (b - 0.5)) ** 2).real
    off += c; offlist.append((b, gm, c))
print('  zero side (zeros with Im <= %g): line zeros %.6g + off-line %.6g = %.6g   vs eigenvalue %.6g' % (Z['H'], line, off, line + off, ev[0]))
for (b, gm, c) in offlist: print('    off-line pair beta=%.4f gamma=%.3f contributes %.6g' % (b, gm, c))
# frequency content
tt = np.linspace(0, 130, 2601)
gh = np.array([ghat(t) for t in tt]) ** 2
k = int(np.argmax(gh)); print('  |ghat|^2 peaks at tau = %.2f' % tt[k])
