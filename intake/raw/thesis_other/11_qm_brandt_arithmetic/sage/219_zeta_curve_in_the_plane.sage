"""Receipt 219: the image curve of zeta in the complex plane, 2026-09-10.

Tom (2026-09-10): "draw the zeta function in a complex plane with one axis the number line -
it draws out first a small curve, then a few curves (orbits) then it jumps and switches."
Plotted: t -> zeta(1/2 + it) as a curve in C, against t -> zeta(2 + it) for contrast.
"""

from sage.all import *
import json
from pathlib import Path
from mpmath import mp, zeta as mpzeta, mpc, zetazero
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

mp.dps = 25
res = {}
outp = Path('_out/219_zeta_curve_in_the_plane.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print('  ' + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

def curve(sigma, t0, t1, N):
    ts = np.linspace(float(t0), float(t1), N)
    zs = [mpzeta(mpc(sigma, float(t))) for t in ts]
    return ts, np.array([float(z.real) for z in zs]), np.array([float(z.imag) for z in zs])

# first ten nontrivial zeros
zer = [float(zetazero(k).imag) for k in range(1, 11)]
rec('A1_first_ten_zero_heights', [float(round(float(z), 6)) for z in zer])

fig, axes = plt.subplots(1, 3, figsize=(16, 5.2))

# --- panel A: the opening arc, t in [0, 14.2] ---
ts, xs, ys = curve(0.5, 0.1, 14.2, 1400)
sc = axes[0].scatter(xs, ys, c=ts, s=2, cmap='viridis')
axes[0].plot(0, 0, 'r+', ms=14, mew=2)
axes[0].set_title(r'$\zeta(\frac{1}{2}+it)$,  $t\in[0,\,14.2]$' + '\nthe opening curve, ending at the first zero')
plt.colorbar(sc, ax=axes[0], label='t')

# --- panel B: the loops, t in [0, 50] ---
ts, xs, ys = curve(0.5, 0.1, 50, 6000)
sc = axes[1].scatter(xs, ys, c=ts, s=1.2, cmap='viridis')
axes[1].plot(0, 0, 'r+', ms=14, mew=2)
for z in zer:
    axes[1].plot(0, 0, 'r+', ms=14, mew=2)
axes[1].set_title(r'$\zeta(\frac{1}{2}+it)$,  $t\in[0,\,50]$' + '\nloops; each pass through the origin (+) is a zero')
plt.colorbar(sc, ax=axes[1], label='t')

# --- panel C: contrast, sigma = 2 (where the Euler product converges) ---
ts, xs, ys = curve(2.0, 0.1, 50, 3000)
sc = axes[2].scatter(xs, ys, c=ts, s=1.2, cmap='plasma')
axes[2].plot(0, 0, 'r+', ms=14, mew=2)
axes[2].set_title(r'$\zeta(2+it)$,  $t\in[0,\,50]$' + '\nwhere the product converges: never reaches 0')
plt.colorbar(sc, ax=axes[2], label='t')

for ax in axes:
    ax.axhline(0, color='0.85', lw=0.7); ax.axvline(0, color='0.85', lw=0.7)
    ax.set_xlabel('Re'); ax.set_ylabel('Im'); ax.set_aspect('equal', adjustable='datalim')
fig.tight_layout()
fig.savefig('_out/219_zeta_curve_in_the_plane.png', dpi=140)
rec('B1_figure', '_out/219_zeta_curve_in_the_plane.png')

# how far does zeta(2+it) stay from the origin?
ts, xs, ys = curve(2.0, 0.1, 200, 4000)
r = np.sqrt(xs**2 + ys**2)
rec('C1_min_modulus_on_sigma_2_to_t200', float(r.min()))
rec('C2_lower_bound_zeta(4)/zeta(2)', float(RealField(80)(zeta(4)/zeta(2))))
rec('C3_bound_respected', bool(r.min() >= float(RealField(80)(zeta(4)/zeta(2))) - 1e-12))

# winding: count origin passes on the critical line up to t = 50
rec('D1_zeros_below_50', int(len([z for z in zer if z < 50])))
rec('D2_note', 'each origin crossing on the critical line is a nontrivial zero; '
               'on sigma=2 the curve never encircles or reaches the origin')
