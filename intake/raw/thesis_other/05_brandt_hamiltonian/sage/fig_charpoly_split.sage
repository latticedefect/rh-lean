"""
Figure: Eigenvalue spectrum of B₂(167) — the three sectors
============================================================
All 15 eigenvalues on a number line, color-coded by charpoly factor.
The Ramanujan bound ±2√2 marked. This IS the 15 = 1 + 2 + 12 split.
"""

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import os

# Compute eigenvalues
# Photon: λ = 3
photon = [3.0]

# Orbit-a: roots of T² + T - 1
phi = (1 + np.sqrt(5)) / 2
orbit_a = [1/phi, -phi]  # ≈ 0.618, -1.618

# Orbit-b: roots of Q_b(T)
qb_coeffs_desc = [1, -2, -17, 33, 103, -189, -277, 447, 363, -433, -205, 120, 9]
orbit_b = sorted(np.roots(qb_coeffs_desc).real)

fig, ax = plt.subplots(1, 1, figsize=(11, 3.5))

# Ramanujan bound region
ram = 2 * np.sqrt(2)
ax.axvspan(-ram, ram, alpha=0.06, color='gray')
ax.axvline(-ram, color='gray', linewidth=1, linestyle='--', alpha=0.5)
ax.axvline(ram, color='gray', linewidth=1, linestyle='--', alpha=0.5)

# Plot eigenvalues as stems
for lam in orbit_b:
    ax.plot(lam, 0, 'o', color='#E53935', markersize=9, zorder=5,
            markeredgecolor='#B71C1C', markeredgewidth=0.8)
for lam in orbit_a:
    ax.plot(lam, 0, 'D', color='#2196F3', markersize=11, zorder=6,
            markeredgecolor='#0D47A1', markeredgewidth=1)
ax.plot(photon[0], 0, '*', color='#FFD700', markersize=18, zorder=7,
        markeredgecolor='#F57F17', markeredgewidth=1)

# Axis
ax.axhline(0, color='black', linewidth=0.8)
ax.set_xlim(-3.2, 3.5)
ax.set_ylim(-0.8, 1.2)
ax.set_yticks([])
ax.spines['top'].set_visible(False)
ax.spines['right'].set_visible(False)
ax.spines['left'].set_visible(False)
ax.set_xlabel('Eigenvalue $\\lambda$', fontsize=12)

# Labels
ax.annotate('$\\lambda = 3$\nPhoton', xy=(3, 0), xytext=(3, 0.65),
            fontsize=10, ha='center', color='#F57F17', fontweight='bold',
            arrowprops=dict(arrowstyle='->', color='#F57F17', lw=1.5))

ax.annotate('$1/\\varphi$', xy=(1/phi, 0), xytext=(1/phi, 0.55),
            fontsize=9, ha='center', color='#0D47A1',
            arrowprops=dict(arrowstyle='->', color='#0D47A1', lw=1.2))
ax.annotate('$-\\varphi$', xy=(-phi, 0), xytext=(-phi, 0.55),
            fontsize=9, ha='center', color='#0D47A1',
            arrowprops=dict(arrowstyle='->', color='#0D47A1', lw=1.2))

# Ramanujan bound labels
ax.text(ram + 0.05, -0.45, '$2\\sqrt{2}$', fontsize=9, color='gray')
ax.text(-ram - 0.25, -0.45, '$-2\\sqrt{2}$', fontsize=9, color='gray')
ax.text(0, -0.55, 'Ramanujan bound: $|\\lambda_{\\mathrm{cusp}}| \\leq 2\\sqrt{q}$',
        fontsize=8, ha='center', color='gray', fontstyle='italic')

# Mass gap
ax.annotate('', xy=(ram, -0.25), xytext=(3, -0.25),
            arrowprops=dict(arrowstyle='<->', color='#2E7D32', lw=1.5))
ax.text((ram + 3)/2, -0.35, '$\\Delta > 0$', fontsize=9, ha='center',
        color='#2E7D32', fontweight='bold')

# Legend
from matplotlib.lines import Line2D
legend_elements = [
    Line2D([0], [0], marker='*', color='w', markerfacecolor='#FFD700',
           markersize=14, markeredgecolor='#F57F17', label='Photon ($T-3$, dim 1)'),
    Line2D([0], [0], marker='D', color='w', markerfacecolor='#2196F3',
           markersize=9, markeredgecolor='#0D47A1', label='Golden ($T^2+T-1$, dim 2)'),
    Line2D([0], [0], marker='o', color='w', markerfacecolor='#E53935',
           markersize=8, markeredgecolor='#B71C1C', label='Matter ($Q_b$, dim 12, Gal $= S_{12}$)'),
]
ax.legend(handles=legend_elements, loc='upper left', fontsize=8.5, framealpha=0.9)

ax.set_title('Eigenvalue spectrum of $B_2(167)$:  $15 = 1 + 2 + 12$  '
             '(photon + golden + wild matter)', fontsize=11, pad=8)

plt.tight_layout()
outdir = os.path.expanduser('~/Projects/New Physics/thesis_final/figures/ch05_brandt/')
plt.savefig(os.path.join(outdir, 'fig_charpoly_split.pdf'), bbox_inches='tight', dpi=150)
plt.savefig(os.path.join(outdir, 'fig_charpoly_split.png'), bbox_inches='tight', dpi=150)
print("Saved fig_charpoly_split.pdf/.png")
