"""
Figure: The Ramanujan circle — 14 cuspidal poles on |u| = 1/√2
================================================================
Shows the 14 cuspidal Hashimoto roots on the circle |μ| = √2
(equivalently |u| = 1/√2, equivalently Re(s) = 1/2).
The photon at μ = 1 (real axis) is marked separately.
"""

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import os

# Compute the 14 cuspidal eigenvalues of B₂(167)
# Using the known charpoly factorization
from numpy.polynomial import polynomial as P

# Q_b coefficients (ascending degree)
qb_coeffs = [9, 120, -205, -433, 363, 447, -277, -189, 103, 33, -17, -2, 1]
qb_roots = np.roots(qb_coeffs[::-1])  # numpy wants descending

# Orbit-a roots
qa_roots = np.roots([1, 1, -1])  # T² + T - 1

# All 14 cuspidal eigenvalues
cuspidal = list(qb_roots) + list(qa_roots)

# Hashimoto transform: for each λ, solve μ² - λμ + 2 = 0
# μ = (λ ± √(λ²-8))/2
hashimoto_roots = []
for lam in cuspidal:
    disc = lam**2 - 8
    mu1 = (lam + np.sqrt(disc + 0j)) / 2
    mu2 = (lam - np.sqrt(disc + 0j)) / 2
    hashimoto_roots.append(mu1)
    hashimoto_roots.append(mu2)

fig, ax = plt.subplots(1, 1, figsize=(7, 7))

# Draw the Ramanujan circle |μ| = √2
theta = np.linspace(0, 2*np.pi, 200)
r = np.sqrt(2)
ax.plot(r * np.cos(theta), r * np.sin(theta), 'k-', linewidth=1.5, alpha=0.3,
        label='$|\\mu| = \\sqrt{2}$')

# Plot the 28 Hashimoto roots (14 conjugate pairs)
for mu in hashimoto_roots:
    ax.plot(mu.real, mu.imag, 'o', color='#E53935', markersize=6, zorder=5)

# Mark the photon (Eisenstein) — μ at λ=3: μ² - 3μ + 2 = 0 → μ = 1, 2
ax.plot(1, 0, 's', color='#FFD700', markersize=10, zorder=6, markeredgecolor='black',
        label='Photon ($\\mu = 1$)')
ax.plot(2, 0, 's', color='#FFD700', markersize=10, zorder=6, markeredgecolor='black',
        label='Photon ($\\mu = 2$)')

# Golden orbit-a roots (highlight)
for lam in qa_roots:
    disc = lam**2 - 8
    mu1 = (lam + np.sqrt(disc + 0j)) / 2
    mu2 = (lam - np.sqrt(disc + 0j)) / 2
    ax.plot(mu1.real, mu1.imag, 'D', color='#2196F3', markersize=8, zorder=6,
            markeredgecolor='black')
    ax.plot(mu2.real, mu2.imag, 'D', color='#2196F3', markersize=8, zorder=6,
            markeredgecolor='black')

# Axes
ax.axhline(y=0, color='gray', linewidth=0.5)
ax.axvline(x=0, color='gray', linewidth=0.5)
ax.set_aspect('equal')
ax.set_xlim(-2.2, 2.5)
ax.set_ylim(-2.2, 2.2)
ax.set_xlabel('Re($\\mu$)', fontsize=12)
ax.set_ylabel('Im($\\mu$)', fontsize=12)
ax.set_title('Graph-RH at level 167: all 14 cuspidal poles on $|\\mu| = \\sqrt{2}$\n'
             '(equivalently $|u| = 1/\\sqrt{2}$, equivalently $\\mathrm{Re}(s) = 1/2$)',
             fontsize=11)

# Legend
from matplotlib.lines import Line2D
legend_elements = [
    Line2D([0], [0], marker='o', color='w', markerfacecolor='#E53935',
           markersize=8, label='Orbit-b poles (12 pairs)'),
    Line2D([0], [0], marker='D', color='w', markerfacecolor='#2196F3',
           markersize=8, label='Orbit-a poles (2 pairs, golden)'),
    Line2D([0], [0], marker='s', color='w', markerfacecolor='#FFD700',
           markersize=8, markeredgecolor='black', label='Photon ($\\mu = 1, 2$)'),
    Line2D([0], [0], color='black', linewidth=1.5, alpha=0.3,
           label='$|\\mu| = \\sqrt{2}$ (Ramanujan bound)'),
]
ax.legend(handles=legend_elements, loc='lower left', fontsize=9)

# Annotation
ax.annotate('14 cuspidal = dim $G_2$\n28 poles = dim SO(8)',
            xy=(1.5, -1.8), fontsize=9,
            bbox=dict(boxstyle='round,pad=0.3', facecolor='lightyellow', edgecolor='gray'))

plt.tight_layout()
outdir = os.path.expanduser('~/Projects/New Physics/thesis_final/figures/ch05_brandt/')
plt.savefig(os.path.join(outdir, 'fig_ramanujan_circle.pdf'), bbox_inches='tight', dpi=150)
plt.savefig(os.path.join(outdir, 'fig_ramanujan_circle.png'), bbox_inches='tight', dpi=150)
print("Saved fig_ramanujan_circle.pdf/.png")
