# =============================================================================
# fig_02_bpt_orbits.py — Figure: BPT orbit radii at extremal Kerr
#
# Shows the four distinct circular-orbit radii {1,2,4,9}M with their
# framework constant identifications and orbital frequencies.
# Run with python3 (not sage — avoids RealLiteral PDF issues).
# =============================================================================

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

fig, ax = plt.subplots(1, 1, figsize=(8, 5))

# The four BPT radii
radii = [1, 2, 4, 9]
labels = [
    r'$r_+ = M$' + '\n' + r'horizon',
    r'$r = 2M$' + '\n' + r'ergosphere ($\sigma_1^{(b)}$)',
    r'$r = 4M$' + '\n' + r'retro photon ($\sigma_1$)',
    r'$r = 9M$' + '\n' + r'retro ISCO ($n_c^2$)',
]
colors = ['#2c3e50', '#e67e22', '#2980b9', '#27ae60']

# Draw concentric arcs to represent orbits
theta = np.linspace(0, 2*np.pi, 200)
for i, (r, label, color) in enumerate(zip(radii, labels, colors)):
    x = r * np.cos(theta)
    y = r * np.sin(theta)
    ax.plot(x, y, '-', color=color, lw=2.0, alpha=0.7)

# Mark the radii on the positive x-axis
for i, (r, label, color) in enumerate(zip(radii, labels, colors)):
    ax.plot(r, 0, 'o', ms=10, color=color, zorder=5, markeredgecolor='k', markeredgewidth=1)

# Labels with frequencies
freq_labels = [
    (1, 0.8, r'$r=M$: horizon' + '\n' + r'$\Omega_+ M = 1/2$', '#2c3e50'),
    (2, 1.8, r'$r=2M$: ergosphere' + '\n' + r'$= \sigma_1^{(b)}M$', '#e67e22'),
    (4, 3.5, r'$r=4M$: retro photon' + '\n' + r'$= \sigma_1 M$' + '\n' +
             r'$\Omega_- = 1/b$, $\Omega_+ = 1/n_c^2$', '#2980b9'),
    (9, 6.5, r'$r=9M$: retro ISCO' + '\n' + r'$= n_c^2 M$' + '\n' +
             r'$\Omega_- = 1/26$, $\Omega_+ = 1/28$', '#27ae60'),
]

for r, y_off, text, color in freq_labels:
    ax.annotate(text, xy=(r, 0), xytext=(r + 0.3, y_off),
                fontsize=8.5, color=color, va='bottom',
                arrowprops=dict(arrowstyle='->', color=color, lw=0.8))

# Central BH marker
ax.plot(0, 0, '*', ms=15, color='k', zorder=6)
ax.annotate('extremal Kerr\n$a = M$', xy=(0, 0), xytext=(-4, -3),
            fontsize=9, ha='center', style='italic',
            arrowprops=dict(arrowstyle='->', color='gray', lw=0.8))

# Gap annotation: 9 - 1 = 8 = rank E₈
ax.annotate('', xy=(9, -1.5), xytext=(1, -1.5),
            arrowprops=dict(arrowstyle='<->', color='gray', lw=1.2))
ax.text(5, -2.0, r'gap $= 9 - 1 = 8 = \mathrm{rank}(E_8)$',
        ha='center', fontsize=9, color='gray')

# Period annotations
ax.text(7.5, -4, r'Periods $\hat{T} = x^{3/2}+1$:' + '\n' +
        r'$\hat{T}(1)=2$, $\hat{T}(4)=9=n_c^2$, $\hat{T}(9)=28=\dim\mathrm{SO}(8)$',
        fontsize=8.5, ha='center', color='#555',
        bbox=dict(boxstyle='round,pad=0.3', facecolor='#f0f0f0', edgecolor='#ccc'))

ax.set_xlim(-10.5, 12)
ax.set_ylim(-5, 10.5)
ax.set_aspect('equal')
ax.set_xlabel(r'$x / M$', fontsize=12)
ax.set_ylabel(r'$y / M$', fontsize=12)
ax.set_title(r'BPT orbit radii at extremal Kerr ($a = M$)', fontsize=12, pad=10)

plt.tight_layout()
fig.savefig('/Users/tbids/Projects/New Physics/thesis_final/figures/ch04_substrate/fig_bpt_orbits.pdf',
            dpi=300, bbox_inches='tight')
print("Saved fig_bpt_orbits.pdf")
plt.close()
