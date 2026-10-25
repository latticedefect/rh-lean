"""
Figure: Velocity spectrum — five latitudes on the Kerr horizon
================================================================
Clean layout: sphere cross-section on the left, staggered labels
on the right with leader lines. No overlap.
"""

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as FancyArrowPatch
import numpy as np
import os

fig, (ax_sphere, ax_labels) = plt.subplots(1, 2, figsize=(11, 6),
    gridspec_kw={'width_ratios': [1, 1.2]})

R = 2.0

# Draw horizon sphere
theta_full = np.linspace(0, 2*np.pi, 200)
ax_sphere.plot(R * np.cos(theta_full), R * np.sin(theta_full), 'k-', linewidth=1.5, alpha=0.3)

# [111] time axis
ax_sphere.annotate('', xy=(0, 2.5), xytext=(0, -2.5),
                   arrowprops=dict(arrowstyle='->', color='black', lw=1.5))
ax_sphere.text(0.15, 2.4, '[111] time', fontsize=9, ha='left')

# Latitudes — use visual angles spread for clarity
visual_data = [
    (0.0,    32, '#9E9E9E', 3),    # poles
    (30.0,    6, '#2196F3', 3),    # v²=1/5
    (54.74,  60, '#4CAF50', 12),   # v²=1/2 (magic angle)
    (70.0,   96, '#E53935', 14),   # v²=4/5
    (90.0,    6, '#FF9800', 3),    # v²=1 (equator)
]

for theta_deg, count, color, n_dots in visual_data:
    theta_rad = np.radians(theta_deg)
    y = R * np.cos(theta_rad)
    x_half = R * np.sin(theta_rad)

    if x_half > 0.05:
        ax_sphere.plot([-x_half, x_half], [y, y], '-', color=color, linewidth=2.5, alpha=0.8)
        # Southern mirror (faded)
        ax_sphere.plot([-x_half, x_half], [-y, -y], '-', color=color, linewidth=1.5, alpha=0.15)
        # Dots on the latitude
        x_dots = np.linspace(-x_half * 0.85, x_half * 0.85, n_dots)
        for xd in x_dots:
            ax_sphere.plot(xd, y, 'o', color=color, markersize=3.5, alpha=0.7)
    else:
        ax_sphere.plot(0, y, 'o', color=color, markersize=7)

# Magic angle arc
theta_magic = np.radians(54.74)
arc_t = np.linspace(0, theta_magic, 30)
arc_r = 1.2
ax_sphere.plot(arc_r * np.sin(arc_t), arc_r * np.cos(arc_t), '--',
               color='#2E7D32', linewidth=1, alpha=0.6)
ax_sphere.text(0.85, 1.0, '54.7°', fontsize=8, color='#2E7D32')

ax_sphere.set_xlim(-2.8, 2.8)
ax_sphere.set_ylim(-2.8, 2.8)
ax_sphere.set_aspect('equal')
ax_sphere.axis('off')

# ─── Right panel: staggered labels ──────────────────────────────────────
ax_labels.axis('off')
ax_labels.set_xlim(0, 10)
ax_labels.set_ylim(-3.5, 3.5)

label_data = [
    (2.8,  '0',   32, 'Neutral spinors (time core, poles)',
     '#9E9E9E', '$\\mathbb{Q}$'),
    (1.8,  '1/5',  6, 'Diagonal axes $\\pm[110], \\pm[101], \\pm[011]$',
     '#2196F3', '$\\mathbb{Q}(\\sqrt{5})$'),
    (0.5,  '1/2', 60, '60 leptoquarks — magic angle = critical line',
     '#4CAF50', '$\\mathbb{Q}(\\sqrt{2})$'),
    (-0.8, '4/5', 96, 'Colored matter spinors',
     '#E53935', '$\\mathbb{Q}(\\sqrt{5})$'),
    (-2.0, '1',    6, 'Equatorial axes ($v = c$)',
     '#FF9800', '$\\mathbb{Q}(\\sqrt{2})$'),
]

for y_pos, v2, count, desc, color, field in label_data:
    # Colored bar
    ax_labels.barh(y_pos, count / 12.0, height=0.45, left=0.3,
                   color=color, edgecolor='black', linewidth=0.5, alpha=0.85)
    # v² label
    ax_labels.text(0.0, y_pos, f'$v^2 = {v2}$', fontsize=10, ha='right', va='center',
                   fontweight='bold', color=color)
    # Count
    ax_labels.text(0.5 + count/24.0, y_pos, str(count), fontsize=11, ha='center',
                   va='center', fontweight='bold', color='white' if count >= 30 else 'black')
    # Description
    ax_labels.text(count/12.0 + 0.6, y_pos + 0.05, desc, fontsize=8, ha='left', va='center')
    # Coxeter field
    ax_labels.text(count/12.0 + 0.6, y_pos - 0.2, field, fontsize=7, ha='left',
                   va='center', color='gray', fontstyle='italic')

# Annotations
ax_labels.text(0.3, -2.8,
    '+ 40 dark roots ($D_5$, off horizon)\n'
    'Total: 200 + 40 = 240 = $|\\Phi(E_8)|$\n'
    '$\\sum v^2 = 114 = Z_B \\cdot m_6 = 6 \\times 19$',
    fontsize=8,
    bbox=dict(boxstyle='round,pad=0.3', facecolor='lightyellow', edgecolor='gray'))

ax_labels.text(5.5, -2.8,
    '$\\mathbb{Q}(\\sqrt{5})$: $6 + 96 = 102$\n'
    '$\\mathbb{Q}(\\sqrt{2})$: $60 + 6 = 66$\n'
    '$102 + 66 = 168 = |\\mathrm{Aut(Fano)}|$',
    fontsize=8,
    bbox=dict(boxstyle='round,pad=0.3', facecolor='white', edgecolor='gray'))

fig.suptitle('Velocity spectrum: five crystallographic latitudes on the 8D Kerr horizon',
             fontsize=12, fontweight='bold', y=0.98)

plt.tight_layout()
outdir = os.path.expanduser('~/Projects/New Physics/thesis_final/figures/ch05_brandt/')
plt.savefig(os.path.join(outdir, 'fig_velocity_spectrum.pdf'), bbox_inches='tight', dpi=150)
plt.savefig(os.path.join(outdir, 'fig_velocity_spectrum.png'), bbox_inches='tight', dpi=150)
print("Saved fig_velocity_spectrum.pdf/.png")
