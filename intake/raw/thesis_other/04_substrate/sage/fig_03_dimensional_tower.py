# =============================================================================
# fig_03_dimensional_tower.py — Figure: the 8→16→24 dimensional tower
#
# Shows the three cascade rungs with spin/vertex counts, lattices,
# root counts, and McKay correspondence labels.
# =============================================================================

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

fig, ax = plt.subplots(1, 1, figsize=(9, 6))
ax.set_xlim(-1, 10)
ax.set_ylim(-0.5, 7)
ax.axis('off')

# Three rungs as boxes
rung_data = [
    # (y, d, lattice, roots, spins, vertices, su_dim, mckay, color)
    (0.5, 8, r'$E_8$', 240, 3, 4, 8, r'$\mathrm{rank}(E_8)$', '#2980b9'),
    (2.8, 16, r'$E_8 \times E_8$', 480, 7, 8, 48, r'$|2O| \to E_7$', '#e67e22'),
    (5.1, 24, r'Leech $\Lambda_{24}$', 0, 11, 12, 120, r'$|2I| \to E_8$', '#27ae60'),
]

box_w, box_h = 8.5, 1.6

for y, d, lattice, roots, spins, verts, su_dim, mckay, color in rung_data:
    # Box
    rect = mpatches.FancyBboxPatch((0.5, y), box_w, box_h,
                                    boxstyle='round,pad=0.1',
                                    facecolor=color, alpha=0.12,
                                    edgecolor=color, lw=2)
    ax.add_patch(rect)

    # Dimension label (left)
    ax.text(1.0, y + box_h/2, r'$d = %d$' % d,
            fontsize=16, fontweight='bold', va='center', color=color)

    # Lattice
    ax.text(2.8, y + box_h*0.7, lattice, fontsize=11, va='center', color='#333')

    # Root count
    root_str = r'%d roots' % roots if roots > 0 else r'0 roots (rootless)'
    ax.text(2.8, y + box_h*0.3, root_str, fontsize=9, va='center', color='#666')

    # Spin and vertex
    ax.text(5.5, y + box_h*0.75, r'spins $= %d$' % spins, fontsize=10, va='center', color='#333')
    ax.text(5.5, y + box_h*0.45, r'vertices $= %d$' % verts, fontsize=10, va='center', color='#333')

    # Framework ID for spins
    spin_ids = {3: r'$= n_c$', 7: r'$= b$', 11: r'$= \beta_0$'}
    ax.text(6.6, y + box_h*0.75, spin_ids[spins], fontsize=10, va='center', color=color)

    # Framework ID for vertices
    vert_ids = {4: r'$= \sigma_1$', 8: r'$= \mathrm{rank}\,E_8$', 12: r'$= Z_A$'}
    ax.text(6.6, y + box_h*0.45, vert_ids[verts], fontsize=10, va='center', color=color)

    # McKay: dim SU(n) = n²-1
    ax.text(8.2, y + box_h*0.6,
            r'$\dim\mathrm{SU}(%d)$' % spins + '\n' + r'$= %d$' % su_dim,
            fontsize=9, va='center', ha='center', color='#555',
            bbox=dict(boxstyle='round,pad=0.15', fc='white', ec='#ccc', lw=0.5))
    ax.text(8.2, y + box_h*0.15, mckay, fontsize=8, va='center', ha='center', color=color)

# Arrows between rungs
for y_bot, y_top in [(0.5 + box_h, 2.8), (2.8 + box_h, 5.1)]:
    ax.annotate('', xy=(4.5, y_top), xytext=(4.5, y_bot),
                arrowprops=dict(arrowstyle='->', color='gray', lw=1.5))

# Gravity label (between the arrows, left side)
ax.text(0.1, 3.8, r'gravity compresses $\downarrow$', fontsize=9,
        color='gray', ha='center', rotation=90)

# Title
ax.set_title(r'The dimensional tower: $d = 8k$ cascade', fontsize=14, pad=15)

# Bottom note
ax.text(4.75, -0.3,
        r'$\alpha^{-1} = Z_A^2 - b = 144 - 7 = 137$'
        r'  (8D cavity $-$ 16D frustration)',
        fontsize=10, ha='center', color='#555',
        bbox=dict(boxstyle='round,pad=0.3', fc='#f8f8f8', ec='#ddd'))

plt.tight_layout()
fig.savefig('/Users/tbids/Projects/New Physics/thesis_final/figures/ch04_substrate/fig_dimensional_tower.pdf',
            dpi=300, bbox_inches='tight')
print("Saved fig_dimensional_tower.pdf")
plt.close()
