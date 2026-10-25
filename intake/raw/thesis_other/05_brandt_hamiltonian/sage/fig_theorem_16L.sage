"""
Figure: Theorem 1.6.L — six conditions forcing p = 167
========================================================
Side-by-side comparison: 167 passes all six, 163 fails all six.
"""

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import os

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12, 5), sharey=True)

conditions = [
    'C1\nCrystallographic\np ≡ 11 mod 12',
    'C2\nClass number\nh(−p) = 11 = β₀',
    'C3\nGolden sector\nT²+T−1 | charpoly',
    'C4\nWild matter\nGal(Q_b) = S₁₂',
    'C5\nGauge dim\ngenus = 14 = dim G₂',
    'C6\nCavity lock\nNB₆ = 144 = Z_A²',
]

# 167 values (what the condition actually gives)
vals_167 = ['11', '11', '✓', 'S₁₂', '14', '144']
# 163 values (what 163 gives instead)
vals_163 = ['7', '1', '✗', '[1,5,7]', '13', '117']

x = np.arange(len(conditions))

# Left panel: p = 167 — all green
bars1 = ax1.bar(x, [1]*6, color='#4CAF50', edgecolor='#2E7D32', linewidth=1.5, width=0.7)
for i, (bar, val) in enumerate(zip(bars1, vals_167)):
    ax1.text(bar.get_x() + bar.get_width()/2, 0.5, val,
             ha='center', va='center', fontsize=13, fontweight='bold', color='white')
    ax1.text(bar.get_x() + bar.get_width()/2, 1.05, '✓',
             ha='center', va='bottom', fontsize=16, color='#2E7D32')

ax1.set_xticks(x)
ax1.set_xticklabels(conditions, fontsize=7.5, ha='center')
ax1.set_ylim(0, 1.3)
ax1.set_yticks([])
ax1.set_title('p = 167  (vacuum prime)\n6/6 satisfied', fontsize=13, fontweight='bold',
              color='#2E7D32')
ax1.spines['top'].set_visible(False)
ax1.spines['right'].set_visible(False)
ax1.spines['left'].set_visible(False)

# Right panel: p = 163 — all red
bars2 = ax2.bar(x, [1]*6, color='#FFCDD2', edgecolor='#C62828', linewidth=1.5, width=0.7)
for i, (bar, val) in enumerate(zip(bars2, vals_163)):
    ax2.text(bar.get_x() + bar.get_width()/2, 0.5, val,
             ha='center', va='center', fontsize=13, fontweight='bold', color='#B71C1C')
    ax2.text(bar.get_x() + bar.get_width()/2, 1.05, '✗',
             ha='center', va='bottom', fontsize=16, color='#B71C1C')

ax2.set_xticks(x)
ax2.set_xticklabels(conditions, fontsize=7.5, ha='center')
ax2.set_ylim(0, 1.3)
ax2.set_yticks([])
ax2.set_title('p = 163  (Heegner predecessor)\n0/6 satisfied', fontsize=13, fontweight='bold',
              color='#B71C1C')
ax2.spines['top'].set_visible(False)
ax2.spines['right'].set_visible(False)
ax2.spines['left'].set_visible(False)

fig.suptitle('Theorem 1.6.L — Six independent conditions converge at p = 167 alone',
             fontsize=14, fontweight='bold', y=1.02)

plt.tight_layout()
outdir = os.path.expanduser('~/Projects/New Physics/thesis_final/figures/ch05_brandt/')
plt.savefig(os.path.join(outdir, 'fig_theorem_16L.pdf'), bbox_inches='tight', dpi=150)
plt.savefig(os.path.join(outdir, 'fig_theorem_16L.png'), bbox_inches='tight', dpi=150)
print("Saved fig_theorem_16L.pdf/.png")
