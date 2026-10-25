# =============================================================================
# fig_01_extremality_golden.sage — Figure: golden extremality at d=8
#
# Plots the extremality discriminant D(d) = d-3 and marks the golden value D=5
# at d=8. Shows the cascade dimensions {8,16,24} and comparison d=5.
# =============================================================================

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

fig, ax = plt.subplots(1, 1, figsize=(7, 4.5))

# Continuous curve
d_cont = np.linspace(4, 33, 200)
D_cont = d_cont - 3
ratio_cont = 1.0 / np.sqrt(D_cont)

ax.plot(d_cont, ratio_cont, 'k-', lw=1.5, alpha=0.4, label=r'$r_+/a = 1/\sqrt{d-3}$')

# Golden line
golden_val = float(1.0 / np.sqrt(5))
ax.axhline(golden_val, color='goldenrod', ls='--', lw=1.2, alpha=0.7,
           label=r'$1/\sqrt{5}$ (golden)')

# Cascade dimensions
cascade_d = [8, 16, 24]
cascade_D = [d - 3 for d in cascade_d]
cascade_r = [float(1.0/np.sqrt(D)) for D in cascade_D]

for d, r in zip(cascade_d, cascade_r):
    if d == 8:
        ax.plot(d, r, 'o', ms=12, color='goldenrod', zorder=5, markeredgecolor='k', markeredgewidth=1.2)
        ax.annotate(r'$d=8$' + '\n' + r'$D=5$, golden',
                    xy=(d, r), xytext=(d+2.5, r+0.04),
                    fontsize=10, ha='left',
                    arrowprops=dict(arrowstyle='->', color='goldenrod', lw=1.2))
    else:
        ax.plot(d, r, 's', ms=8, color='steelblue', zorder=4, markeredgecolor='k', markeredgewidth=0.8)
        label = r'$d=%d$' % d
        ax.annotate(label, xy=(d, r), xytext=(d+1, r+0.015), fontsize=9, color='steelblue')

# Comparison d=5 (the sqrt(2) rung)
d5_r = float(1.0/np.sqrt(2))
ax.plot(5, d5_r, 'D', ms=8, color='firebrick', zorder=4, markeredgecolor='k', markeredgewidth=0.8)
ax.annotate(r'$d=5$' + '\n' + r'$D=2$, $\sqrt{q}$',
            xy=(5, d5_r), xytext=(6.5, d5_r+0.06),
            fontsize=9, color='firebrick',
            arrowprops=dict(arrowstyle='->', color='firebrick', lw=1))

# Spin count annotations on right
ax2 = ax.twinx()
ax2.set_ylim(ax.get_ylim())
spin_labels = {8: r'$S=3=n_c$', 16: r'$S=7=b$', 24: r'$S=11=\beta_0$'}
for d in cascade_d:
    r = 1.0/np.sqrt(d-3)
    ax2.annotate(spin_labels[d], xy=(1.0, r), xytext=(1.02, r),
                 xycoords=('axes fraction', 'data'),
                 fontsize=8, color='gray', va='center')
ax2.set_yticks([])

ax.set_xlabel(r'Spacetime dimension $d$', fontsize=12)
ax.set_ylabel(r'Extremality ratio $r_+/a$', fontsize=12)
ax.set_xlim(3.5, 33)
ax.set_ylim(0.1, 0.85)
ax.legend(loc='upper right', fontsize=10, framealpha=0.9)
ax.set_title('Myers-Perry extremality: golden only at $d=8$', fontsize=12, pad=10)

plt.tight_layout()
fig.savefig('/Users/tbids/Projects/New Physics/thesis_final/figures/ch04_substrate/fig_extremality_golden.pdf',
            dpi=300, bbox_inches='tight')
print("Saved fig_extremality_golden.pdf")
plt.close()
