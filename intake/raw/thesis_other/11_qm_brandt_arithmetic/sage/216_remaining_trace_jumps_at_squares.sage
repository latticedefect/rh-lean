"""Receipt 216: the residual of the Eichler elliptic term, graphed, 2026-09-10.

Ch4: tr B_n(167) = sum_{s^2 < 4n} H_167(4n - s^2) for NON-SQUARE n, where H_p restricts the
Hurwitz class number to orders in which p does not split.  The s != 0 terms are counted twice --
the two orientations, prograde and retrograde.
Computed here: the residual  R(n) = tr B_n - sum_s H_167(4n - s^2)  for n = 1..60, and its graph.

Correction found 2026-09-10: at the RAMIFIED discriminant D = -p = -167 the two orientations
+s and -s are identified by the involution, so that pair contributes h(-167) = 11 once, not
twice.  Without the halving the residual is exactly -11 at n = 42, 44, 48, 54 -- precisely the
n for which 4n - s^2 = 167 has a solution.
"""

from sage.all import *
import json
from pathlib import Path

res = {}
outp = Path('_out/216_remaining_trace_jumps_at_squares.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
M = BrandtModule(p)

def w(D):
    if D == -3: return QQ(1)/3
    if D == -4: return QQ(1)/2
    return QQ(1)

def h_disc(D):
    """class number of the (not necessarily maximal) order of discriminant D < 0"""
    return QQ(len(BinaryQF_reduced_representatives(D, primitive_only=True)))

def H_p(N, p):
    """Hurwitz class number of N restricted to orders -N/f^2 in which p does not split."""
    if N < 0: return QQ(0)
    if N == 0: return QQ(0)
    tot = QQ(0)
    f = 1
    while f*f <= N:
        if N % (f*f) == 0:
            D = -N // (f*f)
            if D % 4 in (0, 1):
                kr = kronecker(D, p)
                if kr == -1:                      # p inert: both orientations count
                    tot += w(D)*h_disc(D)
                elif kr == 0:                     # p RAMIFIED: the involution identifies
                    tot += w(D)*h_disc(D)/2       # +s and -s, so the pair counts once
        f += 1
    return tot

rows = []
NMAX = 60
for n in range(1, NMAX+1):
    if gcd(n, p) != 1:
        continue
    trn = ZZ(M.hecke_matrix(n).trace())
    ell = sum(H_p(4*n - s*s, p) for s in range(-(ZZ(4*n).isqrt()), ZZ(4*n).isqrt()+1) if s*s < 4*n)
    R = QQ(trn) - ell
    rows.append({'n': int(n), 'is_square': bool(ZZ(n).is_square()),
                 'tr_B_n': int(trn), 'elliptic_sum': str(ell), 'residual': str(R)})
    print('   n=%2d  tr=%6d  ell=%-10s  R=%s%s' % (n, trn, str(ell), str(R),
          '   <-- SQUARE' if ZZ(n).is_square() else ''), flush=True)

rec('A1_table', rows)

nonsq = [r for r in rows if not r['is_square']]
sq    = [r for r in rows if r['is_square']]
rec('B1_residual_zero_at_every_nonsquare', bool(all(QQ(r['residual']) == 0 for r in nonsq)))
rec('B2_nonsquare_count', int(len(nonsq)))
rec('B3_squares_and_residuals', {str(r['n']): str(r['residual']) for r in sq})
rec('B4_residual_nonzero_at_every_square', bool(all(QQ(r['residual']) != 0 for r in sq)))

# the jump sizes at squares n = m^2
jumps = [(int(ZZ(r['n']).isqrt()), QQ(r['residual'])) for r in sq]
rec('C1_jump_by_m', {str(m): str(v) for m, v in jumps})
if len(jumps) >= 2:
    ratios = [str(jumps[i+1][1]/jumps[i][1]) for i in range(len(jumps)-1)]
    rec('C2_successive_ratios', ratios)
    diffs = [str(jumps[i+1][1] - jumps[i][1]) for i in range(len(jumps)-1)]
    rec('C3_successive_differences', diffs)
# compare with the mass formula (p-1)/12
rec('C4_mass_formula_p_minus_1_over_12', str(QQ(p-1)/12))
rec('C5_jump_over_m', {str(m): str(v/m) for m, v in jumps if m != 0})

# ---- graph ----
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
xs = [r['n'] for r in rows]
ys = [float(QQ(r['residual'])) for r in rows]
fig, ax = plt.subplots(figsize=(10, 4))
ax.axhline(0, color='0.7', lw=0.8)
ax.plot(xs, ys, marker='o', ms=3, lw=0.8, color='#333333')
for r in sq:
    ax.annotate('n=%d' % r['n'], (r['n'], float(QQ(r['residual']))),
                textcoords='offset points', xytext=(0, 7), ha='center', fontsize=8)
ax.set_xlabel('n')
ax.set_ylabel(r'residual  $\mathrm{tr}\,B_n - \sum_s H_{167}(4n-s^2)$')
ax.set_title('Level 167: the remaining trace is zero off the squares and jumps on them')
fig.tight_layout()
fig.savefig('_out/216_remaining_trace_jumps_at_squares.png', dpi=150)
rec('D1_graph', '_out/216_remaining_trace_jumps_at_squares.png')
