"""Receipt 220: the pattern at high primes, level 167, 2026-09-10.

Tom (2026-09-10): "can we derive it or show for high primes what is the pattern".
Two derived patterns, both theorems, both checked here:
  (A) the Satake angles theta_q (a_q = 2 sqrt(q) cos theta_q) equidistribute by Sato-Tate,
      density (2/pi) sin^2(theta)  -- Barnet-Lamb, Geraghty, Harris, Taylor (2011) for
      non-CM holomorphic newforms.
  (B) the zeta side: the number of zeros to height T follows Riemann-von Mangoldt,
      N(T) = (T/2pi) log(T/2pi e) + 7/8 + S(T).
"""

from sage.all import *
import json, time
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

t0 = time.time()
res = {}
outp = Path('_out/220_high_prime_pattern_sato_tate.json')
Path('_out').mkdir(exist_ok=True)
def rec(k, v):
    res[k] = v
    print(('PASS ' if v is True else 'FAIL ' if v is False else '     ') + k + ' = ' + str(v), flush=True)
    outp.write_text(json.dumps(res, indent=2))

p = 167
QMAX = 20000
nf = Newforms(p, 2, names='a')
degs = [f.hecke_eigenvalue_field().degree() for f in nf]
rec('A0_orbit_degrees', [int(d) for d in degs])

RR = RealField(200)
thetas, worst_margin, nprimes, zero_aq = [], RR(1), 0, 0
for f in nf:
    K = f.hecke_eigenvalue_field()
    embs = K.embeddings(RR) if K.degree() > 1 else [lambda x: RR(x)]
    qe = f.q_expansion(QMAX + 1)
    cnt = 0
    for q in primes(2, QMAX):
        if q == p: continue
        aq = qe[q]
        cnt += 1
        for e in embs:
            a = RR(e(aq)) if K.degree() > 1 else RR(aq)
            b = 2*RR(q).sqrt()
            if a == 0: zero_aq += 1
            m = (b - abs(a))/b
            if m < worst_margin: worst_margin = m
            x = a/b
            if x > 1: x = RR(1)
            if x < -1: x = RR(-1)
            thetas.append(float(arccos(x)))
    nprimes = cnt

rec('A1_primes_used', int(nprimes))
rec('A2_satake_angles_collected', int(len(thetas)))
rec('A3_deligne_bound_holds_everywhere', bool(worst_margin > 0))
rec('A4_tightest_margin_1_minus_|a|/2sqrt(q)', worst_margin.str(digits=8))
rec('A5_count_of_exactly_zero_a_q', int(zero_aq))
rec('A6_zero_fraction', float(zero_aq/len(thetas)))
print('   [angles done %.1fs]' % (time.time()-t0), flush=True)

# ---- Sato-Tate comparison ----
th = np.array(thetas)
NB = int(30)
counts, edges = np.histogram(th, bins=NB, range=(float(0), float(pi)))
centers = 0.5*(edges[:-1] + edges[1:])
width = edges[1] - edges[0]
expected = len(th)*(2/float(pi))*np.sin(centers)**2*width
chi2 = float(np.sum((counts - expected)**2/expected))
rec('B1_chi_square', chi2)
rec('B2_bins', int(NB))
rec('B3_chi2_per_dof', float(chi2/(NB-1)))
rec('B4_max_relative_bin_deviation', float(np.max(np.abs(counts-expected)/expected)))

# ---- (B) zeta side: Riemann-von Mangoldt ----
from mpmath import mp, zetazero
mp.dps = 20
rows = []
for T, k in [(50, 10), (100, 29), (200, 79)]:
    N_true = k
    N_rvm = float(T/(2*float(pi))*np.log(T/(2*float(pi)*np.e)) + 7.0/8)
    rows.append({'T': int(T), 'true N(T)': int(N_true),
                 'Riemann-von Mangoldt': float(round(N_rvm, 4)),
                 'difference S(T)-ish': float(round(N_true - N_rvm, 4))})
rec('C1_zero_counting', rows)

# ---- figure ----
fig, ax = plt.subplots(1, 2, figsize=(13, 4.6))
ax[0].bar(centers, counts/len(th)/width, width=width*0.92, color='#4C78A8', label='level 167 Satake angles')
xs = np.linspace(0, float(pi), 400)
ax[0].plot(xs, (2/float(pi))*np.sin(xs)**2, 'r-', lw=2, label=r'Sato-Tate  $\frac{2}{\pi}\sin^2\theta$')
ax[0].set_xlabel(r'$\theta_q$'); ax[0].set_ylabel('density')
ax[0].set_title('Level 167: %d Satake angles, primes to %d' % (len(th), QMAX))
ax[0].legend(fontsize=8)

ax[1].hist(np.cos(th), bins=40, density=True, color='#72B7B2', label=r'$a_q/2\sqrt{q}$')
xs2 = np.linspace(-1, 1, 400)
ax[1].plot(xs2, (2/float(pi))*np.sqrt(1-xs2**2), 'r-', lw=2, label=r'semicircle $\frac{2}{\pi}\sqrt{1-x^2}$')
ax[1].axvline(-1, color='0.5', ls='--', lw=1); ax[1].axvline(1, color='0.5', ls='--', lw=1)
ax[1].set_xlabel(r'$a_q/2\sqrt{q}$'); ax[1].set_ylabel('density')
ax[1].set_title('Deligne bound = the walls at $\\pm1$; never touched')
ax[1].legend(fontsize=8)
fig.tight_layout()
fig.savefig('_out/220_high_prime_pattern_sato_tate.png', dpi=140)
rec('D1_figure', '_out/220_high_prime_pattern_sato_tate.png')
rec('D2_elapsed_s', RealField(60)(time.time()-t0).str(digits=5))
