"""prints the tables used in RESULTS.md from data/*.json   (usage: sage -python summarize.py)"""
import json
D = 'compute/receipts/2026-11-02_u167_wick/data/'
s3 = json.load(open(D + 's3_hecke.json')); s4 = json.load(open(D + 's4_wick.json')); s4c = json.load(open(D + 's4c_hecke_translate.json'))
print('STEP 3'); import statistics as st
rho = [c['rho'] for c in s3['cusp']]; print('cusp rho min/median/max', min(rho), st.median(rho), max(rho), '| photon', s3['photon'])
print('dist(best tau_f, nearest zero) min/median', min(c['dist_tau_to_zero'] for c in s3['cusp']), st.median(c['dist_tau_to_zero'] for c in s3['cusp']))
print('rho at nearest-best zero min/median', min(c['rho_best_zero'] for c in s3['cusp']), st.median(c['rho_best_zero'] for c in s3['cusp']))
print('percentiles', [round(c['pct_vs_fake'], 2) for c in s3['cusp']], ' n(rho<0.2)=', sum(r < 0.2 for r in rho), ' n(rho<=0.05)=', sum(r <= 0.05 for r in rho))
import numpy as np; f = np.array(s3['fake_rho']); print('fake quantiles 5/25/50', np.percentile(f, [5, 25, 50]), 'frac fakes <0.2', (f < 0.2).mean(), 'frac<=0.05', (f <= 0.05).mean())
print('\nSTEP 4  r_plus; rows = level, J')
print('| x | J | K0 (Sage cl.0) | K0 15 cl. min-med-max | K0 repo-B 15 cl. | K2 unaligned 15 cl. | K3 avg | K3 per-class min (rand-tau frac<=) | K3 oracle tau_f | K3 oracle rand tau[0,80] med / p5 | ctrl PD med / p5 | ctrl IND med / p5 | geneig(W,G) K0 |')
for x, L in s4['levels'].items():
    for J, R in L.items():
        if J == 'harness': continue
        k0 = R['K0_sage0_BrL']; g = k0.get('geneig')
        print('| %s | %s | %.3f | %s | %s | %s | %.3f | %.3f (%.2f) | %.3f | %.3f / %.3f | %.3f / %.3f | %.3f / %.3f | %s |' % (
            x, J[1:], k0['r_plus'], '/'.join('%.3f' % v for v in R['K0_all15_BrL_rplus']), '/'.join('%.3f' % v for v in R['K0_all15_rep_rplus']),
            '/'.join('%.3f' % v for v in R['K2_unaligned_all15_BrL_rplus']), R['K3_avg_weights']['r_plus'], R['K3_per_class_min_random_tau']['observed_min'], R['K3_per_class_min_random_tau']['frac_random_le_observed'],
            R['K3_oracle_tau_f']['r'], R['K3_oracle_random_tau_0_80']['median'], R['K3_oracle_random_tau_0_80']['p5'], k0['ctrl']['pd_median'], k0['ctrl']['pd_p5'], k0['ctrl']['ind_median'], k0['ctrl']['ind_p5'],
            ('[%.2g, %.3g] on %d dirs' % tuple(g)) if g else 'n/a'))
print('\nSTEP 4c')
for o in s4c['levels']:
    print(o['x'], 'N', o['Nmax'], 'moments', o['n_moments'], 'canonical-uniform r+', round(o['canonical_uniform']['r_plus'], 3), '(fakes med %.3f, frac fakes<=real %.2f)' % (o['fake_canonical_uniform']['median'], o['fake_canonical_uniform']['frac_le_real']),
          '| per-class', [round(v, 3) for v in o['canonical_per_class_rplus']], '| oracle real %.3f (nnz %d) vs fake med %.3f p5 %.3f min %.3g frac<=real %.3f' % (o['oracle_real']['r'], o['oracle_real']['nnz'], o['fake_oracle']['median'], o['fake_oracle']['p5'], o['fake_oracle']['min'], o['fake_oracle']['frac_le_real']),
          '| W-Gram eig min %.3g neg %d' % (o['W_gram_eig_min'], o['W_gram_neg']))
