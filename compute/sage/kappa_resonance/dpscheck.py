"""compare dps-80 sweep eigenvalues with the dps-120 check run (every 20th L; zeta, W_zeta, zeta_perpM0, eta, DH)."""
import json, sys
import numpy as np
for span in ('T', '0'):
    a = {}; b = {}
    for line in open('data/sweep_%s.jsonl' % span):
        r = json.loads(line); a[r['L']] = r
    for line in open('data/check120_%s.jsonl' % span):
        r = json.loads(line); b[r['L']] = r
    Ls = sorted(set(a) & set(b))
    worst = {}
    for lab in ('zeta', 'W_zeta', 'zeta_perpM0', 'eta', 'DH'):
        dmax = 0; rel_small = []; sign_flip = 0; minabs = 1e9
        for L in Ls:
            x = np.array(a[L]['eig'][lab]); y = np.array(b[L]['eig'][lab])
            d = np.abs(x - y); dmax = max(dmax, d.max())
            sign_flip += int(np.sum(np.sign(x) != np.sign(y)))
            minabs = min(minabs, np.min(np.abs(y)))
            rel_small.append(np.max(d / np.maximum(np.abs(y), 1e-300)))
        worst[lab] = (dmax, max(rel_small), sign_flip, minabs)
        print('span %s %-12s %d L: max|eig80 - eig120| = %.2e, max relative = %.2e, sign disagreements %d, smallest |eig| %.2e' % (span, lab, len(Ls), dmax, max(rel_small), sign_flip, minabs))
