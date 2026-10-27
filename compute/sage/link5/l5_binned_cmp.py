# l5_binned_cmp.py -- the independent evaluation (ii) (binned arb log of 1 + R, dr_forms.py with the window shortened to 2a)
# against my contour shift (cs) at a = L/4, L/8: Q_level spectra, per-eigenvalue shifts, binning convergence.
import json, math, numpy as np
from l5core import gen_eig, inertia, sub, SPANS
W = np.load("weil_5003.npz"); p = 5003; N0 = 47
out = {}
for tag, fn in (('L/4', 'forms_5003_18_frac0.5.json'), ('L/8', 'forms_5003_17_frac0.25.json')):
    F = json.load(open(fn)); ml = F['mlevels']
    def fm(key):
        M = np.full((22, 22), np.nan)
        for kl, e in F['mats'].items():
            k, l = map(int, kl.split(',')); M[k, l] = M[l, k] = float(e[key])
        return M
    base = fm('arch108') + math.log(p / 108) * fm('A0') + fm('Gamma') - fm('comb_eta1') - math.log(N0) * fm('A0')
    for spn, idx in SPANS.items():
        A0 = sub(W[tag + '_A0'], idx)
        ecs = gen_eig(sub(W[tag + '_Qlevel'], idx), A0)
        evs = [gen_eig(sub(base - fm('combD_%d' % m), idx), A0) for m in ml]
        conv = np.abs(evs[-1] - evs[-2]); dcs = np.abs(evs[-1] - ecs)
        relD = float(np.nanmax(np.abs(sub(fm('combD_%d' % ml[-1]) - W[tag + '_combD'], idx))) / np.nanmax(np.abs(sub(W[tag + '_combD'], idx))))
        chk = {k: float(np.max(np.abs(sub(fm(k) - W[tag + '_' + k], idx))) / np.max(np.abs(sub(W[tag + '_' + k], idx)))) for k in ('A0', 'arch108', 'Gamma')}
        nneg = [int(np.sum(e < 0)) for e in evs]
        out[tag + ' ' + spn] = dict(ev_binned=[e.tolist() for e in evs], ev_cs=ecs.tolist(), conv=conv.tolist(), d_cs=dcs.tolist(), combD_rel=relD, checks=chk, nneg_by_binning=nneg)
        print("%s %-6s binned 2^%s: n- = %s | binned (finest) negatives %s | cs negatives %s | max per-eig shift binned-vs-cs (neg ones) %s | combD rel entry diff %.1e | pieces %s"
              % (tag, spn, ml, nneg, ["%.6g" % x for x in evs[-1][evs[-1] < 0]], ["%.6g" % x for x in ecs[ecs < 0]],
                 ["%.1e" % d for d, x in zip(dcs, ecs) if x < 0], relD, {k: "%.0e" % v for k, v in chk.items()}))
        print("      smallest positive: binned %.6g / cs %.6g ; binning step shift there %.1e" % (evs[-1][evs[-1] > 0][0], ecs[ecs > 0][0], conv[evs[-1] > 0][0]))
json.dump(out, open("binned_cmp.json", "w"), indent=1)
