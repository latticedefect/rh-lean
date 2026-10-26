"""analyse.py -- kappa tracks, crossings, feature statistics vs log(prime powers), mirror mode, conserved quantities.
Usage: python3 analyse.py SPAN  -> data/analysis_<SPAN>.json, prints tables."""
import sys, json, math, random
import numpy as np
SPAN = sys.argv[1]
TOL = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-70
LO, HI = 1.0, 3.6
recs = {}
for line in open('data/sweep_%s.jsonl' % SPAN):
    r = json.loads(line); recs[r['L']] = r
Ls = np.array(sorted(recs))
R = [recs[L] for L in Ls]
labels = list(R[0]['eig'].keys())
E = {k: np.array([r['eig'][k] for r in R]) for k in labels}
NMAX = 1096

def primes_upto(n):
    sv = [True] * (n + 1); sv[0] = sv[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sv[i]:
            for j in range(i * i, n + 1, i): sv[j] = False
    return [i for i in range(n + 1) if sv[i]]
PP = sorted(set(q ** k for q in primes_upto(NMAX) for k in range(1, 12) if q ** k <= NMAX))
logPP = np.log(np.array(PP, dtype=float))

def lam_eta_support(nmax):
    le = set()
    for q in primes_upto(nmax):
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            if te: le.add(n)
            k += 1; n *= q
    return sorted(le)
ETA_SUP = lam_eta_support(NMAX)

def shuffle_perm(seed):
    rng = random.Random(seed)
    perm = {}
    j = 1
    while 2 ** j <= NMAX:
        blk = list(range(2 ** j, min(2 ** (j + 1), NMAX + 1)))
        img = blk[:]; rng.shuffle(img)
        for a, b in zip(blk, img): perm[a] = b
        j += 1
    return perm

def own_positions(label):
    if label.startswith('zeta_shuf'):
        p = shuffle_perm(1000 + int(label[9:])); return np.log(np.array(sorted(p[n] for n in PP), dtype=float))
    if label.startswith('eta_shuf'):
        p = shuffle_perm(1000 + int(label[8:])); return np.log(np.array(sorted(p[n] for n in ETA_SUP), dtype=float))
    if label in ('zeta', 'W_zeta', 'zeta_perpM0'): return logPP
    if label == 'eta': return np.log(np.array(ETA_SUP, dtype=float))
    return None

def kappa(label):
    return (E[label] < -TOL).sum(axis=1)

def dist_to(x, pos):
    if pos is None or len(pos) == 0: return float('nan')
    return float(np.min(np.abs(pos - x)))

def offset_below(x, pos):
    if pos is None: return float('nan')
    b = pos[pos <= x]
    return float(x - b.max()) if len(b) else float('nan')

def crossings(label):
    k = kappa(label); out = []
    for i in range(1, len(Ls)):
        if k[i] != k[i - 1]:
            # crossing eigenvalue: index min(k) of sorted spectrum
            idx = int(min(k[i], k[i - 1]))
            a, b = E[label][i - 1][idx], E[label][i][idx]
            Lc = Ls[i - 1] + (Ls[i] - Ls[i - 1]) * (a / (a - b)) if a != b else Ls[i]
            out.append({'L': float(Lc), 'from': int(k[i - 1]), 'to': int(k[i]), 'eig_index': idx,
                        'slope': float((b - a) / (Ls[i] - Ls[i - 1])),
                        'd_primepow': dist_to(Lc, logPP), 'off_below_primepow': offset_below(Lc, logPP),
                        'd_own': dist_to(Lc, own_positions(label)), 'off_below_own': offset_below(Lc, own_positions(label))})
    return out

def local_minima(y, x):
    """interior strict local minima of y(x), parabola-refined."""
    out = []
    for i in range(1, len(y) - 1):
        if y[i] < y[i - 1] and y[i] <= y[i + 1]:
            d = y[i - 1] - 2 * y[i] + y[i + 1]
            sh = 0.5 * (y[i - 1] - y[i + 1]) / d if d != 0 else 0.0
            out.append(float(x[i] + sh * (x[1] - x[0])))
    return out

def features(label, pole):
    ev = E[label]
    i0 = 1 if pole else 0
    feats = {'A': [], 'B': [], 'C': []}
    near = np.min(np.abs(ev[:, i0:]), axis=1)
    near = np.maximum(near, 1e-300)
    ln = np.log(near)
    feats['A'] = local_minima(ln, Ls)
    dln = np.gradient(ln, Ls)
    feats['C'] = local_minima(dln, Ls)
    M = ev.shape[1]
    for i in range(i0, M - 1):
        a = ev[:, i]; b = ev[:, i + 1]
        ok = (a > TOL) & (b > TOL)
        g = np.where(ok, np.log(np.maximum(b, 1e-300)) - np.log(np.maximum(a, 1e-300)), np.nan)
        for j in range(1, len(g) - 1):
            if ok[j - 1] and ok[j] and ok[j + 1] and g[j] < g[j - 1] and g[j] <= g[j + 1]:
                feats['B'].append(float(Ls[j]))
    return {t: [f for f in v if LO <= f <= HI] for t, v in feats.items()}

rng = np.random.default_rng(7)
U = rng.uniform(LO, HI, 200000)

def stat(feats, pos_own):
    out = {}
    for t, v in feats.items():
        if not v:
            out[t] = {'n': 0}; continue
        d = np.array([dist_to(f, logPP) for f in v])
        o = np.array([offset_below(f, logPP) for f in v])
        rec = {'n': len(v), 'median_d_primepow': float(np.median(d)), 'mean_d_primepow': float(np.mean(d)),
               'frac_within_0.02': float(np.mean(d < 0.02)), 'median_offset_below_primepow': float(np.nanmedian(o))}
        if pos_own is not None:
            do = np.array([dist_to(f, pos_own) for f in v])
            rec['median_d_own'] = float(np.median(do)); rec['frac_own_within_0.02'] = float(np.mean(do < 0.02))
            po = pos_own[(pos_own > LO - 0.5) & (pos_own < HI + 0.5)]
            dUo = np.min(np.abs(U[:20000, None] - po[None, :]), axis=1) if len(po) else np.array([np.nan])
            rec['median_d_own_uniform'] = float(np.median(dUo))
        out[t] = rec
    return out

dU = np.min(np.abs(U[:, None] - logPP[None, (logPP > LO - 0.5) & (logPP < HI + 0.5)]), axis=1)
NULL = {'median_d_primepow_uniform': float(np.median(dU)), 'frac_within_0.02_uniform': float(np.mean(dU < 0.02))}

res = {'span': SPAN, 'TOL': TOL, 'L_range': [float(Ls[0]), float(Ls[-1])], 'n_L': len(Ls), 'null': NULL, 'kappa': {}, 'crossings': {}, 'features': {}, 'stats': {}}
for lab in labels:
    k = kappa(lab)
    res['kappa'][lab] = {'min': int(k.min()), 'max': int(k.max()), 'at_L_first': int(k[0]), 'at_L_last': int(k[-1])}
    res['crossings'][lab] = crossings(lab)
for lab in labels:
    if lab in ('W_zeta', 'zeta_perpM0'): continue
    pole = lab.startswith('zeta') or lab == 'arch_zeta'
    f = features(lab, pole)
    res['features'][lab] = f
    res['stats'][lab] = stat(f, own_positions(lab))
# shuffled-position overlap with prime powers
ov = {}
for s in range(1, 11):
    p = shuffle_perm(1000 + s)
    ins = [n for n in PP if math.log(n) <= HI]
    ov['zeta_shuf%d' % s] = sum(1 for n in ins if p[n] in set(PP)) / len(ins)
    inse = [n for n in ETA_SUP if math.log(n) <= HI]
    ov['eta_shuf%d' % s] = sum(1 for n in inse if p[n] in set(PP)) / max(len(inse), 1)
res['shuffled_positions_on_primepowers_frac_L<=3.6'] = ov
# mirror mode and pole
if 'zeta_extra' in R[0]:
    zx = {k: np.array([r['zeta_extra'][k] for r in R]) for k in ('R_pole', 'cos_s', 'cos_w', 'lam1', 'Phi', 'lam1_plus_Rpole')}
    res['mirror'] = {k: {'min': float(v.min()), 'max': float(v.max()), 'at': {('%.2f' % L): float(v[i]) for i, L in enumerate(Ls) if abs(L * 4 - round(L * 4)) < 1e-9}} for k, v in zx.items()}
    res['perpM0_min_eig'] = {'min': float(E['zeta_perpM0'][:, 0].min()), 'argmin_L': float(Ls[np.argmin(E['zeta_perpM0'][:, 0])])}
    res['W_min_eig'] = {'min': float(E['W_zeta'][:, 0].min()), 'argmin_L': float(Ls[np.argmin(E['W_zeta'][:, 0])])}
json.dump(res, open('data/analysis_%s.json' % SPAN, 'w'), indent=1)

print('span %s: %d L values in [%.3f, %.3f], TOL %.0e' % (SPAN, len(Ls), Ls[0], Ls[-1], TOL))
print('kappa ranges:')
for lab in labels:
    kk = res['kappa'][lab]; c = res['crossings'][lab]
    print('  %-14s kappa %d..%d (first %d, last %d), %d changes' % (lab, kk['min'], kk['max'], kk['at_L_first'], kk['at_L_last'], len(c)))
print('uniform null:', NULL)
print('feature stats (L in [%.1f, %.1f]):' % (LO, HI))
for lab, st in res['stats'].items():
    print('  %-14s ' % lab + '  '.join('%s: n=%d med d=%.4f within.02=%.2f off=%.3f%s' % (t, v['n'], v.get('median_d_primepow', float('nan')), v.get('frac_within_0.02', float('nan')), v.get('median_offset_below_primepow', float('nan')), (' own=%.4f' % v['median_d_own']) if 'median_d_own' in v else '') for t, v in st.items()))
