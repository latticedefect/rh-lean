# an1.py -- read prime_J60_80.jsonl (zs.py prime): reproduction, tails, per-zero decomposition. Quick test.
import json, sys
import mpmath as mp
mp.mp.dps = 40
f = sys.argv[1] if len(sys.argv) > 1 else 'prime_J60_80.jsonl'
rows = [json.loads(l) for l in open(f)]
PL = {}
for l in open('../../../../../compute/receipts/2026-11-15_photon_lock/data/photon_lock.jsonl'):
    r = json.loads(l)
    if r['dps'] == 150: PL[(r['x'], r['J'])] = r
zs = json.load(open('zeros.json'))
gam = [float(zs[str(n)]) for n in range(1, 1501)]
rows.sort(key=lambda r: (r['J'], r['x']))


def stats(sh):
    s = [float(t) for t in sh]
    tot = sum(s)
    cum = 0; K = {}
    order = sorted(range(len(s)), key=lambda k: -s[k])
    for rank, k in enumerate(order):
        cum += s[k]
        for p in (0.5, 0.9, 0.99):
            if p not in K and cum >= p * tot: K[p] = rank + 1
    pr = tot ** 2 / sum(t * t for t in s)
    top = order[:6]
    return tot, K, pr, top, s


print('== reproduction: lambda_PF prime side (here) vs photon_lock; zero-side minimum over the first N zeros, as a fraction')
for r in rows:
    lam = mp.mpf(r['lam_pf']); P = PL.get((r['x'], r['J']))
    rel = abs(lam - mp.mpf(P['lam_pf'])) / lam if P else None
    zr = {z['N']: mp.mpf(z['lam_pf_zero']) / lam for z in r['zero_rows']}
    print(f"x={r['x']:2d} J={r['J']} lam_pf {mp.nstr(lam, 8):>14} rel-to-photon_lock {mp.nstr(rel, 2) if rel is not None else '-':>8} | "
          + ' '.join(f"N{N}:{mp.nstr(v, 4)}" for N, v in zr.items()) + f" | ctl G {r['ctl_G']} c {r['ctl_c']} bessel {r['ctl_bessel_maxabs']}")
print()
print('== tail of the prime-side minimiser beyond zero N (exact: v^T (Z_inf - Z_N) v / lambda); tail PSD min eig')
for r in rows:
    print(f"x={r['x']:2d} J={r['J']} " + ' '.join(f"N{t['N']}:{float(t['tail_pf_share']):.2e}" for t in r['tails'])
          + '  minEig ' + ' '.join(str(t['tail_min_eig']) for t in r['tails'] if t['tail_min_eig']))
print()
print('== zero-side minimiser v_N evaluated on the full form (v_N^T Z_inf v_N / lambda): the upper side')
for r in rows:
    lam = mp.mpf(r['lam_pf'])
    print(f"x={r['x']:2d} J={r['J']} " + ' '.join(f"N{t['N']}:{mp.nstr(mp.mpf(t['vN_on_Zinf']) / lam, 4)}" for t in r['tails'] if 'vN_on_Zinf' in t))
print()
for tag, lk in (('pf', 'lam_pf'), ('u0', 'lam0'), ('u1', 'lam1')):
    print(f'== per-zero decomposition of {tag} ({lk}): sum over 1500 zeros / lambda, share of zero 1, K50 K90 K99 (zeros needed, by size),'
          ' participation ratio, the six largest (zero index: share)')
    for r in rows:
        tot, K, pr, top, s = stats(r['share_' + tag])
        print(f"x={r['x']:2d} J={r['J']} sum {tot:.6f} s1 {s[0]:.2e} K50 {K.get(0.5)} K90 {K.get(0.9)} K99 {K.get(0.99)} PR {pr:.1f} | "
              + ' '.join(f"{k + 1}:{s[k]:.3f}" for k in top))
    print()
print('== endpoint derivatives g^(k)(a), k = 0..5, and ghat(0), of the PF minimiser (unit L2 norm)')
for r in rows:
    print(f"x={r['x']:2d} J={r['J']} " + ' '.join(r['endpoint_pf']) + f"  ghat(0) {r['ghat0_pf']}")
print()
print('== full form: lam0, lam1, lam2, c0, c1, q = lam_pf/lam1, c0^2/(c0^2+c1^2)')
for r in rows:
    l0, l1, l2 = (mp.mpf(r[k]) for k in ('lam0', 'lam1', 'lam2')); c0, c1 = mp.mpf(r['c0']), mp.mpf(r['c1'])
    print(f"x={r['x']:2d} J={r['J']} lam0 {mp.nstr(l0, 6)} lam1 {mp.nstr(l1, 6)} lam2 {mp.nstr(l2, 6)} c1/c0 {mp.nstr(c1 / c0, 6)} "
          f"q {mp.nstr(mp.mpf(r['lam_pf']) / l1, 6)} two-level {mp.nstr(c0 ** 2 / (c0 ** 2 + c1 ** 2), 6)}")
