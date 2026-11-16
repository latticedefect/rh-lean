"""blowup_reader: remove the explicit blow-ups of the partial Euler product and read the zeros from what remains.
Proposal: compute/receipts/2026-11-16_blowup_reader/proposal.md (registered before the run).
Usage (repository root): sage -python compute/sage/blowup_reader/blowup_reader.py <outdir>"""
import sys, os, json, math, time
import numpy as np
import mpmath as mp

out = sys.argv[1]; os.makedirs(out, exist_ok=True)
t0 = time.time()
mp.mp.dps = 25
PMAX = 10 ** 8
sieve = np.ones(PMAX + 1, dtype=bool); sieve[:2] = False
for q in range(2, int(PMAX ** 0.5) + 1):
    if sieve[q]: sieve[q * q::q] = False
PR = np.nonzero(sieve)[0].astype(np.float64); del sieve
LP = np.log(PR)
EXPS = [3 + 0.5 * i for i in range(11)]                 # 10^3 ... 10^8
PS = [math.floor(10 ** e) + 0.5 for e in EXPS]
IDX = [int(np.searchsorted(PR, P, side='right')) for P in PS]   # number of primes <= P
print(f"{len(PR)} primes, {time.time()-t0:.0f}s", flush=True)

zz = json.load(open('compute/receipts/2026-10-26_kappa_resonance/data/zeros_gate.json'))['zeta']
ZEROS = [mp.mpf(g) for g in zz]
CHI = {1: 1, 3: -1}
def chi4(p): return 0 if p % 2 == 0 else (1 if p % 4 == 1 else -1)
LZ = [mp.mpf('6.020948904697597'), mp.mpf('10.243770304166555'), mp.mpf('12.988098012312424')]

def prime_logs(s, chi=False):
    """cumulative sum over primes of log|1 - chi(p) p^{-s}|, read at each P in PS."""
    z = np.exp(-complex(s) * LP)
    if chi:
        c = np.where(PR == 2, 0.0, np.where(np.mod(PR, 4) == 1, 1.0, -1.0)); z = c * z
    v = np.log(np.abs(1 - z))
    cs = np.cumsum(v)
    return [float(cs[i - 1]) for i in IDX], v

def M_P(s, P, n, chi=False):
    """Re sum_{p<=P} sum_{k>=2, p^k>P} chi(p)^k p^{-ks}/k."""
    s = complex(s); lp = LP[:n]; pr = PR[:n]
    c = np.ones(n) if not chi else np.where(pr == 2, 0.0, np.where(np.mod(pr, 4) == 1, 1.0, -1.0))
    big = pr > math.sqrt(P)
    z = c[big] * np.exp(-s * lp[big])
    tot = complex(np.sum(-np.log(1 - z) - z))            # all k >= 2 for p > sqrt(P)
    for p, l, cc in zip(pr[~big], lp[~big], c[~big]):
        if cc == 0: continue
        k = max(2, int(math.floor(math.log(P) / l)) + 1)
        while True:
            term = (cc ** k) * np.exp(-k * s * l) / k
            tot += term
            if abs(term) < 1e-17: break
            k += 1
    return tot.real

def h_all(s, chi=False, withM=True):
    pl, _ = prime_logs(s, chi)
    ss = mp.mpc(s.real, s.imag)
    if chi:
        base = float(mp.log(abs(mp.dirichlet(ss, [0, 1, 0, -1]))))
    else:
        base = float(mp.log(abs(mp.zeta(ss))))
    res = []
    for P, n, v in zip(PS, IDX, pl):
        val = base + v
        if not chi: val += -float(mp.re(mp.e1((ss - 1) * mp.log(P))))
        if withM: val += M_P(s, P, n, chi)
        res.append(val)
    return res

def Zsum(s, P, zeros):
    ss = mp.mpc(s.real, s.imag); L = mp.log(P); tot = mp.mpf(0)
    for g in zeros:
        for rho in (mp.mpc(0.5, g), mp.mpc(0.5, -g)):
            tot += mp.re(mp.e1((ss - rho) * L))
    return -float(tot)

def Zfake(s, P, rho):
    ss = mp.mpc(s.real, s.imag); L = mp.log(P); tot = mp.mpf(0)
    for r in (rho, mp.conj(rho), 1 - mp.conj(rho), 1 - rho):
        tot += mp.re(mp.e1((ss - r) * L))
    return -float(tot)

def slope(hs):
    """slope of log(h log P) vs log P over P = 10^5 ... 10^8; None if any h <= 0."""
    sel = [i for i, e in enumerate(EXPS) if e >= 5]
    if any(hs[i] <= 0 for i in sel): return None
    X = np.array([EXPS[i] * math.log(10) for i in sel])
    Y = np.array([math.log(hs[i] * EXPS[i] * math.log(10)) for i in sel])
    return float(np.polyfit(X, Y, 1)[0])

res = {'PS': PS, 'H1': [], 'scan': [], 'H2': [], 'C1': [], 'C2': [], 'C3': None, 'C4': []}
SIG = [0.30, 0.35, 0.40, 0.45]
for k in range(5):
    g = float(ZEROS[k])
    for sg in SIG:
        s = complex(sg, g)
        hs = h_all(s); b = slope(hs)
        hn = h_all(s, withM=False); bn = slope([abs(x) for x in hn])
        res['H1'].append({'k': k + 1, 'gamma': g, 'sigma': sg, 'h': hs, 'b': b, 'beta_hat': None if b is None else sg + b})
        res['H2'].append({'k': k + 1, 'sigma': sg, 'h_noM': hn, 'b_noM_abs': bn})
        print(f"k={k+1} g={g:.4f} s={sg} beta_hat={None if b is None else round(sg+b,4)} noM slope={bn} ({time.time()-t0:.0f}s)", flush=True)
# location scan at sigma 0.4, P = 1e8 (last index)
for k in range(5):
    g = float(ZEROS[k]); ts = [g + 0.01 * j for j in range(-100, 101)]; vals = []
    for t in ts:
        pl, _ = prime_logs(complex(0.4, t)); P = PS[-1]; n = IDX[-1]
        ss = mp.mpc(0.4, t)
        v = float(mp.log(abs(mp.zeta(ss)))) + pl[-1] - float(mp.re(mp.e1((ss - 1) * mp.log(P)))) + M_P(complex(0.4, t), P, n)
        vals.append(v)
    j = int(np.argmax(vals)); res['scan'].append({'k': k + 1, 'gamma': g, 't_hat': ts[j], 'h_max': vals[j]})
    print(f"scan k={k+1} t_hat={ts[j]:.3f} gamma={g:.4f} ({time.time()-t0:.0f}s)", flush=True)
# C1: explicit formula
iP = PS.index(math.floor(10 ** 6) + 0.5)
for sg in (0.9, 0.4):
    for t in (3.0, 14.1347, 17.0, 21.0220, 30.0):
        s = complex(sg, t); hv = h_all(s)[iP]; zv = Zsum(s, PS[iP], ZEROS)
        ok = bool(abs(hv - zv) <= 0.02 + 0.02 * abs(zv))
        res['C1'].append({'sigma': sg, 't': t, 'h': hv, 'zero_sum': zv, 'pass': ok})
        print(f"C1 s={sg}+{t}i h={hv:.5f} zeros={zv:.5f} {ok}", flush=True)
# C2: L(s, chi_-4)
for g in LZ:
    s = complex(0.4, float(g)); hs = h_all(s, chi=True); b = slope(hs)
    res['C2'].append({'gamma': float(g), 'h': hs, 'b': b, 'beta_hat': None if b is None else 0.4 + b})
    print(f"C2 g={float(g):.4f} beta_hat={None if b is None else round(0.4+b,4)}", flush=True)
# C3: injected zero 0.7 + 20i
s = complex(0.4, 20.0); hs = h_all(s); hf = [h + Zfake(s, P, mp.mpc(0.7, 20)) for h, P in zip(hs, PS)]
b = slope(hf); res['C3'] = {'h': hs, 'h_fake': hf, 'b': b, 'beta_hat': None if b is None else 0.4 + b}
print(f"C3 beta_hat={res['C3']['beta_hat']}", flush=True)
# C4: precision
for s in (complex(0.4, float(ZEROS[0])), complex(0.3, float(ZEROS[2])), complex(0.9, 17.0)):
    _, v = prime_logs(s); a = float(np.cumsum(v)[-1]); b2 = math.fsum(v.tolist())
    res['C4'].append({'s': [s.real, s.imag], 'cumsum': a, 'fsum': b2, 'diff': abs(a - b2)})
# verdict
bh = [r['beta_hat'] for r in res['H1']]
loc = [abs(r['t_hat'] - r['gamma']) for r in res['scan']]
if any(b is None for b in bh): h1 = 'UNDECIDED'
elif all(abs(b - 0.5) <= 0.05 for b in bh) and all(d <= 0.05 for d in loc): h1 = 'POS'
elif any(abs(b - 0.5) > 0.15 for b in bh) or any(d > 0.3 for d in loc): h1 = 'NEG'
else: h1 = 'UNDECIDED'
r30 = [r for r in res['H2'] if r['sigma'] == 0.30]
h2 = 'POS' if all(r['b_noM_abs'] is not None and abs(r['b_noM_abs'] - 0.4) <= 0.1 for r in r30) else 'NEG/UNDECIDED'
c1 = all(r['pass'] for r in res['C1'])
c2 = all(r['beta_hat'] is not None and abs(r['beta_hat'] - 0.5) <= 0.05 for r in res['C2'])
c3 = res['C3']['beta_hat'] is not None and 0.65 <= res['C3']['beta_hat'] <= 0.75
c4 = all(r['diff'] <= 1e-8 for r in res['C4'])
ctrl = dict(C1=c1, C2=c2, C3=c3, C4=c4)
verdict = 'INCONCLUSIVE' if not all(ctrl.values()) else ({'POS': 'POS', 'NEG': 'NEG'}.get(h1, 'INCONCLUSIVE'))
res.update(H1v=h1, H2v=h2, controls=ctrl, VERDICT=verdict, wall_s=time.time() - t0)
print('H1', h1, 'H2', h2, ctrl, 'VERDICT', verdict, f"{time.time()-t0:.0f}s")
json.dump(res, open(os.path.join(out, 'results.json'), 'w'), indent=1)
