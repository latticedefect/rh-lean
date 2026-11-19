"""Quick test (not a receipt): the record's Ricci flow at every Brandt level, not only at 167.

The record proves, at q = 167 only (RH.Thesis.RicciBrandt167.ricci_flow_gap_167):
    H = (3I - B) D, D = diag(w), photon = 1/w, flowMap dt H x = x - dt * H x,
    for 0 <= dt <= 1/18: |flowIter dt H N x - c * photon| <= (1 - dt (3 - 2 sqrt 2))^N |x|.
This script builds the same H at each of the record's prime levels (Definitions/Def_RH_Tower_FillM8.lean, parsed by
scripts/cuspview.py levels(); the mass m_i there is 6 / w_i) and measures:
  - H symmetric, H photon = 0, kernel one-dimensional;
  - lam1 = smallest positive eigenvalue of H, lam2 the next, lammax the largest;
  - the cusp eigenvalues of B and max |lambda| against 2 sqrt 2 (Ramanujan at 2);
  - whether lam1 >= 3 - 2 sqrt 2 and lammax <= 18, which are what the 167 proof uses for the rate at dt <= 1/18;
  - one flow run, dt = 1/18, N = 300 steps from a fixed start, the distance to c * photon against the bound.
Run: sage -python intake/raw/plans_2026-11-18/d_motion/scratch/ricci_levels.py
"""
import json, math, os, random, sys
from fractions import Fraction
import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), *(['..'] * 5)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
os.chdir(ROOT)
import cuspview  # noqa: E402

GAP = 3 - 2 * math.sqrt(2)
DT, N = 1 / 18, 300
here = os.path.dirname(os.path.abspath(__file__))

L, bad, primes = cuspview.levels()
rows, lines = [], []
lines.append(f'levels parsed: {len(L)} (rejected {len(bad)}), levelPrimes {len(primes)}')
lines.append(f'3 - 2 sqrt 2 = {GAP:.6f}; flow dt = 1/18, N = {N}')
lines.append('q      n  lam1      lam2      lammax   max|cusp B|/2sqrt2  lam1>=gap  lammax<=18  flow dist / bound')
allok = True
for lev in L:
    q, n, B, m = lev['q'], lev['n'], lev['B'], lev['m']
    w = [Fraction(6, mi) for mi in m]
    Bm = np.array(B, dtype=float)
    W = np.diag([float(x) for x in w])
    H = (3 * np.eye(n) - Bm) @ W
    sym = float(np.max(np.abs(H - H.T)))
    ph = np.array([float(1 / x) for x in w])
    kern = float(np.max(np.abs(H @ ph)))
    ev = np.sort(np.linalg.eigvalsh((H + H.T) / 2))
    pos = [x for x in ev if x > 1e-9]
    nker = n - len(pos)
    if not pos:   # one vertex: no cusp mode, the flow is constant
        rows.append({'q': q, 'n': n, 'lam1': None, 'lam2': None, 'lammax': 0.0, 'ram': 0.0, 'w': [str(x) for x in w],
                     'cuspB': [], 'dist': 0.0, 'bound': 0.0, 'sym': sym, 'kern': kern, 'nker': nker})
        lines.append(f'{q:<5} {n:3d}  one vertex: H = 0, no cusp mode')
        continue
    lam1 = pos[0]
    lam2 = pos[1] if len(pos) > 1 else None
    lammax = ev[-1]
    # B is self-adjoint for <u,v> = sum u_i v_i / w_i ... its eigenvalues are those of W^(1/2) B W^(-1/2)
    Ws = np.diag([math.sqrt(float(x)) for x in w]); Wis = np.diag([1 / math.sqrt(float(x)) for x in w])
    evB = np.sort(np.linalg.eigvalsh((Wis @ Bm @ Ws + (Wis @ Bm @ Ws).T) / 2))
    cusp = [x for x in evB if abs(x - 3) > 1e-9]
    ram = max(abs(x) for x in cusp) / (2 * math.sqrt(2)) if cusp else 0.0
    # one flow run
    rng = random.Random(q)
    x0 = np.array([rng.uniform(-1, 1) for _ in range(n)])
    c = float(x0 @ ph) / float(ph @ ph)
    x = x0.copy()
    for _ in range(N):
        x = x - DT * (H @ x)
    dist = float(np.linalg.norm(x - c * ph))
    bound = (1 - DT * GAP) ** N * float(np.linalg.norm(x0))
    ok1, ok2 = lam1 >= GAP - 1e-12, lammax <= 18 + 1e-12
    allok &= ok1 and ok2 and dist <= bound and sym < 1e-12 and kern < 1e-12 and nker == 1
    rows.append({'q': q, 'n': n, 'lam1': round(lam1, 6), 'lam2': None if lam2 is None else round(lam2, 6),
                 'lammax': round(float(lammax), 6), 'ram': round(ram, 6), 'w': [str(x) for x in w],
                 'cuspB': [round(float(x), 6) for x in cusp], 'dist': dist, 'bound': bound,
                 'sym': sym, 'kern': kern, 'nker': nker})
    l2 = f'{lam2:8.5f}' if lam2 is not None else '    none'
    lines.append(f'{q:<5} {n:3d}  {lam1:8.5f}  {l2}  {lammax:8.4f}  {ram:8.4f}            {"yes" if ok1 else "NO ":3}        '
                 f'{"yes" if ok2 else "NO ":3}         {dist:.2e} / {bound:.2e}')
mn = min((r for r in rows if r['lam1'] is not None), key=lambda r: r['lam1'])
lines.append(f'smallest lam1: {mn["lam1"]} at q = {mn["q"]} (3 - 2 sqrt 2 = {GAP:.6f}); '
             f'largest lammax: {max(r["lammax"] for r in rows)}; largest max|cusp B|/2sqrt2: {max(r["ram"] for r in rows)}')
lines.append(f'every level: H symmetric, H photon = 0, kernel one-dimensional, lam1 >= 3 - 2 sqrt 2, lammax <= 18, '
             f'flow inside the bound: {"yes" if allok else "NO"}')
out = '\n'.join(lines)
print(out)
with open(os.path.join(here, 'ricci_levels.out'), 'w', encoding='utf-8') as f:
    f.write(out + '\n')
with open(os.path.join(here, 'ricci_levels.json'), 'w', encoding='utf-8') as f:
    json.dump({'gap': GAP, 'dt': DT, 'N': N, 'allok': bool(allok), 'levels': rows}, f)
