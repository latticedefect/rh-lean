# rung_two_magic — LP search for a RungMagic 2 certificate (the n = 2 rung of widen_core).
#
# PROPOSAL (registered before any computation; full text in compute/receipts/2026-11-07_rung_two_magic/proposal.md)
# QUESTION: does a finite RungMagic 2 certificate exist,
#     K2(tau) + sum_j d_j cos(tau s_j) + c * Pi(tau) >= 0  for every tau > 0, every s_j >= log 3,
#   K2 = k - sqrt(2) log 2 cos(tau log 2), k = Re digamma(1/4 + i tau/2) - log pi, Pi = photonK (log 3),
#   and what is the largest pointwise margin eps an LP search finds, verified on a grid ten times finer?
# HYPOTHESIS: eps > 0 verified, eps <= 9.451e-4 (widen_budget's even lambda(3)), non-decreasing in the size;
#   the control (prime-2 weight x 1.01) gives eps < 0 at every size.
# WHAT WOULD REFUTE IT: eps_LP <= 0 at every size; or the control positive at S3; or eps_LP > 0 with eps_ver < 0 at S3.
# NODES: RH_ZQSwitch_Rung_widen_core_of_rungMagic, RH_Stitch_TransferStep_widen_core, RH_Hammer_WidenTwoTail_K2_tail.
#
# Run from the repository root:  sage -python compute/sage/rung_two_magic/rung_two_magic.py <receipt_dir>
import sys, os, json, time, math, platform, subprocess
import numpy as np
import mpmath
from scipy.optimize import linprog
import scipy

mpmath.mp.dps = 30
L = math.log(3.0)
LOG2 = math.log(2.0)
SIZES = {'S1': (0.04, 40.0, 0.1, 8.0), 'S2': (0.02, 60.0, 0.05, 12.0), 'S3': (0.01, 80.0, 0.025, 16.0)}

def k(tau):
    return float(mpmath.re(mpmath.digamma(mpmath.mpf(1) / 4 + 1j * mpmath.mpf(tau) / 2)) - mpmath.log(mpmath.pi))

def photon(tau):
    tau = np.asarray(tau, dtype=float)
    return 2.0 * (0.5 * math.sinh(L / 2) * np.cos(tau * L) + tau * math.cosh(L / 2) * np.sin(tau * L)) / (0.25 + tau ** 2)

def P_bound(T):
    return 2.0 * (0.5 * math.sinh(L / 2) + T * math.cosh(L / 2)) / (0.25 + T ** 2)

_kcache = {}
def kvec(taus):
    out = np.empty(len(taus))
    for i, t in enumerate(taus):
        key = round(float(t), 9)
        if key not in _kcache: _kcache[key] = k(key)
        out[i] = _kcache[key]
    return out

def solve(size, w2):
    h_tau, T, h_s, S_max = SIZES[size]
    taus = np.arange(0.0, T + h_tau / 2, h_tau)
    s = np.arange(L, S_max + h_s / 2, h_s)
    J = len(s)
    K = kvec(taus) - w2 * np.cos(taus * LOG2)
    C = np.cos(np.outer(taus, s))
    Pi = photon(taus)
    # variables: [d+ (J), d- (J), c+, c-, eps]; minimise -eps
    nv = 2 * J + 3
    cost = np.zeros(nv); cost[-1] = -1.0
    # constraint 1:  -(C d+ - C d- + Pi c+ - Pi c-) + eps <= K
    A1 = np.hstack([-C, C, -Pi[:, None], Pi[:, None], np.ones((len(taus), 1))])
    b1 = K
    # constraint 2 (tail): sum(d+ + d-) + (c+ + c-) P(T) + eps <= k(T) - w2
    A2 = np.concatenate([np.ones(2 * J), [P_bound(T), P_bound(T), 1.0]])[None, :]
    b2 = np.array([k(T) - w2])
    bounds = [(0, None)] * (2 * J + 2) + [(None, 1.0)]
    t0 = time.time()
    res = linprog(cost, A_ub=np.vstack([A1, A2]), b_ub=np.concatenate([b1, b2]), bounds=bounds, method='highs')
    dt = time.time() - t0
    if res.status != 0:
        return {'size': size, 'w2': w2, 'status': res.status, 'message': res.message, 'seconds': dt}
    x = res.x
    d = x[:J] - x[J:2 * J]; c = x[2 * J] - x[2 * J + 1]; eps = x[-1]
    fine = np.arange(0.0, T + h_tau / 20, h_tau / 10)
    F = kvec(fine) - w2 * np.cos(fine * LOG2) + np.cos(np.outer(fine, s)) @ d + c * photon(fine)
    i = int(np.argmin(F))
    tail_slack = (k(T) - w2) - (np.abs(d).sum() + abs(c) * P_bound(T) + eps)
    nz = np.argsort(-np.abs(d))[:12]
    return {'size': size, 'w2': w2, 'status': 0, 'seconds': dt, 'J': J, 'n_tau': len(taus), 'eps_LP': eps,
            'eps_ver': float(F[i]), 'argmin_ver': float(fine[i]), 'c': c, 'sum_abs_d': float(np.abs(d).sum()),
            'n_nonzero_d': int((np.abs(d) > 1e-12).sum()), 'tail_slack': float(tail_slack),
            'top_d': [[float(s[j]), float(d[j])] for j in nz], 'd': d.tolist(), 's': s.tolist()}

def main():
    out = sys.argv[1]; os.makedirs(os.path.join(out, 'data'), exist_ok=True)
    t_start = time.time()
    W2 = math.sqrt(2.0) * LOG2
    rows = []
    for size in ['S1', 'S2', 'S3']:
        for label, w2 in [('zeta', W2), ('control', 1.01 * W2)]:
            r = solve(size, w2); r['label'] = label
            rows.append(r)
            short = {key: r[key] for key in r if key not in ('d', 's', 'top_d')}
            print(json.dumps(short), flush=True)
            json.dump(r, open(os.path.join(out, 'data', f'{size}_{label}.json'), 'w'), indent=1)
    get = lambda size, lab: next(r for r in rows if r['size'] == size and r['label'] == lab)
    z3, c3 = get('S3', 'zeta'), get('S3', 'control')
    ok = lambda r: r.get('status') == 0
    if ok(z3) and ok(c3) and z3['eps_ver'] > 0 and c3['eps_ver'] < 0:
        verdict = 'positive'
    elif all(ok(get(sz, 'zeta')) and get(sz, 'zeta')['eps_LP'] <= 0 for sz in ['S1', 'S2', 'S3']):
        verdict = 'negative'
    else:
        verdict = 'inconclusive'
    lines = [f'# rung_two_magic — results', '', f'VERDICT: {verdict}', '',
             '| size | kernel | J | n_tau | eps_LP | eps_ver (10x finer) | argmin | c | sum abs d | tail slack | s |',
             '|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        if not ok(r):
            lines.append(f"| {r['size']} | {r['label']} | | | status {r['status']}: {r.get('message','')} | | | | | | |"); continue
        lines.append(f"| {r['size']} | {r['label']} | {r['J']} | {r['n_tau']} | {r['eps_LP']:.4e} | {r['eps_ver']:.4e} | "
                     f"{r['argmin_ver']:.3f} | {r['c']:.6f} | {r['sum_abs_d']:.4f} | {r['tail_slack']:.3e} | {r['seconds']:.1f} |")
    open(os.path.join(out, 'RESULTS.md'), 'w').write('\n'.join(lines) + '\n')
    commit = subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True).stdout.strip()
    run = ['# rung_two_magic — run', '', '## Proposal',
           '- QUESTION: does a finite RungMagic 2 certificate (K₂ + far cosines at frequency ≥ log 3 + c·photonK(log 3) ≥ ε on τ > 0) exist, and what margin ε does an LP search find, verified on a 10× finer grid? (the n = 2 rung of widen_core)',
           '- HYPOTHESIS: registered in `proposal.md` before any computation: ε > 0 verified, ε ≤ 9.451e−4, the prime-2 × 1.01 control negative.',
           '- NODES: RH_ZQSwitch_Rung_widen_core_of_rungMagic, RH_Stitch_TransferStep_widen_core, RH_Hammer_WidenTwoTail_K2_tail (context only; no statement edited)',
           '', '## Environment', f'Command: `sage -python compute/sage/rung_two_magic/rung_two_magic.py {out}`',
           f'Python {platform.python_version()}, scipy {scipy.__version__}, numpy {np.__version__}, mpmath {mpmath.__version__} (mp.dps = 30)',
           f'Machine: {platform.platform()}', f'Repository commit at the run: {commit}',
           f'Sizes (h_tau, T, h_s, S_max): {json.dumps(SIZES)}', f'Wall time: {time.time() - t_start:.1f} s']
    open(os.path.join(out, 'RUN.md'), 'w').write('\n'.join(run) + '\n')
    print('VERDICT:', verdict)

if __name__ == '__main__':
    main()
