"""
109_position_kernel_sign_ground_state.sage
Position-space discretization of the non-pole part A-P of the truncated Weil form
(90's u-form conventions) on the centered window [-L/2, L/2], L = log x, and the
sign/ground-state census.
  Discretization: grid w_i = -L/2 + (i-1)h, h = L/(N-1); form matrix M with
  Q(g) ~ sum_ij M_ij g_i g_j on grid values.
  Arch term (90's u-form, Arch = (-gamma-lnpi)A(0)
    + 2 int_0^L [e^{-2u}A(0) - e^{-u/2}A(u)]/(1-e^{-2u}) du - A(0)ln(1-e^{-2L}),
    A(u) = int g(w)g(w+u)dw):
    off-diagonal band k >= 1: paired weight w_k = -h^2 e^{-u_k/2}/(1-e^{-2u_k}),
    u_k = k h, applied M[i,i+k] += w_k (sym);
    diagonal: h * [(-gamma-lnpi) - ln(1-e^{-2L}) + 2h sum_{k>=1} e^{-2u_k}/(1-e^{-2u_k})
    - (3/2) h] (the last term = the u in [0,h) paired-limit contribution
    2h * (-3/4) A(0); the A'(0) piece of that limit is dropped -- it is O(h),
    near-diagonal, and does not affect the off-diagonal sign census).
  Prime term: for prime powers n <= x with log n < L: band k(n) = round(log n / h),
    weight per symmetric pair -c_n h, c_n = 2 Lambda(n)/sqrt(n).
  Operator eigenvalues: generalized problem eig(M / h) (grid basis has norm^2 = h).
  Census per window x in {3,4,6,8,10,13,20} (and 5) x grid N in {241, 481, 961}:
    P1 all off-diagonal entries <= 0; P2 ground state strictly one-signed, even
    (reversal deviation), simple (relative gap); P3 refinement stability of
    (lambda0, evenness, positivity); P4 odd-sector floor of (A-P)/h vs the odd pole
    penalty operator 2 v_odd v_odd^T (v = e^{-w/2}): min eig of the constrained
    difference on the odd subspace.
  Cross-check at x = 5: project the N = 961 ground state onto the 6 even sine modes
    (90's basis) and report the mode-basis residual and the alignment with the even
    pole direction (92's ghost alignment 0.99868 recorded beside it).
OUTPUT: data only. Date 2026-07-02.
"""
import numpy as np
import math, json, os, tempfile

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {'windows': []}

GAMMA = float(np.euler_gamma)

PRIMEPOWERS = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19]


def lam_n(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        if n % p == 0:
            return math.log(p)
    return 0.0


def build(x, N):
    L = math.log(x)
    h = L / (N - 1)
    w = np.linspace(-L / 2, L / 2, N)
    M = np.zeros((N, N))
    ks = np.arange(1, N)
    uk = ks * h
    wk = -h * h * np.exp(-uk / 2) / (1 - np.exp(-2 * uk))
    for k in ks:
        idx = np.arange(N - k)
        M[idx, idx + k] += wk[k - 1]
        M[idx + k, idx] += wk[k - 1]
    diag_ct = 2 * h * float(np.sum(np.exp(-2 * uk) / (1 - np.exp(-2 * uk))))
    diag = h * ((-GAMMA - math.log(math.pi)) - math.log(1 - math.exp(-2 * L))
                + diag_ct - 1.5 * h)
    M[np.arange(N), np.arange(N)] += diag
    for n in PRIMEPOWERS:
        ln = math.log(n)
        if ln >= L or n > x:
            continue
        k = int(round(ln / h))
        if k < 1 or k > N - 1:
            continue
        cn = 2 * lam_n(n) / math.sqrt(n)
        idx = np.arange(N - k)
        M[idx, idx + k] += -cn * h
        M[idx + k, idx] += -cn * h
    return M, w, h


def census(x, N):
    M, w, h = build(x, N)
    offd = M - np.diag(np.diag(M))
    max_off = float(offd.max())
    ev, V = np.linalg.eigh(M / h)
    g0 = V[:, 0]
    g0 = g0 * np.sign(g0[np.argmax(np.abs(g0))])
    positive = bool(g0.min() > 0)
    even_dev = float(np.max(np.abs(g0 - g0[::-1])) / np.max(np.abs(g0)))
    gap_rel = float((ev[1] - ev[0]) / abs(ev[0])) if ev[0] != 0 else None
    # P4: odd sector of (A-P)/h vs the odd pole penalty
    P_odd = np.eye(N) - np.fliplr(np.eye(N))
    Q, _ = np.linalg.qr(P_odd[:, :N // 2])
    Ao = Q.T @ (M / h) @ Q
    v = np.exp(-w / 2) * math.sqrt(h)
    v_odd_full = (v - v[::-1]) / 2
    vo = Q.T @ v_odd_full
    floor_odd = float(np.linalg.eigvalsh(Ao)[0])
    pen = float(2 * np.dot(vo, vo))
    diff_min = float(np.linalg.eigvalsh(Ao - 2 * np.outer(vo, vo))[0])
    return {'x': int(x), 'N': int(N), 'max_offdiag': max_off,
            'lambda0': float(ev[0]), 'lambda1': float(ev[1]),
            'ground_positive': positive, 'ground_even_dev': even_dev,
            'gap_rel': gap_rel, 'odd_floor': floor_odd, 'odd_pole_penalty': pen,
            'odd_qw_min': diff_min}, g0, w, h


all_p1 = all_p2 = True
rows = []
g0_x5 = None
for x in [3, 4, 5, 6, 8, 10, 13, 20]:
    for N in [241, 481, 961]:
        r, g0, w, h = census(x, N)
        rows.append(r)
        all_p1 &= (r['max_offdiag'] <= 0)
        all_p2 &= (r['ground_positive'] and r['ground_even_dev'] < 1e-10
                   and r['gap_rel'] > 0.05)
        if x == 5 and N == 961:
            g0_x5, w_x5, h_x5 = g0, w, h
        print("  x=%2d N=%3d  maxoff=%.1e  lam0=%.4f lam1=%.4f  pos=%s evendev=%.1e "
              "gap=%.2f  oddfloor=%.4f pen=%.4f oddQWmin=%.4f" % (
                  x, N, r['max_offdiag'], r['lambda0'], r['lambda1'],
                  r['ground_positive'], r['ground_even_dev'], r['gap_rel'],
                  r['odd_floor'], r['odd_pole_penalty'], r['odd_qw_min']), flush=True)
data['windows'] = rows

checks['P1 all off-diagonal entries <= 0 (8 windows x 3 grids)'] = bool(all_p1)
checks['P2 ground state one-signed, even (<1e-10), simple (gap > 5%) everywhere'] = bool(all_p2)

# P3: refinement stability of lambda0 per window
p3 = True
by_x = {}
for r in rows:
    by_x.setdefault(r['x'], []).append(r['lambda0'])
for x, lams in by_x.items():
    rel = abs(lams[2] - lams[1]) / abs(lams[2])
    p3 &= (rel < 0.05)
data['p3_lambda0_by_x'] = {str(k): v for k, v in by_x.items()}
checks['P3 lambda0 stable under refinement (481 vs 961 within 5%)'] = bool(p3)

# P4: odd sector of QW nonnegative at every window/grid (floor beats penalty)
p4 = all(r['odd_qw_min'] > -1e-10 for r in rows)
checks['P4 odd sector: (A-P) - 2 v_odd v_odd^T >= 0 at every window/grid'] = bool(p4)

# cross-check vs receipt 92 at x = 5: mode-basis projection and pole alignment
L5 = math.log(5)
modes = np.array([math.pi * k / L5 for k in [1, 3, 5, 7, 9, 11]])
phis = np.array([np.sqrt(2 / L5) * np.sin(a * (w_x5 + L5 / 2)) for a in modes])
coef = phis @ g0_x5 * h_x5
resid = float(np.linalg.norm(g0_x5 / math.sqrt(h_x5) - (coef @ phis)) /
              np.linalg.norm(g0_x5 / math.sqrt(h_x5)))
v_even = (np.exp(-w_x5 / 2) + np.exp(w_x5 / 2)) / 2
align = float(abs(np.dot(g0_x5, v_even)) /
              (np.linalg.norm(g0_x5) * np.linalg.norm(v_even)))
data['x5_crosscheck'] = {'mode_projection_residual': resid,
                         'ground_vs_even_pole_alignment': align,
                         'receipt92_ghost_alignment': 0.99868}
checks['X1 x=5 ground state lies mostly in the 6-mode span (residual < 0.2)'] = bool(resid < 0.2)
checks['X2 x=5 ground state aligned with the even pole direction (> 0.95)'] = bool(align > 0.95)

print("=" * 78)
print(" 109_position_kernel_sign_ground_state -- A-P sign census + ground state")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

payload = {"checks": {c: bool(v) for c, v in checks.items()}, "data": data,
           "all_pass": bool(all(checks.values()))}
fd, tmp = tempfile.mkstemp(dir=OUTDIR, suffix=".tmp")
with os.fdopen(fd, "w") as fh:
    json.dump(payload, fh, indent=2, default=float)
os.replace(tmp, os.path.join(OUTDIR, "109_position_kernel_sign_ground_state.json"))
print("saved -> _out/109_position_kernel_sign_ground_state.json")
