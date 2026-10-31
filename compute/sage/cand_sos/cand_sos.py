"""cand_sos (registered: compute/receipts/2026-10-30_cand_sos/proposal.md, commit 789ad48).
Is the window form W_x a non-negative combination of explicit PSD arithmetic atoms?  Matrix NNLS in the window basis.
Harness (basis, quadrature, k, prime sums, pole) copied from compute/sage/ground_state/edge_scan.py / dh_window.py.
Usage: sage -python cand_sos.py <func Z|DH> <a> <J> <out.json>"""
import sys, json, math, time
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.optimize import nnls

FUNC, A_, J, OUT = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
T = 300.0; t0 = time.time()
X = math.exp(2 * A_); NMAX = int(math.floor(X)) if X != math.floor(X) else int(X) - 1
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
def bco(n): return [0.0, 1.0, KAPPA, -KAPPA, -1.0][n % 5] if FUNC == 'DH' else 1.0
Lam = np.zeros(NMAX + 1)
divs = [[] for _ in range(NMAX + 1)]
for d in range(1, NMAX + 1):
    for m in range(2 * d, NMAX + 1, d): divs[m].append(d)
for n in range(2, NMAX + 1):
    Lam[n] = bco(n) * math.log(n) - sum(Lam[d] * bco(n // d) for d in divs[n])
xw, ww = np.polynomial.legendre.leggauss(2400); w = (xw + 1) / 2 * A_; wts_w = ww / 2 * A_
xt, wt = np.polynomial.legendre.leggauss(60)
tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
uu = w / A_
Phi = np.array([(1 - uu ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, uu) for j in range(J)])
Phi = Phi / np.sqrt(2 * (Phi ** 2) @ wts_w)[:, None]
Gram = 2 * (Phi * wts_w) @ Phi.T
Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))
M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
if FUNC == 'Z': k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
else: k = math.log(5.0 / math.pi) + psi(0.75 + 0.5j * tau).real
prime = np.zeros_like(tau)
for n in range(2, NMAX + 1):
    if Lam[n] != 0.0 and n < X: prime += Lam[n] / math.sqrt(n) * np.cos(tau * math.log(n))
iu = np.triu_indices(J)
wo = np.where(iu[0] == iu[1], 1.0, math.sqrt(2.0))          # Frobenius-preserving weights on the upper triangle
D = Ghat[iu[0]] * Ghat[iu[1]]                               # npairs x Nt
wq = wts_t / math.pi
def Qvec(MU):                                              # rows: multipliers; returns npairs x nmu (upper triangle, unweighted)
    return D @ (MU * wq).T
def mat(v):
    Mx = np.zeros((J, J)); Mx[iu] = v; Mx = Mx + Mx.T - np.diag(np.diag(Mx)); return Mx
poleM = 2 * np.outer(M0, M0)
Wm = mat(Qvec((k - 2 * prime)[None, :])[:, 0]) + (poleM if FUNC == 'Z' else 0 * poleM)   # DH: no pole
Wm_Aonly = mat(Qvec(k[None, :])[:, 0]) + (poleM if FUNC == 'Z' else 0 * poleM)
# ---------- atoms
ns = [n for n in range(2, NMAX + 1) if n < X]
lg = {}
def reg(u, label):
    key = round(u, 12)
    if key not in lg or label[0] in 'N' or (label[0] == 'M' and lg[key][0][0] == 'L'): lg[key] = (label, u)
for kk in range(1, 401): reg(2 * A_ * kk / 400, 'L')
reg(2 * A_ * 1.001, 'L')                                   # u > 2a  <=> the Gram atom G
for n in range(1, NMAX + 1):
    if n < X:
        for m in range(n + 1, NMAX + 1):
            if m < X: reg(math.log(m / n), 'M%d/%d' % (m, n))
for n in ns: reg(math.log(n), 'N%d' % n)
us = sorted(v[1] for v in lg.values()); labs = [lg[round(u, 12)][0] for u in us]
us = np.array(us)
MINUS = 1 - np.cos(np.outer(us, tau)); PLUS = 1 + np.cos(np.outer(us, tau))
Qm = Qvec(MINUS); Qp = Qvec(PLUS)
Gv = Qvec(np.ones((1, len(tau)))); Pv = poleM[iu][:, None]
cols = [Qm, Qp, Gv, Pv]
names = [('-' + l, float(u)) for l, u in zip(labs, us)] + [('+' + l, float(u)) for l, u in zip(labs, us)] + [('G', None), ('P', None)]
nm, npl = len(us), len(us)
def fit(target, mask, tag):
    Qall = np.hstack(cols)[:, mask]
    nmk = [names[i] for i in np.nonzero(mask)[0]]
    cn = np.linalg.norm(Qall * wo[:, None], axis=0)
    bt = mat_to_vec(target)
    c, rn = nnls(Qall * wo[:, None] / cn, bt * wo, maxiter=200000)
    graw = c / cn
    fitM = mat(Qall @ graw)
    resid = np.linalg.norm(target - fitM) / np.linalg.norm(target)
    share = c * cn / np.linalg.norm(target * 1.0)               # contribution scale of each atom (unit-norm col times c)
    order = np.argsort(-c)
    top = [(nmk[i][0], nmk[i][1], float(graw[i]), float(c[i])) for i in order[:12] if c[i] > 0]
    fam = {}
    for i in np.nonzero(c > 0)[0]:
        f = nmk[i][0][0] + ('N' if nmk[i][0][1:2] == 'N' else 'M' if nmk[i][0][1:2] == 'M' else 'L' if nmk[i][0][1:2] == 'L' else '')
        if nmk[i][0] in ('G', 'P'): f = nmk[i][0]
        fam[f] = fam.get(f, 0.0) + float(c[i])
    poleK = [float(graw[i]) for i in range(len(nmk)) if nmk[i][0] == 'P']
    gK = [float(graw[i]) for i in range(len(nmk)) if nmk[i][0] == 'G']
    ev = np.linalg.eigvalsh(target - fitM)
    return {'tag': tag, 'rel_resid': float(resid), 'n_active': int((c > 0).sum()), 'n_atoms': int(mask.sum()),
            'pole_coeff': poleK[0] if poleK else None, 'gram_coeff': gK[0] if gK else None,
            'scaled_weight_by_family': fam, 'top': top, 'resid_eig_min': float(ev[0]), 'resid_eig_max': float(ev[-1])}
def mat_to_vec(M): return M[iu]
nat = len(names)
full = np.ones(nat, bool)
noplus = np.array([not n[0].startswith('+') for n in names])
nopole = np.array([n[0] != 'P' for n in names])
ev0 = np.linalg.eigvalsh(Wm)
neg = ev0[ev0 < 0]
res = {'func': FUNC, 'a': A_, 'x': X, 'J': J, 'NMAX': NMAX, 'prime_powers': [n for n in ns if Lam[n] != 0],
       'norm_W_F': float(np.linalg.norm(Wm)), 'lmin_W': float(ev0[0]), 'lmax_W': float(ev0[-1]),
       'psd_dist_rel': float(np.linalg.norm(neg) / np.linalg.norm(Wm)), 'gram_dev': float(np.abs(Gram - np.eye(J)).max()),
       'n_distinct_u': len(us), 'k0': float(k[0]), 'sum_Lam_over_sqrt': float(sum(Lam[n] / math.sqrt(n) for n in ns))}
res['FULL'] = fit(Wm, full, 'FULL'); res['NOPLUS'] = fit(Wm, noplus, 'NOPLUS'); res['NOPOLE'] = fit(Wm, nopole, 'NOPOLE')
res['AONLY'] = fit(Wm_Aonly, full, 'AONLY')
res['AONLY_NOPLUS'] = fit(Wm_Aonly, noplus, 'AONLY_NOPLUS')
# random conjugation control (same spectrum, no arithmetic structure)
rng = np.random.default_rng(1)
U, _ = np.linalg.qr(rng.standard_normal((J, J)))
res['RANDCONJ'] = fit(U @ Wm @ U.T, full, 'RANDCONJ')
res['secs'] = round(time.time() - t0, 1)
json.dump(res, open(OUT, 'w'), indent=1)
print(FUNC, A_, J, 'x=%.2f' % X, 'lmin=%.2e' % ev0[0], ' '.join('%s=%.3e' % (t, res[t]['rel_resid']) for t in ('FULL', 'NOPLUS', 'NOPOLE', 'AONLY', 'RANDCONJ')), res['secs'], 's', flush=True)
