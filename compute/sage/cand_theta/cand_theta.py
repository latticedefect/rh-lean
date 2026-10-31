"""cand_theta (registered: compute/receipts/2026-10-30_cand_theta/proposal.md).
Candidate 'definite doubles' G = V^T V (E8 theta, Brandt vectors, random control) against Weil's window form W_x.
The W-harness (basis, A, B, quadrature) is copied from compute/sage/ground_state/edge_scan.py at lambda = 1.
Usage (repo root): sage -python compute/sage/cand_theta/cand_theta.py <data_dir>
Needs <data_dir>/brandt_167.json and brandt_1009.json (ct_brandt.py)."""
import sys, json, math, time, os
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
D = sys.argv[1]
J = 14; LEVELS = [2.99, 7.39, 20.09]; T = 300.0
GAM = [14.134725, 21.022040, 25.010858]
t0 = time.time()

def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0
def sigma3(n): return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)

def harness(x):
    a = math.log(x) / 2; X = x; NMAX = int(math.floor(X))
    xw, ww = np.polynomial.legendre.leggauss(2400); w = (xw + 1) / 2 * a; wts_w = ww / 2 * a
    xt, wt = np.polynomial.legendre.leggauss(60)
    tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
    u = w / a
    raw = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])
    nrm = np.sqrt(2 * (raw ** 2) @ wts_w)
    Phi = raw / nrm[:, None]
    Gram = 2 * (Phi * wts_w) @ Phi.T
    Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    prime = np.zeros_like(tau)
    for n in range(2, NMAX + 1):
        if n < X:
            L = vm(n)
            if L: prime += L / math.sqrt(n) * np.cos(tau * math.log(n))
    M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    A = (Ghat * (wts_t * k)) @ Ghat.T / math.pi + 2 * np.outer(M0, M0)
    B = (Ghat * (wts_t * (-2 * prime))) @ Ghat.T / math.pi
    def phi_at(pts):   # Phi_j(pts), normalised as above
        uu = np.asarray(pts, float) / a
        return np.array([(1 - uu ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, uu) for j in range(J)]) / nrm[:, None]
    # g-hat on a zero-search grid
    tg = np.arange(0.01, 40.0 + 1e-9, 0.005)
    Gz = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tg))
    return dict(a=a, x=x, N=NMAX, A=A, B=B, W=A + B, Gram=Gram, phi_at=phi_at, tg=tg, Gz=Gz)

def zeros(h, c):
    f = c @ h['Gz']; tg = h['tg']; z = []
    s = np.sign(f); idx = np.where(s[:-1] * s[1:] < 0)[0]
    for i in idx:
        z.append(float(tg[i] - f[i] * (tg[i + 1] - tg[i]) / (f[i + 1] - f[i])))
    return z
def dist(z): return [min([abs(t - g) for t in z], default=None) for g in GAM]

def inertia(S, tol_rel=1e-10):
    e = np.linalg.eigvalsh((S + S.T) / 2); tol = tol_rel * max(abs(e).max(), 1e-300)
    return [int((e > tol).sum()), int((abs(e) <= tol).sum()), int((e < -tol).sum())]

def measure(h, G, ground=True):
    W = h['W']
    s = float((W * G).sum() / (G * G).sum()) if (G * G).sum() > 0 else 0.0
    nW = np.linalg.norm(W)
    r = float(np.linalg.norm(W - s * G) / nW)
    rp = float(np.linalg.norm(W - max(s, 0) * G) / nW)
    out = dict(s=s, r=r, r_plus=rp, inertia_G=inertia(G), inertia_W_minus_sG=inertia(W - s * G))
    if ground:
        ev, V = eigh((G + G.T) / 2)
        c = V[:, 0]; z = zeros(h, c)
        nul = int((np.abs(ev) <= 1e-10 * max(abs(ev).max(), 1e-300)).sum())
        out.update(G_eig_min=float(ev[0]), nullity=nul, degenerate=nul > 1, zeros=[round(t, 4) for t in z[:8]], dist=dist(z))
    return out

def t1(h, kind, sample):
    ns = list(range(1, h['N'] + 1))
    pts = [0.5 * math.log(n) if sample == 'half' else math.log(n) for n in ns]
    keep = [i for i, p in enumerate(pts) if p <= h['a'] + 1e-12]
    if kind == 'A': u2 = np.array([240.0 * sigma3(n) / n ** 2 for n in ns])
    else: u2 = np.array([2.0 * sigma3(n) * vm(n) / (math.sqrt(n) * (1 + n ** 3)) for n in ns])
    P = h['phi_at']([pts[i] for i in keep]); w2 = u2[keep]
    return (P * w2) @ P.T, len(keep), int((w2 > 0).sum())

BR = {q: json.load(open(os.path.join(D, 'brandt_%d.json' % q))) for q in (167, 1009)}
def t2(h, q, e_spec, sample):
    b = BR[q]; hh = b['h']; wgt = np.array(b['weights'], float); M = np.diag(1.0 / wgt)
    Tn = {int(n): np.array(m, float) for n, m in b['T'].items()}
    for n in Tn: assert np.allclose(M @ Tn[n], Tn[n].T @ M)          # self-adjoint in the Eichler metric (column convention)
    # Eisenstein (photon) vector: T_p eta = (p+1) eta
    p = 2 if q != 2 else 3
    ev, EV = np.linalg.eig(Tn[p]); eta = np.real(EV[:, int(np.argmin(abs(ev - (p + 1))))])
    assert abs(ev[int(np.argmin(abs(ev - (p + 1))))] - (p + 1)) < 1e-8
    for n in Tn: assert np.allclose(Tn[n] @ eta, (sum(d for d in range(1, n + 1) if n % d == 0)) * eta)
    ip = lambda u, v: float(u @ M @ v)
    if e_spec[0] == 'basis': base = np.zeros(hh); base[e_spec[1]] = 1.0
    else: base = np.random.RandomState(e_spec[1]).randn(hh)
    e = base - ip(eta, base) / ip(eta, eta) * eta
    e = e * math.sqrt(6.0 / ip(e, e))
    ns = list(range(1, h['N'] + 1))
    pts = [0.5 * math.log(n) if sample == 'half' else math.log(n) for n in ns]
    keep = [i for i, pp in enumerate(pts) if pp <= h['a'] + 1e-12]
    vecs = [Tn[ns[i]] @ e for i in keep]
    K = np.array([[ip(u, v) for v in vecs] for u in vecs])
    P = h['phi_at']([pts[i] for i in keep]) * np.array([ns[i] ** -0.5 for i in keep])
    return P @ K @ P.T, len(keep), hh - 1

res = {'J': J, 'levels': {}}
E_SPECS = [('basis', 0), ('basis', 1), ('basis', 2), ('basis', 3), ('rand', 0), ('rand', 1), ('rand', 2)]
for x in LEVELS:
    h = harness(x); W = h['W']; L = {}
    L['harness'] = dict(a=h['a'], N=h['N'], gram_err=float(np.abs(h['Gram'] - np.eye(J)).max()),
                        W_eig_min=float(np.linalg.eigvalsh(W)[0]), W_eig_max=float(np.linalg.eigvalsh(W)[-1]), W_inertia=inertia(W),
                        symmetric_err=float(np.abs(W - W.T).max()))
    L['T0_W_ground'] = measure(h, W)
    for kind in ('B', 'A'):
        G, nk, nn = t1(h, kind, 'half'); m = measure(h, G); m.update(n_samples=nk, n_nonzero_weights=nn, rank=m['inertia_G'][0]); L['T1-' + kind] = m
        G, nk, nn = t1(h, kind, 'log'); m = measure(h, G, ground=False); m.update(n_samples=nk, n_nonzero_weights=nn, rank=m['inertia_G'][0]); L['T1-' + kind + '_logn'] = m
    for q in (167, 1009):
        G, nk, cd = t2(h, q, E_SPECS[0], 'half'); m = measure(h, G); m.update(n_samples=nk, rank=m['inertia_G'][0], cusp_dim=cd); L['T2-%d' % q] = m
        rs = []
        for es in E_SPECS[1:]:
            Gv, _, _ = t2(h, q, es, 'half'); mv = measure(h, Gv); rs.append(dict(e=list(es), r=mv['r'], r_plus=mv['r_plus'], s=mv['s'], d_g1=mv['dist'][0], rank=mv['inertia_G'][0]))
        L['T2-%d_variants' % q] = rs
        G, nk, cd = t2(h, q, E_SPECS[0], 'log'); m = measure(h, G, ground=False); m.update(n_samples=nk, rank=m['inertia_G'][0]); L['T2-%d_logn' % q] = m
    rr, ss, dd = [], [], []
    for seed in range(20):
        X = np.random.RandomState(seed).randn(J, J); R = X @ X.T; R *= np.trace(W) / np.trace(R)
        m = measure(h, R); rr.append(m['r']); ss.append(m['s']); dd.append(m['dist'])
    L['T3'] = dict(r_median=float(np.median(rr)), r_min=float(min(rr)), r_max=float(max(rr)), s_median=float(np.median(ss)),
                   d_g1_median=float(np.median([d[0] for d in dd])), d_g1_min=float(min(d[0] for d in dd)),
                   d_g2_median=float(np.median([d[1] for d in dd])), d_g2_min=float(min(d[1] for d in dd)),
                   hits_g1_within_0_1=int(sum(d[0] < 0.1 for d in dd)), hits_g1_within_1=int(sum(d[0] < 1 for d in dd)), seeds=20)
    res['levels'][str(x)] = L
    print('x=%s done %.1fs  r: T1B %.4f T1A %.4f T2-167 %.4f T2-1009 %.4f T3med %.4f' % (
        x, time.time() - t0, L['T1-B']['r'], L['T1-A']['r'], L['T2-167']['r'], L['T2-1009']['r'], L['T3']['r_median']), flush=True)
    json.dump(res, open(os.path.join(D, 'cand_theta.json'), 'w'), indent=1)
res['secs'] = round(time.time() - t0, 1)
json.dump(res, open(os.path.join(D, 'cand_theta.json'), 'w'), indent=1)
