"""u167_wick step 3: does any tau in C satisfy sqrt(p)*2cos(tau log p) = a_f(p) for p = 2,3,5,7,11,13 simultaneously?
(repo heckeW p g = sqrt p (g(w+log p)+g(w-log p)) acts on g-hat(tau) by sqrt p * 2 cos(tau log p); photon at tau = +-i/2 gives p+1.)
Usage: sage -python s3_hecke.py [nfake]   (numpy/scipy; /usr/bin/python3 has no numpy; reads data/brandt167_repo_order.json)"""
import json, math, sys, time
import numpy as np
from scipy.optimize import least_squares
D = 'compute/receipts/2026-11-02_u167_wick/data/'
d = json.load(open(D + 'brandt167_repo_order.json'))
w = np.array(d['w'], float); N = np.diag(w / 6.0); Ns = np.sqrt(np.diag(N))
P = [2, 3, 5, 7, 11, 13]
def Ssym(p): Tm = np.array(d['B'][str(p)], float).T; return (Ns[:, None] * Tm) / Ns[None, :]
ev, EV = np.linalg.eigh((Ssym(2) + Ssym(2).T) / 2)
a = {}
for p in P:
    Sp = Ssym(p); M = EV.T @ Sp @ EV
    off = abs(M - np.diag(np.diag(M))).max(); assert off < 1e-9, (p, off)
    a[p] = np.diag(M).copy()
A = np.array([[a[p][k] for p in P] for k in range(15)])            # 15 x 6, row k = eigenvector k (sorted by a(2))
print('max off-diagonal of S_p in the T2 eigenbasis (simultaneous eigenvectors): ok')
print('Deligne check max |a_f(p)|/(2 sqrt p) over cusp:', max(abs(A[k, i]) / (2 * math.sqrt(p)) for k in range(14) for i, p in enumerate(P)))
C = A / (2 * np.sqrt(np.array(P, float)))[None, :]               # target cos values
logp = np.log(np.array(P, float))
# grid: Re in [0,80], Im in [0,3] (symmetries: tau -> -tau and tau -> conj(tau) leave the residual unchanged)
ur = np.arange(0, 80.0001, 0.02); vi = np.arange(0, 3.0001, 0.05)
UU, VV = np.meshgrid(ur, vi, indexing='ij'); TAU = (UU + 1j * VV).ravel()
COS = np.cos(TAU[:, None] * logp[None, :])                      # (n_grid, 6) complex
def rho_grid(c): return np.sqrt(np.mean(np.abs(COS - c[None, :]) ** 2, axis=1))
def polish(c, t0):
    f = lambda z: np.concatenate([(np.cos((z[0] + 1j * z[1]) * logp) - c).real, (np.cos((z[0] + 1j * z[1]) * logp) - c).imag])
    r = least_squares(f, [t0.real, t0.imag], bounds=([0, 0], [80, 3]))
    return complex(r.x[0], r.x[1]), math.sqrt(np.sum(r.fun ** 2) / len(logp))
def best(c, ntop=6):
    rg = rho_grid(c); idx = np.argpartition(rg, ntop)[:ntop]; out = []
    for i in idx: out.append(polish(c, TAU[i]))
    return min(out, key=lambda t: t[1])
res = {}
t0 = time.time()
# photon check (index 14, eigenvalue 3)
k0 = 14
ph = best(C[k0]); print('photon: best tau', ph[0], 'rho', ph[1], '(expect i/2, 0)')
rho_i2 = math.sqrt(np.mean(np.abs(np.cos(0.5j * logp) - C[k0]) ** 2)); print('photon rho at tau = i/2:', rho_i2)
z = np.array(json.load(open('intake/raw/plans_2026-11-02/fold_test/zeros_zeta.json'))['zeros'], float); z = z[z <= 80]
COSZ = np.cos(z[:, None] * logp[None, :])
cus = []
for k in range(14):
    b = best(C[k]); rz = np.sqrt(np.mean((COSZ - C[k][None, :]) ** 2, axis=1)); jz = int(np.argmin(rz))
    cus.append(dict(k=k, a2=float(A[k, 0]), a=[float(x) for x in A[k]], tau=[b[0].real, b[0].imag], rho=b[1], rho_best_zero=float(rz[jz]), best_zero=float(z[jz]),
                    dist_tau_to_zero=float(np.min(np.abs(z - b[0].real)))))
print('cusp eigenvectors: (k, a2, best tau, rho, best-zero rho at zero)')
for r in cus: print(' %2d  a2=%+.4f  tau=%.4f%+.4fi  rho=%.4f   nearest-zero-best rho=%.4f at gamma=%.4f' % (r['k'], r['a2'], r['tau'][0], r['tau'][1], r['rho'], r['rho_best_zero'], r['best_zero']))
# fake Sato-Tate control
rng = np.random.RandomState(0)
def st(n):
    out = []
    while len(out) < n:
        th = rng.uniform(0, math.pi); 
        if rng.uniform() < math.sin(th) ** 2: out.append(math.cos(th))
    return np.array(out)
NF = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
fake = np.array([best(st(6), ntop=3)[1] for _ in range(NF)])
print('fake Sato-Tate (%d): rho quantiles 5/25/50/75/95 %%:' % NF, np.round(np.percentile(fake, [5, 25, 50, 75, 95]), 4), 'min', fake.min())
for r in cus: r['pct_vs_fake'] = float((fake < r['rho']).mean())
print('percentile of each cusp f within fakes (fraction of fakes with smaller rho):', [round(r['pct_vs_fake'], 3) for r in cus])
json.dump(dict(primes=P, A=A.tolist(), photon=dict(tau=[ph[0].real, ph[0].imag], rho=ph[1]), cusp=cus, fake_rho=fake.tolist(), secs=time.time() - t0),
          open(D + 's3_hecke.json', 'w'), indent=1)
print('secs', round(time.time() - t0, 1))
