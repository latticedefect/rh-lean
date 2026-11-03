"""u167_wick step 4c (K4): Hecke-translate windows g_n = T_n^W g0 (T_p^W = repo heckeW p; T_{p^{k+1}} = T_p T_{p^k} - p T_{p^{k-1}}; multiplicative)
with the FORCED image U g_n = B(n) e.  Test:  W(g_n, g_m)  vs  -B_L(B(n)e, B(m)e) = sum_f c_f^2 a_f(n) a_f(m) on the cusp (photon-free seed).
W(g_n,g_m) = (1/pi) int_0^inf g0-hat^2 lam_n lam_m omega_x,  omega_x = k - 2 sum_{n'<x} Lambda(n') n'^{-1/2} cos(tau log n')   (M0(g_n) = sigma(n) M0(g0) = 0).
Usage: sage -python s4c_hecke_translate.py   (repo root)"""
import json, math, time, sys
import numpy as np
from scipy.special import psi
from scipy.optimize import nnls
D = 'compute/receipts/2026-11-02_u167_wick/data/'
d = json.load(open(D + 'brandt167_repo_order.json'))
w = np.array(d['w'], float); N = np.diag(w / 6.0); Ns = np.sqrt(np.diag(N))
Bn = {int(n): np.array(v, float) for n, v in d['B'].items()}
S2 = (Ns[:, None] * Bn[2].T) / Ns[None, :]; ev, EV = np.linalg.eigh((S2 + S2.T) / 2)
AF = {n: np.diag(EV.T @ ((Ns[:, None] * Bn[n].T) / Ns[None, :]) @ EV)[:14].copy() for n in range(1, 61)}
def factor(n):
    f = {}; p = 2
    while n > 1:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    return f
# translation operators as {tuple(exponent per prime): coef}, primes list fixed
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23]
def mul(A, B):
    out = {}
    for ka, ca in A.items():
        for kb, cb in B.items():
            k = tuple(x + y for x, y in zip(ka, kb)); out[k] = out.get(k, 0.0) + ca * cb
    return out
def add(A, B, s=1.0):
    out = dict(A)
    for k, c in B.items(): out[k] = out.get(k, 0.0) + s * c
    return out
zero = tuple([0] * len(PR)); ONE = {zero: 1.0}
def Tp(i):
    p = PR[i]; e = [0] * len(PR); e[i] = 1; ep = tuple(e); em = tuple(-x for x in e)
    return {ep: math.sqrt(p), em: math.sqrt(p)}
_cache = {}
def Tpk(i, k):
    if (i, k) in _cache: return _cache[(i, k)]
    if k == 0: r = ONE
    elif k == 1: r = Tp(i)
    else: r = add(mul(Tp(i), Tpk(i, k - 1)), Tpk(i, k - 2), -float(PR[i]))
    _cache[(i, k)] = r; return r
def Tn_op(n):
    r = ONE
    for p, k in factor(n).items(): r = mul(r, Tpk(PR.index(p), k))
    return r
LOGP = np.log(np.array(PR, float))
def shifts(op): return np.array([np.dot(k, LOGP) for k in op]), np.array(list(op.values()))
def lam(op, tau):
    s, c = shifts(op); return (np.cos(np.outer(tau, s)) @ c)
def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            mm = n
            while mm % p == 0: mm //= p
            return math.log(p) if mm == 1 else 0.0
    return 0.0
def bump(u): return np.where(np.abs(u) < 1, (1 - u * u) ** 4, 0.0)
def seed_hat(r, tau):
    """photon-free seed g0 = b(w/r) - (M0(b_r)/M0(b_{r/2})) b(w/(r/2)); returns g0-hat(tau) and M0 check"""
    xg, wg = np.polynomial.legendre.leggauss(1500)
    def hat(rho, tt): ww = (xg + 1) / 2 * rho; wt = wg / 2 * rho; return 2 * (bump(ww / rho) * wt) @ np.cos(np.outer(ww, tt))
    def m0(rho): ww = (xg + 1) / 2 * rho; wt = wg / 2 * rho; return 2 * (bump(ww / rho) * wt) @ np.cosh(ww / 2)
    c = m0(r) / m0(r / 2); return hat(r, tau) - c * hat(r / 2, tau), (m0(r) - c * m0(r / 2))
def run_level(x, r, rng, nfake=200):
    a = 0.5 * math.log(x); Nmax = int(math.floor(math.exp(a - r) + 1e-12)); ns = list(range(1, Nmax + 1))
    T = 150.0; xt, wt = np.polynomial.legendre.leggauss(60)
    tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]) ; wts = np.tile(wt / 2, int(T))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    prime = np.zeros_like(tau)
    for n in range(2, int(x) + 1):
        if n < x:
            L = vm(n)
            if L: prime += L / math.sqrt(n) * np.cos(tau * math.log(n))
    om = k - 2 * prime
    gh, m0chk = seed_hat(r, tau)
    ops = {n: Tn_op(n) for n in ns}
    Lam = np.stack([lam(ops[n], tau) for n in ns], axis=1)              # (tau, #n)
    GW = (Lam * (wts * gh ** 2 * om / math.pi)[:, None]).T @ Lam         # Weil Gram of the Hecke-translate windows
    # support check: max shift + r <= a
    maxsup = max(np.abs(shifts(ops[n])[0]).max() for n in ns) + r
    nW = np.linalg.norm(GW); ewk = np.linalg.eigvalsh(GW)
    AT = np.stack([AF[n] for n in ns], axis=0)                           # (#n, 14)
    iu = np.triu_indices(len(ns))
    def oracle(AFmat):
        cols = np.stack([np.outer(AFmat[:, f], AFmat[:, f])[iu] for f in range(AFmat.shape[1])], axis=1)
        wgt = np.where(iu[0] == iu[1], 1.0, math.sqrt(2.0)); c, _ = nnls(cols * wgt[:, None], GW[iu] * wgt)
        return float(np.linalg.norm((cols @ c - GW[iu]) * wgt) / nW), c
    def scalar_fit(Gb):
        s = float((GW * Gb).sum() / (Gb * Gb).sum()); return s, float(np.linalg.norm(GW - max(s, 0) * Gb) / nW)
    out = dict(x=x, r=r, Nmax=Nmax, max_support_plus_r=float(maxsup), half_support=a, M0_seed=float(m0chk), W_gram_eig_min=float(ewk[0]), W_gram_eig_max=float(ewk[-1]),
               W_gram_neg=int((ewk < -1e-10 * abs(ewk).max()).sum()), n_moments=len(iu[0]))
    G_unif = (AT * (1 / 15.0)) @ AT.T; out['canonical_uniform'] = dict(zip(('s', 'r_plus'), scalar_fit(G_unif)))
    rc = []
    for i in range(15):
        c2 = EV[i, :14] ** 2; rc.append(scalar_fit((AT * c2[None, :]) @ AT.T)[1])
    out['canonical_per_class_rplus'] = [float(min(rc)), float(np.median(rc)), float(max(rc))]
    ro, co = oracle(AT); out['oracle_real'] = dict(r=ro, nnz=int((co > 1e-12 * co.max()).sum()))
    # controls: fake Sato-Tate Hecke eigenvalue sets (14 fake forms), a(p^k) via recursion, multiplicative
    fr, fr_unif = [], []
    for _ in range(nfake):
        A = np.zeros((len(ns), 14))
        for f in range(14):
            th = {}
            for p in PR:
                while True:
                    t_ = rng.uniform(0, math.pi)
                    if rng.uniform() < math.sin(t_) ** 2: th[p] = t_; break
            ap = {p: 2 * math.sqrt(p) * math.cos(th[p]) for p in PR}
            def apk(p, kk, memo={}):
                v = [1.0, ap[p]]
                for j in range(2, kk + 1): v.append(ap[p] * v[-1] - p * v[-2])
                return v[kk]
            for ii, n in enumerate(ns):
                val = 1.0
                for p, kk in factor(n).items(): val *= apk(p, kk)
                A[ii, f] = val
        fr.append(oracle(A)[0]); fr_unif.append(scalar_fit((A * (1 / 15.0)) @ A.T)[1])
    out['fake_oracle'] = dict(median=float(np.median(fr)), p5=float(np.percentile(fr, 5)), min=float(min(fr)), frac_le_real=float((np.array(fr) <= ro).mean()))
    out['fake_canonical_uniform'] = dict(median=float(np.median(fr_unif)), p5=float(np.percentile(fr_unif, 5)), min=float(min(fr_unif)),
                                         frac_le_real=float((np.array(fr_unif) <= out['canonical_uniform']['r_plus']).mean()))
    return out, GW, ns, ops, (tau, wts, gh, om)
rng = np.random.RandomState(3); res = {'levels': []}; t0 = time.time()
for x, r in ((20.09, 0.1), (148.41, 0.2), (1096.63, 0.25)):
    o, GW, ns, ops, (tau, wts, gh, om) = run_level(x, r, rng)
    # time-domain validation of the Fourier shortcut (n = largest <= 4): weilForm of g_n direct
    if x == 20.09:
        n = 4; sh, cf = shifts(ops[n]); xg, wg = np.polynomial.legendre.leggauss(1500)
        def g0(ww):
            c = None
            return None
        # g0 in time domain
        def b(u): return bump(u)
        from scipy.integrate import quad
        def m0f(rho): return quad(lambda t: (1 - (t / rho) ** 2) ** 4 * math.cosh(t / 2), -rho, rho)[0]
        cc = m0f(r) / m0f(r / 2)
        g0t = lambda t: b(np.asarray(t) / r) - cc * b(np.asarray(t) / (r / 2))
        gn = lambda t: sum(c_ * g0t(np.asarray(t) - s_) for s_, c_ in zip(sh, cf))      # g_n(w) = sum c g0(w - shift)   (even shifts)
        a = 0.5 * math.log(x); ww = np.linspace(-a, a, 40001); gv = gn(ww); dw = ww[1] - ww[0]
        comb_dir = 0.0
        for n2 in range(2, int(x) + 1):
            L = vm(n2)
            if L:
                t_ = math.log(n2); comb_dir += L / math.sqrt(n2) * np.trapezoid(gv * np.interp(ww + t_, ww, gv, left=0, right=0), ww)
        lam4 = lam(ops[n], tau)
        comb_f = float(np.sum(wts * (gh * lam4) ** 2 * sum(vm(n2) / math.sqrt(n2) * np.cos(tau * math.log(n2)) for n2 in range(2, int(x) + 1) if n2 < x)) / math.pi)
        o['time_domain_check_primecomb_n4'] = dict(direct=float(comb_dir), fourier=comb_f, rel=float(abs(comb_dir - comb_f) / abs(comb_f)))
        o['time_domain_check_M0_g4'] = float(np.trapezoid(gv * np.exp(-ww / 2), ww))
    res['levels'].append(o)
    print(json.dumps({k: v for k, v in o.items()}, indent=None), flush=True)
res['secs'] = round(time.time() - t0, 1); json.dump(res, open(D + 's4c_hecke_translate.json', 'w'), indent=1)
