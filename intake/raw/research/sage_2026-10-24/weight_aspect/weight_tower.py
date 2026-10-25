"""
weight_tower.py -- item (3) of K3: family Weil forms of S_k(Gamma0(167)) newforms, k = 2..12, on the joint_weil spans (2026-10-24).

The CM-vector (eta row) construction of item (2) is a weight-2 Brandt-module object; it is not transported to k > 2 here
(that needs Gross's higher-weight Brandt modules with harmonic-polynomial coefficients; not built). Instead, per k:
  (U) unweighted family average over the newforms f of level p:  (1/d_new) sum_f W_{L(f)}
      Lambda_U(q^m) = (Tr T(q^m) - q^{k-1} Tr T(q^{m-2})) / (d_new q^{m(k-1)/2}) log q   (traces on the new space; q != p),
      Lambda_U(p)   = Tr(U_p | new) / (d_new p^{(k-1)/2}) log p;  traces from es_lib (weight_tower.json).
  (H) harmonic (Petersson) average, normalised to total weight 1, over an orthogonal basis of S_k(Gamma0(p)):
      Delta_k(1, n) = sum_f omega_f lambda_f(n) = delta_{n,1} + 2 pi i^{-k} sum_{c = 0 mod p} S(1, n; c)/c J_{k-1}(4 pi sqrt n / c)
      Lambda_H(q^m) = (Delta(1, q^m) - Delta(1, q^{m-2})) log q / Delta(1, 1),   Lambda_H(p) = Delta(1, p) log p / Delta(1, 1).
      (k = 12: the basis includes the two old forms from Delta; their weight is inside Delta_k.)
  Arch_k: Gamma_C(s + (k-1)/2), conductor p:  k_k(tau) = 2 Re psi(k/2 + i tau) + log(p/4 pi^2)  (arch_general, mus (k-1)/2, (k+1)/2).
  W_k^U = Arch_k - Comb_U,  W_k^H = Arch_k - Comb_H.
Fit (the hypothesis): Arch_108 (kernel 2 Re psi(1/2 + i tau) + log(108/4 pi^2)) against combinations of Arch_k, k = 2..12:
  nonnegative least squares, signed least squares, the pencil family c x^{k-2}; relative Frobenius residual in
  L2-orthonormal coordinates; also the kernels themselves on tau in [0, 20].
Usage: python3 weight_tower.py     -> weight_tower_weil.json, stdout
"""
import os, sys, json, math, time, importlib.util
import numpy as np
from scipy.special import jv, psi
from scipy.optimize import nnls
from scipy.linalg import eigh

HERE = os.path.dirname(os.path.abspath(__file__))
def _imp(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
jw = _imp('joint_weil', os.path.join(HERE, '..', 'joint_weil', 'joint_weil.py'))
pw = _imp('pentagonal_weil', os.path.join(HERE, '..', 'pentagonal_rows', 'pentagonal_weil.py'))
P = 167
KS = [2, 4, 6, 8, 10, 12]
TW = json.load(open(os.path.join(HERE, 'weight_tower.json')))
REC = TW['levels'][str(P)]
WINDOWS = (46, 185)
JK = {2: 400, 4: 120, 6: 80, 8: 60, 10: 60, 12: 60}     # Kloosterman moduli c = p j, j <= JK[k]


def tau_ramanujan(nmax):
    c = [0] * (nmax + 1); c[0] = 1
    for n in range(1, nmax + 1):           # prod (1 - q^n)^24
        for _ in range(24):
            for i in range(nmax, n - 1, -1):
                c[i] -= c[i - n]
    return [0] + c[:nmax]                  # tau(n) = coefficient of q^n in q prod(...)


def ppow_list(N):
    out = []
    for n in range(2, N):
        for q in range(2, n + 1):
            if n % q == 0:
                m, r = 0, n
                while r % q == 0:
                    r //= q; m += 1
                if r == 1:
                    out.append((n, q, m))
                break
    return out


def kloosterman_table(ns, J):
    """S(1, n; c) for c = P j, j = 1..J, n in ns."""
    S = np.zeros((len(ns), J))
    nsa = np.array(ns, dtype=np.int64)
    for j in range(1, J + 1):
        c = P * j
        x = np.array([v for v in range(1, c) if math.gcd(v, c) == 1], dtype=np.int64)
        xi = np.array([pow(int(v), -1, c) for v in x], dtype=np.int64)
        ph = (x[None, :] + (nsa[:, None] * xi[None, :]) % c) % c
        S[:, j - 1] = np.cos(2 * np.pi * ph / c).sum(axis=1)
    return S


def delta_pet(k, ns, S, J):
    cs = P * np.arange(1, J + 1)
    out = {}
    for i, n in enumerate(ns):
        terms = S[i, :J] / cs * jv(k - 1, 4 * np.pi * math.sqrt(n) / cs)
        out[n] = (1.0 if n == 1 else 0.0) + 2 * np.pi * (-1) ** (k // 2) * terms.sum()
    return out


def onb(X, Nm):
    ev, V = eigh(Nm)
    R = V @ np.diag(ev ** -0.5) @ V.T
    return R @ X @ R


def main():
    t0 = time.time()
    tau = tau_ramanujan(200)
    NW = max(WINDOWS)
    pp = ppow_list(NW)
    ns = [1] + [n for n, q, m in pp] + sorted(set(q ** (m - 2) for n, q, m in pp if m >= 3))
    ns = sorted(set(ns))
    S = kloosterman_table(ns, max(JK.values()))
    print('Kloosterman table %d n x %d moduli (%.1fs)' % (len(ns), max(JK.values()), time.time() - t0))
    lamU, lamH, info = {}, {}, {}
    for k in KS:
        r = REC[str(k)]
        dnew = r['dim_new']
        trn = {int(n): float(eval(v)) for n, v in r['trace_new (p !| n)'].items()}
        trp_full = float(eval(r['trace_full'][str(P)])) if str(P) in r['trace_full'] else None
        trp_new = trp_full - (tau[P] if r['dim_old'] else 0)    # U_p on the old 2-space from Delta has trace tau(p)
        J = JK[k]
        D = delta_pet(k, ns, S, J)
        Dh = delta_pet(k, ns, S, J // 2)
        lu, lh = {}, {}
        for n, q, m in pp:
            if q == P:
                lu[n] = trp_new / (dnew * P ** ((k - 1) / 2.0)) * math.log(P)
                lh[n] = D[n] / D[1] * math.log(P)
                continue
            t_m = trn[n]; t_m2 = trn[q ** (m - 2)] if m >= 2 else 0.0
            if m == 2: t_m2 = trn[1]
            lu[n] = (t_m - q ** (k - 1) * t_m2) / (dnew * q ** (m * (k - 1) / 2.0)) * math.log(q)
            d_m2 = (D[q ** (m - 2)] if m >= 3 else (D[1] if m == 2 else 0.0))
            lh[n] = (D[n] - d_m2) / D[1] * math.log(q)
        lamU[k], lamH[k] = lu, lh
        info[k] = {'dim': r['dim'], 'dim_new': dnew, 'Delta(1,1) (total harmonic weight)': D[1],
                   'Delta(1,1) truncation change J/2 -> J': D[1] - Dh[1],
                   'max_n |Delta(1,n) change J/2 -> J|': max(abs(D[n] - Dh[n]) for n in D),
                   'Lambda_U(q^2)/log q for q = 2,3,5,7 (Serre/Plancherel: 1/q - 1 at large p)': [lu[q * q] / math.log(q) for q in (2, 3, 5, 7)],
                   'Lambda_H(q^2)/log q for q = 2,3,5,7 (Sato-Tate identity channel: -1)': [lh[q * q] / math.log(q) for q in (2, 3, 5, 7)],
                   'Lambda_U(q)/log q for q = 2,3,5,7': [lu[q] / math.log(q) for q in (2, 3, 5, 7)],
                   'Lambda_H(q)/log q for q = 2,3,5,7': [lh[q] / math.log(q) for q in (2, 3, 5, 7)]}
        print('k=%2d dim_new %3d  Delta(1,1) = %.6f (J/2->J change %.1e, max_n %.1e)  Lambda_U(4)/log2 %.4f  Lambda_H(4)/log2 %.4f' % (
            k, dnew, D[1], D[1] - Dh[1], info[k]['max_n |Delta(1,n) change J/2 -> J|'], lu[4] / math.log(2), lh[4] / math.log(2)))
    out = {'p': P, 'ks': KS, 'info': {str(k): v for k, v in info.items()}, 'windows': {}}
    # kernels on tau grid
    tg = np.linspace(0, 20, 4001)
    Kk = {k: 2 * psi(k / 2.0 + 1j * tg).real + math.log(P / (4 * math.pi ** 2)) for k in KS}
    K108 = 2 * psi(0.5 + 1j * tg).real + math.log(108 / (4 * math.pi ** 2))
    Amat = np.array([Kk[k] for k in KS]).T
    c_nn, rn = nnls(Amat, K108)
    c_ls = np.linalg.lstsq(Amat, K108, rcond=None)[0]
    out['kernel_fit_tau_0_20'] = {'k_108(0)': float(K108[0]), 'k_k(0)': {str(k): float(Kk[k][0]) for k in KS},
                                  'NNLS coeffs': c_nn.tolist(), 'NNLS rel L2 residual': float(rn / np.linalg.norm(K108)),
                                  'signed LS coeffs': c_ls.tolist(),
                                  'signed LS rel residual': float(np.linalg.norm(Amat @ c_ls - K108) / np.linalg.norm(K108))}
    print('kernel fit on tau in [0,20]: NNLS coeffs %s rel res %.3f; signed LS coeffs %s rel res %.2e' % (
        np.round(c_nn, 4), out['kernel_fit_tau_0_20']['NNLS rel L2 residual'], np.round(c_ls, 2),
        out['kernel_fit_tau_0_20']['signed LS rel residual']))
    for N in WINDOWS:
        L = math.log(N)
        for kind in ('thesis', 'cosine'):
            win = jw.Window(L, kind)
            Nm = win.Nm
            tol = 3e-8
            E = lambda X: jw.geig(X, Nm)[0]
            A108 = win.arch108()
            res = {'N': N, 'kind': kind, 'Arch_108 eig': E(A108).tolist(), 'per_k': {}}
            Arch = {}
            for k in KS:
                Ak = pw.arch_general(win, float(P), [(k - 1) / 2.0, (k + 1) / 2.0])
                Arch[k] = Ak
                ppw = [(n, q, m) for n, q, m in pp if n < N]
                nsw = np.array([n for n, q, m in ppw])
                CU = win.comb(nsw, np.array([lamU[k][n] for n in nsw]))
                CH = win.comb(nsw, np.array([lamH[k][n] for n in nsw]))
                eA, eU, eH = E(Ak), E(CU), E(CH)
                WU, WH = Ak - CU, Ak - CH
                res['per_k'][str(k)] = {'Arch_k eig min/max': [float(eA[0]), float(eA[-1])], 'Arch_k trace(Nm^-1 A)': float(eA.sum()),
                                        'Comb_U eig min/max': [float(eU[0]), float(eU[-1])], 'Comb_H eig min/max': [float(eH[0]), float(eH[-1])],
                                        '||Comb_U - Comb_H||_F': float(np.linalg.norm(onb(CU - CH, Nm))),
                                        'W_U min eig, #neg': [float(E(WU)[0]), int(np.sum(E(WU) < -tol))],
                                        'W_H min eig, #neg': [float(E(WH)[0]), int(np.sum(E(WH) < -tol))],
                                        '||Arch_k - Arch_108||_F / ||Arch_108||_F': float(np.linalg.norm(onb(Ak - A108, Nm)) / np.linalg.norm(onb(A108, Nm)))}
            # fits of Arch_108 by combinations of Arch_k
            X = np.array([onb(Arch[k], Nm).ravel() for k in KS]).T
            y = onb(A108, Nm).ravel()
            ny = np.linalg.norm(y)
            cn, rr = nnls(X, y)
            cl = np.linalg.lstsq(X, y, rcond=None)[0]
            # with a free conductor shift (signed multiple of the Gram)
            X2 = np.hstack([X, onb(win.A0, Nm).ravel()[:, None]])
            cn2 = nnls(np.hstack([X2, -X2[:, -1:]]), y)[0]
            r2 = np.linalg.norm(np.hstack([X2, -X2[:, -1:]]) @ cn2 - y) / ny
            # pencil family c x^{k-2}
            best = (None, None, 9e9)
            for x in np.linspace(-1.5, 1.5, 3001):
                v = X @ np.array([x ** (k - 2) for k in KS])
                c = float(v @ y / (v @ v)) if v @ v > 0 else 0.0
                rres = np.linalg.norm(c * v - y) / ny
                if rres < best[2]:
                    best = (float(x), c, float(rres))
            res['fit'] = {'NNLS coeffs (k=2..12)': cn.tolist(), 'NNLS rel Frobenius residual': float(rr / ny),
                          'NNLS fitted matrix eig': E(np.reshape(X @ cn, (win.M, win.M))).tolist() if False else None,
                          'signed LS coeffs': cl.tolist(), 'signed LS rel residual': float(np.linalg.norm(X @ cl - y) / ny),
                          'NNLS + free conductor (signed Gram multiple) coeffs': (cn2[:-2].tolist() + [float(cn2[-2] - cn2[-1])]),
                          'NNLS + free conductor rel residual': float(r2),
                          'pencil c x^{k-2}: best x, c, rel residual': list(best),
                          'zero fit (residual 1 means nothing explained)': 1.0}
            # does any nonnegative combination have a negative direction (Arch_108 has one)?
            res['fit']['min eig of NNLS fit (Arch_108 min eig %.4f)' % E(A108)[0]] = float(
                E(sum(cn[i] * Arch[k] for i, k in enumerate(KS)))[0])
            out['windows']['%s_%d' % (kind, N)] = res
            f = res['fit']
            print('N=%3d %-6s NNLS c=%s res %.3f | signed LS res %.2e c=%s | +cond res %.3f | pencil x=%.3f c=%.3f res %.3f' % (
                N, kind, np.round(cn, 4), f['NNLS rel Frobenius residual'], f['signed LS rel residual'], np.round(cl, 1),
                f['NNLS + free conductor rel residual'], best[0], best[1], best[2]))
            for k in KS:
                pk = res['per_k'][str(k)]
                print('    k=%2d Arch eig [%.4f, %.4f]  CombU [%.4f, %.4f]  CombH [%.4f, %.4f]  |CU-CH| %.4f  W_U min %.4f (%d neg)  W_H min %.4f (%d neg)  |A_k-A108|/|A108| %.3f' % (
                    k, *pk['Arch_k eig min/max'], *pk['Comb_U eig min/max'], *pk['Comb_H eig min/max'], pk['||Comb_U - Comb_H||_F'],
                    *pk['W_U min eig, #neg'], *pk['W_H min eig, #neg'], pk['||Arch_k - Arch_108||_F / ||Arch_108||_F']))
    out['lambda_U'] = {str(k): {str(n): v for n, v in lamU[k].items()} for k in KS}
    out['lambda_H'] = {str(k): {str(n): v for n, v in lamH[k].items()} for k in KS}
    json.dump(out, open(os.path.join(HERE, 'weight_tower_weil.json'), 'w'), indent=1, default=float)
    print('wrote weight_tower_weil.json (%.1fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
