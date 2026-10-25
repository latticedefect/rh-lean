"""173: sector design at finite sections (task #13). Registered 2026-07-05.
EVEN6 section at x in {5, 13}; M = P - C + A at sigma = 1/2 (158's builders);
sectors v_j = section vector of ghat_k(gamma_j), first N zeros; NNLS fit
of nonneg w_j in M - P ~ sum_j w_j v_j v_j^T. Data only."""

import json, os, time
import numpy as np
import mpmath as mp
from scipy.optimize import nnls

mp.mp.dps = 25
T0 = time.time()
HALF = mp.mpf(1)/2
EPS = mp.mpf('1e-10')
EVEN6 = [1, 3, 5, 7, 9, 11]
NM = 6

def prime_powers_upto(x):
    out = []
    n = 2
    while n <= x:
        m, p = n, None
        for q in range(2, n+1):
            if n % q == 0: p = q; break
        pk = p
        while pk < n: pk *= p
        if pk == n: out.append((n, math_log(n), math_log(p)))
        n += 1
    return out
import math
math_log = math.log

NZ = 100
print("computing %d zeros..." % NZ, flush=True)
GAMMAS = [float(mp.im(mp.zetazero(j))) for j in range(1, NZ+1)]
print("  gamma_1..3 = %.6f %.6f %.6f ; gamma_%d = %.4f" % (GAMMAS[0], GAMMAS[1], GAMMAS[2], NZ, GAMMAS[-1]), flush=True)

results = {}
for X in [5, 13]:
    L = mp.log(X)
    def a_k(k): return mp.pi*k/L
    def M01(k, c):
        a = a_k(k)
        return mp.sqrt(2/L)*mp.e**(-c*L/2)*a*(1-(-1)**k*mp.e**(c*L))/(a*a+c*c)
    def corr6(i, j, t):
        ai, aj = a_k(i), a_k(j)
        U = L - t; d, s = ai-aj, ai+aj; ph = aj*t
        def C(w, phase):
            if abs(w) < mp.mpf('1e-30'): return U*mp.cos(phase)
            return (mp.sin(w*U+phase)-mp.sin(phase))/w
        return (1/L)*(C(d,-ph)-C(s,ph))
    def A6sym(i, j, u): return (corr6(i,j,u)+corr6(j,i,u))/2
    def arch_entry(i, j):
        A0 = A6sym(i,j,mp.mpf(0))
        def f(u):
            K = mp.e**(-u/2)
            return (mp.e**(-2*u)*A0 - K*A6sym(i,j,u))/(1-mp.e**(-2*u))
        core = mp.quad(f, [EPS, L])
        return (-mp.euler-mp.log(mp.pi))*A0 + 2*(core+f(EPS)*EPS) - A0*mp.log(1-mp.e**(-2*L))
    def ghat(k, tau):
        a = a_k(k); tau = mp.mpf(tau)
        sgn = mp.mpf((-1)**((k-1)//2))
        if abs(tau-a) < mp.mpf('1e-25'):
            return sgn*mp.sqrt(2/L)*(L/2 + mp.sin(a*L)/(2*a))
        return sgn*mp.sqrt(2/L)*(mp.sin((a-tau)*L/2)/(a-tau) + mp.sin((a+tau)*L/2)/(a+tau))
    # blocks
    leg = [M01(k, -HALF) for k in EVEN6]
    P = np.array([[2*float(leg[i]*leg[j]) for j in range(NM)] for i in range(NM)])
    TEETH = [(n, ln, lam) for (n, ln, lam) in prime_powers_upto(X) if ln < float(L)]
    C = np.zeros((NM, NM))
    for (n, ln, lam) in TEETH:
        wgt = lam*2*n**(-0.5)
        for i in range(NM):
            for j in range(NM):
                C[i, j] += wgt*float(A6sym(EVEN6[i], EVEN6[j], mp.mpf(ln)))
    A = np.array([[float(arch_entry(EVEN6[i], EVEN6[j])) for j in range(NM)] for i in range(NM)])
    M = P - C + A
    target = M   # THE ATOMIC FORM: M = 2 sum_gamma v v^T (pole INSIDE the balance, per 152)
    # sector vectors
    V = np.array([[float(ghat(EVEN6[k], g)) for k in range(NM)] for g in GAMMAS])  # NZ x 6
    tvec = target[np.triu_indices(NM)]
    res_vs_N, w_full = [], None
    for N in [10, 20, 40, 70, 100]:
        D = np.array([np.outer(V[j], V[j])[np.triu_indices(NM)] for j in range(N)]).T
        w, rnorm = nnls(D, tvec)
        res_vs_N.append((N, float(rnorm), float(np.max(w)), float(np.min(w[w>0])) if (w>0).any() else 0.0))
        if N == NZ: w_full = w
    Vg = V[:40] @ V[:40].T
    cond40 = float(np.linalg.cond(Vg))
    evsM = np.linalg.eigvalsh(M)
    results[str(X)] = dict(teeth=len(TEETH), res_vs_N=res_vs_N,
                           w_first10=[float(x) for x in w_full[:10]],
                           n_active=int(np.sum(w_full > 1e-12)),
                           gram40_cond=cond40, qmin=float(evsM[0]),
                           target_norm=float(np.linalg.norm(tvec)))
    print(f"x={X}: teeth={len(TEETH)} qmin={evsM[0]:.3e} |target|={np.linalg.norm(tvec):.4f} cond(Gram40)={cond40:.2e}")
    for (N, r, wmax, wmin) in res_vs_N:
        print(f"   N={N:3d} residual={r:.6e} wmax={wmax:.4f} wmin+={wmin:.4f}")
    print(f"   w_1..10 = {[round(float(x),4) for x in w_full[:10]]}  active={int(np.sum(w_full>1e-12))}/{NZ}")

with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/173_sector_design.json", "w") as f:
    json.dump(dict(script="173_sector_design", gammas=GAMMAS[:20], results=results,
                   runtime=time.time()-T0), f, indent=1)
print("done  (%.0fs)" % (time.time()-T0))
