# Quick test (CLAUDE.md "Try it first"): is there a level-3 Wilson-loop certificate for the sealed door
# RH.Bootstrap.StepThree.widen_three_of_wilson_loops: K, a, b, c with, for every tau > 0,
#   Ex 3 tau + sum_k a_k cos(tau (k+3) log 2) + sum_k b_k cos(tau (k+2) log 3) + c photonK(log 4, tau) >= 0 ?
# Ex 3 tau = archKernel tau + log 2 (1 - poissonK(1/sqrt 2, tau log 2)) + log 3 (1 - poissonK(1/sqrt 3, tau log 3)),
# archKernel tau = Re digamma(1/4 + i tau/2) - log pi (Def_RH_Triangle_HornWick / RH.Thesis), poissonK r th =
# (1 - r^2)/(1 - 2 r cos th + r^2), photonK L tau = int_{-L}^{L} cosh(t/2) cos(tau t) dt (closed form below).
# LP: maximise eps subject to the kernel >= eps on a fine grid. Run: sage -python wilson3_lp.py
import numpy as np, mpmath as mp
from scipy.optimize import linprog
L2, L3, L4 = np.log(2), np.log(3), np.log(4)
def arch(t): return float(mp.re(mp.digamma(mp.mpf(1)/4 + 1j*t/2))) - np.log(np.pi)
def pk(r, th): return (1 - r*r)/(1 - 2*r*np.cos(th) + r*r)
def Ex3(t): return arch(t) + L2*(1 - pk(1/np.sqrt(2), t*L2)) + L3*(1 - pk(1/np.sqrt(3), t*L3))
def photonK(L, t):
    if t == 0: return 4*np.sinh(L/2)
    return 2*(0.5*np.sinh(L/2)*np.cos(t*L) + t*np.cosh(L/2)*np.sin(t*L)) / (0.25 + t*t)
for K in (4, 8, 16, 24, 32):
    for T in (60.0,):
        taus = np.concatenate([np.linspace(1e-4, 10, 4000), np.linspace(10, T, 4000)])
        E = np.array([Ex3(t) for t in taus])
        cols = [np.cos(taus*(k+3)*L2) for k in range(K)] + [np.cos(taus*(k+2)*L3) for k in range(K)] + [np.array([photonK(L4, t) for t in taus])]
        A = np.stack(cols, axis=1)                       # kernel = E + A @ w
        nv = A.shape[1]
        # variables: w (nv, free, bounded), eps; maximise eps:  -(E + A w) + eps <= 0
        Aub = np.hstack([-A, np.ones((len(taus), 1))]); bub = E
        bounds = [(-50, 50)]*nv + [(None, 5)]
        res = linprog(c=np.r_[np.zeros(nv), -1.0], A_ub=Aub, b_ub=bub, bounds=bounds, method="highs")
        if res.status == 0:
            w = res.x[:nv]; eps = res.x[-1]
            kern = E + A @ w
            # check on a 10x finer grid and further out
            fine = np.concatenate([np.linspace(1e-5, 10, 40000), np.linspace(10, 400, 40000)])
            Af = np.stack([np.cos(fine*(k+3)*L2) for k in range(K)] + [np.cos(fine*(k+2)*L3) for k in range(K)] + [np.array([photonK(L4, t) for t in fine])], axis=1)
            Ef = np.array([Ex3(t) for t in fine])
            kf = Ef + Af @ w
            print(f"K={K}: LP eps={eps:.5f}  min on grid={kern.min():.5f}  min on fine grid to 400={kf.min():.5f} at tau={fine[kf.argmin()]:.4f}  c={w[-1]:.4f}  sum|a|+|b|={np.abs(w[:-1]).sum():.3f}")
        else:
            print(f"K={K}: LP status {res.status} {res.message}")
