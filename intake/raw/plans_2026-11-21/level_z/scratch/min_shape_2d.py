# Quick test (not a receipt): minimise F2(mu) = \int\int log|u - v|^2 dmu dmu + log \int mu^2 over radial probability densities
# on the unit disc (scale invariant). The Gaussian-point Vandermonde's excess per copy is c_K(mu) X + O(1) with
# c_K = F2 + 1 + gamma + L'/L(1, chi_{-4}); the prime ideal theorem for Q(i) forces F2 >= -(1 + gamma + ell) = -1.822825.
# Radial reduction (Jensen): the angular average of log|r e^{it} - s e^{iu}|^2 is log max(r^2, s^2). Area variable u = r^2,
# M annuli of equal area, mass uniform in area inside each.
import numpy as np, mpmath as mp
from scipy.optimize import minimize
GAMMA = float(mp.euler); chi = [0, 1, 0, -1]
ell = float(mp.dirichlet(1, chi, 1) / mp.dirichlet(1, chi))
target = -(1 + GAMMA + ell)

def kernel(M):
    u = np.linspace(0, 1, M + 1); du = 1.0 / M
    def ulogu(t):
        return np.where(t > 0, t * np.log(np.where(t > 0, t, 1)) - t, 0.0)
    elog = (ulogu(u[1:]) - ulogu(u[:-1])) / du                 # E[log U], U uniform on annulus j
    A = np.empty((M, M))
    for i in range(M):
        A[i, :] = elog                                          # i < j: max is in j
        A[i, :i] = elog[i]                                      # j < i: max is in i
    a, b = u[:-1], u[1:]
    def G(t, a):                                                # antiderivative of 2 (t - a) log t
        lt = np.where(t > 0, np.log(np.where(t > 0, t, 1)), 0.0)
        return (t * t * lt - t * t / 2) - 2 * a * (t * lt - t)
    diag = (G(b, a) - G(a, a)) / du ** 2                        # E[log max(U, V)], U, V uniform on the same annulus
    A[np.arange(M), np.arange(M)] = diag
    return A, du

def F_of(nu, A, du):
    return nu @ A @ nu + np.log(np.sum(nu * nu) / (np.pi * du))

def minimise(A, du, z0):
    def obj(z):
        w = np.exp(z - z.max()); w /= w.sum()
        S = np.sum(w * w)
        f = w @ A @ w + np.log(S / (np.pi * du))
        g = (A + A.T) @ w + 2 * w / S
        return f, w * (g - w @ g)
    r = minimize(obj, z0, jac=True, method='L-BFGS-B', options={'maxiter': 50000, 'ftol': 1e-15, 'gtol': 1e-12})
    w = np.exp(r.x - r.x.max()); w /= w.sum()
    return F_of(w, A, du), w

print(f"L'/L(1,chi) = {ell:.6f}; target -(1+gamma+ell) = {target:.6f}; disc exact -1/2 - log pi = {-0.5 - np.log(np.pi):.6f}; "
      f"gaussian exact -gamma - log pi = {-GAMMA - np.log(np.pi):.6f}")
for M in [50, 100, 200, 400, 800]:
    A, du = kernel(M)
    uc = (np.arange(M) + 0.5) / M
    flat = np.ones(M) / M
    bump = (1 - uc); bump /= bump.sum()                         # density (1 - r^2): annulus mass proportional to (1 - u)
    Fs, w = minimise(A, du, np.log(1 - uc + 1e-9))
    dens = w / (np.pi * du)
    print(f"M={M:4d} F(disc)={F_of(flat, A, du):.6f} F(1-r^2)={F_of(bump, A, du):.6f} c(1-r^2)={F_of(bump, A, du) - target:+.6f} "
          f"F*={Fs:.6f} c_K*={Fs - target:+.6f}  density at r^2=0,1/4,1/2,3/4: "
          f"{dens[0]:.3f} {dens[M // 4]:.3f} {dens[M // 2]:.3f} {dens[3 * M // 4]:.3f}", flush=True)
