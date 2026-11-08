import numpy as np
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def I(b, t):  z = b + 1j*t; return np.real((np.exp(z*L) - 1)/z)
def Ip(b, t): z = b + 1j*t; return np.real((L*np.exp(z*L)*z - (np.exp(z*L) - 1))/z**2)
def photonK(t): return I(0.5, t) + I(-0.5, t)              # cosh(u/2) on |u| < L
def dipoleK(t): return Ip(0.5, t) - Ip(-0.5, t)            # u sinh(u/2) on |u| < L
def Fk(a, k, t): z = a - 1j*t; return np.real(np.exp(1j*t*L)/z**(k + 1))
def build(tau, rates, K, shifts, dip):
    c = [Fk(a, k, tau) for a in rates for k in range(K + 1)] + [photonK(tau)] + ([dipoleK(tau)] if dip else [])
    return np.array(c + [np.cos(tau*(L + d)) for d in shifts]).T
def tailB(T, rates, K, shifts, dip):
    B = [1/np.hypot(a, T)**(k + 1) for a in rates for k in range(K + 1)]
    e = np.exp(0.5*L); B += [((e + 1/e)*(0.5 + T) + 2)/(0.25 + T*T)]
    if dip: B += [2*(L*e*np.hypot(0.5, T) + e + 1)/(0.25 + T*T)]
    return np.array(B + [1.0]*len(shifts))
def grid(T, h0, h1): return np.unique(np.concatenate([np.arange(0, 2, h0/5), np.arange(2, 40, h0), np.arange(40, T, h1)]))
def run(rates, K, shifts, T, dip, label):
    tau = grid(T, 0.01, 0.04); tau[0] = 1e-6
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    A = build(tau, rates, K, shifts, dip); nv = A.shape[1]
    cvec = np.zeros(2*nv + 1); cvec[-1] = -1; B = tailB(T, rates, K, shifts, dip)
    Aub = np.vstack([np.hstack([-A, A, np.ones((len(tau), 1))]), np.concatenate([B, B, [1.0]])])
    r = linprog(cvec, A_ub=Aub, b_ub=np.concatenate([K2, [kfun(T) - c2]]), bounds=[(0, None)]*(2*nv) + [(None, 1.0)], method="highs")
    if r.status != 0: print(label, "status", r.status); return
    x = r.x[:nv] - r.x[nv:2*nv]
    tv = grid(T, 0.01/8, 0.04/8); tv[0] = 1e-6
    val = np.array([kfun(t) for t in tv]) - c2*np.cos(tv*l2) + build(tv, rates, K, shifts, dip) @ x
    ip = len(rates)*(K + 1)
    print("%-44s eps_LP=% .4e eps_ver=% .4e argmin=%.3f photon=%.4f dipole=%s" % (label, -r.fun, val.min(), tv[val.argmin()], x[ip], ("%.4f" % x[ip+1]) if dip else "-"), flush=True)
    return x
# sanity: the dipole kernel's form vanishes on a pole-free window (numerical check)
from numpy.polynomial.legendre import leggauss
xw, ww = leggauss(200); w = xw*L/2; wq = ww*L/2
h = (1 - (2*w/L)**2)**3 * (1 + 3*(2*w/L)**2); h = h - (np.sum(h*np.cosh(w/2)*wq)/np.sum(np.cosh(w/2)**2*wq))*np.cosh(w/2)*(1 - (2*w/L)**2)**3
Wd = sum(h[i]*h[j]*(w[i]-w[j])*np.sinh((w[i]-w[j])/2)*wq[i]*wq[j] for i in range(200) for j in range(200))
print("M0(h) =", np.sum(h*np.exp(-w/2)*wq), "  dipole form on h =", Wd)
rates = list(np.geomspace(0.5, 60, 40))
run(rates, 3, list(np.linspace(0, 8, 161)), 600, False, "photon only (as before), T=600")
run(rates, 3, list(np.linspace(0, 8, 161)), 600, True,  "photon + dipole, T=600")
run(rates, 3, [], 600, True, "photon + dipole, no point masses, T=600")
