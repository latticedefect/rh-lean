import numpy as np, sys
from scipy.optimize import linprog
from mpmath import mp, psi, mpc, log as mlog, pi as mpi
mp.dps = 20
L = float(mlog(3)); l2 = float(mlog(2)); c2 = np.sqrt(2)*l2
def kfun(t): return float(psi(0, mpc(0.25, t/2)).real - mlog(mpi))
def photonK(t):
    def I(b): return (np.exp(b*L)*(b*np.cos(t*L) + t*np.sin(t*L)) - b)/(b*b + t*t)
    return I(0.5) + I(-0.5)
def Fexp(a, t): return (a*np.cos(t*L) - t*np.sin(t*L))/(a*a + t*t)
def Fexp1(a, t):
    z = a - 1j*t; return np.real(np.exp(1j*t*L)/(z*z))
def cols(tau, rates, shifts):
    return np.array([Fexp(a, tau) for a in rates] + [Fexp1(a, tau) for a in rates] + [photonK(tau)] + [np.cos(tau*(L + d)) for d in shifts]).T
def tailB(T, rates, shifts):
    B = [(a + T)/(a*a + T*T) for a in rates] + [1/(a*a + T*T) for a in rates]
    B += [(np.exp(0.5*L)*(0.5 + T) + 0.5 + np.exp(-0.5*L)*(0.5 + T) + 0.5)/(0.25 + T*T)]
    B += [1.0 for d in shifts]
    return np.array(B)
def grid(T, h0, h1):
    return np.unique(np.concatenate([np.arange(0, 2, h0/5), np.arange(2, 40, h0), np.arange(40, T, h1)]))
def run(rates, shifts, T, label, h0=0.01, h1=0.04):
    tau = grid(T, h0, h1); tau[0] = 1e-6
    K2 = np.array([kfun(t) for t in tau]) - c2*np.cos(tau*l2)
    A = cols(tau, rates, shifts); nv = A.shape[1]
    cvec = np.zeros(2*nv + 1); cvec[-1] = -1
    B = tailB(T, rates, shifts)
    Aub = np.vstack([np.hstack([-A, A, np.ones((len(tau), 1))]), np.concatenate([B, B, [1.0]])])
    bub = np.concatenate([K2, [kfun(T) - c2]])
    r = linprog(cvec, A_ub=Aub, b_ub=bub, bounds=[(0, None)]*(2*nv) + [(None, 1.0)], method="highs")
    if r.status != 0: print(label, "status", r.status); return None
    x = r.x[:nv] - r.x[nv:2*nv]
    tv = grid(T, h0/8, h1/8); tv[0] = 1e-6
    val = np.array([kfun(t) for t in tv]) - c2*np.cos(tv*l2) + cols(tv, rates, shifts) @ x
    print("%-36s cols=%-4d rows=%-6d eps_LP=% .4e eps_ver=% .4e argmin=%.4f sum|x|=%.1f c=%.4f" % (label, nv, len(tau), -r.fun, val.min(), tv[val.argmin()], abs(x).sum(), x[2*len(rates)]), flush=True)
    return x
rates = list(np.geomspace(0.5, 40, 40))
run(rates, [], 300, "rates 0.5..40 (+ (u-L) e^-a)")
run(rates, list(np.linspace(0, 3, 31)), 300, "+ 31 point masses on [L, L+3]")
run(rates, list(np.linspace(0, 6, 61)), 300, "+ 61 point masses on [L, L+6]")
run(list(np.geomspace(0.5, 80, 60)), list(np.linspace(0, 6, 121)), 400, "60 rates + 121 point masses, T=400")
