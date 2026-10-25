# Ceiling.Design + central budget h ≤ σ0, minimize σ0, as a function of theta gain z0 (κ = 1 rowwise; also κ free).
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
def solve(z0, kappa, zc=17/50, central=True):
    # vars: lx, ell, b, P, s0   ;  h = 1+ell-lx, ly = lx+b
    # constraints A x <= c
    A=[]; c=[]
    # low: 1 - z0 h + b/12 + P <= s0  ->  -z0(1+ell-lx) + b/12 + P - s0 <= -1
    A.append([z0, -z0, 1/12, 1, -1]); c.append(z0 - 1)
    # penalty: (lx+ly-1)/2 <= P -> (2lx+b-1)/2 - P <= 0
    A.append([1, 0, 0.5, -1, 0]); c.append(0.5)
    # high: (1-ly-ell)/2 + h(kappa - z0) <= s0
    k = kappa - z0
    A.append([-0.5 - k, -0.5 + k, -0.5, 0, -1]); c.append(-0.5 - k)
    # small rows: h(zc - z0) <= ly/2
    m = zc - z0
    A.append([-m - 0.5, m, -0.5, 0, 0]); c.append(-m)
    # gram: 11b/6 <= lx + b
    A.append([-1, 0, 11/6 - 1, 0, 0]); c.append(0)
    # supply: 7h <= 37 ell -> 7 + 7ell - 7lx - 37 ell <= 0
    A.append([-7, -30, 0, 0, 0]); c.append(-7)
    # h >= 0: -(1+ell-lx) <= 0
    A.append([1, -1, 0, 0, 0]); c.append(1)
    if central:  # h <= s0
        A.append([-1, 1, 0, 0, -1]); c.append(-1)
    r = linprog([0,0,0,0,1], A_ub=A, b_ub=c, bounds=[(0,None)]*5, method='highs')
    return r.fun, r.x
for z0 in [1/6, 1/2, 1.0, 2.0]:
    for kappa in [1.0, 0.5]:
        for cen in [False, True]:
            f, x = solve(z0, kappa, central=cen)
            print(f"z0={z0:.4f} kappa={kappa} central={cen}:  min σ0 = {f:.6f}   (lx,ell,b,P)={np.round(x[:4],4)}  h={1+x[1]-x[0]:.4f}")
