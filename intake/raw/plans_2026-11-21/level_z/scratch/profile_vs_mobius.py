# Quick test (not a receipt): is the LP's optimal smooth profile (profile_lp_scaling.py, s = 20, L = 2000, x = 4800) the
# Moebius profile R*(d) = sum_j mu(j) (x/(j d) - 1)^+ seen through the same hat basis? R* has D_q = (x/q - 1)^+ exactly and
# log Z = Sz(x) (E = Gz). Compare the LP profile with the least-squares projection of R* onto the hats, and evaluate the
# projected R*'s own feasibility and excess.
import numpy as np, sys
sys.path.insert(0, 'intake/raw/plans_2026-11-21/level_z/scratch')
import profile_lp as P0
from scipy.optimize import linprog

L, T, s_int = 2000, 2.5, 20
B = int(round(T * L / s_int)); x = 2.4 * L
a_lp = np.load(f'intake/raw/plans_2026-11-21/level_z/scratch/profile_s{s_int}_L{L}.npy')
dmax = int(T * L); d = np.arange(1, dmax + 1)
H = P0.hats(d / L, B, T)
R_lp = H @ a_lp

def mobius_upto(n):
    mu = np.ones(n + 1, dtype=int); mu[0] = 0
    isp = np.ones(n + 1, dtype=bool); isp[:2] = False
    for p in range(2, n + 1):
        if isp[p]:
            isp[2 * p::p] = False
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    return mu
mu = mobius_upto(int(x) + 1)
Rstar = np.zeros(dmax)
for j in range(1, int(x) + 1):
    if mu[j] == 0: continue
    v = x / (j * d) - 1
    Rstar += mu[j] * np.where(v > 0, v, 0.0)
coef, *_ = np.linalg.lstsq(H, Rstar, rcond=None)
R_proj = H @ coef
corr = np.corrcoef(R_lp, R_proj)[0, 1]
rel = np.linalg.norm(R_lp - R_proj) / np.linalg.norm(R_proj)
print(f"x = {x:.0f}, B = {B}: corr(LP profile, projected Moebius profile) = {corr:.6f}, relative L2 difference = {rel:.4f}")
for dd in [1, 2, 5, 10, 50, 100, 200, 500, 1000, 2000, 3000, 4000, 4700]:
    print(f"  d = {dd:5d}:  LP R = {R_lp[dd - 1]:12.4f}   projected R* = {R_proj[dd - 1]:12.4f}   R* = {Rstar[dd - 1]:12.4f}")
qs, C, obj = P0.setup(L, T, B)
rhs = np.maximum(x / qs - 1, 0.0)
slack_proj = C @ coef - rhs
E_proj = obj @ coef - (x * np.log(x) - (1 + P0.GAMMA) * x)
E_lp = obj @ a_lp - (x * np.log(x) - (1 + P0.GAMMA) * x)
print(f"LP profile: E = {E_lp:.3f};  projected Moebius: E = {E_proj:.3f}, min slack over q = {slack_proj.min():.4f} "
      f"(negative = infeasible at {np.sum(slack_proj < -1e-9)} of {len(qs)} q)")
