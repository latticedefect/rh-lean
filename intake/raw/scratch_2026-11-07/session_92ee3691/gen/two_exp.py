import math, numpy as np
from scipy.special import psi
from scipy.optimize import linprog
L = math.log(3); c2 = math.sqrt(2) * math.log(2)
tau = np.concatenate([np.arange(1e-3, 30, 0.002), np.arange(30, 200, 0.05)])
K3 = psi(0.25 + 0.5j * tau).real - math.log(math.pi) - c2 * np.cos(tau * math.log(2))
w = (tau ** 2 + 0.25) ** 2 * K3
def eta1(beta):  # ∫_L^∞ e^{-β t} cos(τ t) dt
    return np.exp(-beta * L) * (beta * np.cos(tau * L) - tau * np.sin(tau * L)) / (beta ** 2 + tau ** 2)
betas = np.concatenate([np.linspace(0.01, 2, 40), np.linspace(2.1, 60, 60)])
best = (-np.inf, None)
for i, b1 in enumerate(betas):
    for b2 in betas[i + 1:]:
        E = np.stack([eta1(b1), eta1(b2)], 1)
        # maximise s: w + E a >= s * (tau^2+1/4)^2 ; amplitudes free
        wt = (tau ** 2 + 0.25) ** 2
        r = linprog([0, 0, -1], A_ub=np.hstack([-E, wt[:, None]]), b_ub=w, bounds=[(-1e9, 1e9)] * 2 + [(None, 10)], method="highs")
        if r.status == 0 and -r.fun > best[0]:
            best = (-r.fun, (b1, b2, r.x[0], r.x[1]))
s, (b1, b2, A1, A2) = best
f = (w + A1 * eta1(b1) + A2 * eta1(b2)) / ((tau ** 2 + 0.25) ** 2)
i = np.argmin(f)
print(f"best two-exponential: beta = {b1:.3f}, {b2:.3f}; A = {A1:.4g}, {A2:.4g}; min (w+eta)/(τ²+¼)² = {s:.4f} at τ = {tau[i]:.3f}")
print("lift fails where:", [round(t, 2) for t in tau[f < 0][::400][:12]])
