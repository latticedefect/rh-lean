"""176c: verify the γ-bridge identity directly.
Σ_{n≤x} Λ(n)/n − log x → −γ as x → ∞.
Compute at multiple x values, compare to −γ. Numbers only.
Date: 2026-07-06."""
from mpmath import mp, mpf, log, euler as gamma
import numpy as np
import json, math

mp.dps = 30

def sieve_lambda(N):
    lam = np.zeros(N+1)
    comp = np.zeros(N+1, bool)
    for p in range(2, N+1):
        if not comp[p]:
            lp = math.log(p)
            pk = p
            while pk <= N:
                lam[pk] = lp
                pk *= p
            for j in range(p*p, N+1, p):
                comp[j] = True
    return lam

target = float(-gamma)
print(f"target = -γ = {target:.15f}")
print(f"{'x':>12} {'N':>10} {'Σ Λ/n - log x':>20} {'dev from -γ':>15} {'rel dev':>12}")

rows = []
for exp_val in [3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18]:
    x = math.exp(exp_val)
    N = int(x)
    if N > 5e8:
        break
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    S = float((lam[ns] / ns).sum())
    val = S - math.log(x)
    dev = val - target
    rel = abs(dev / target) if target != 0 else 0
    rows.append(dict(L=exp_val, x=x, N=N, sum_minus_log=val, dev=dev, rel=rel))
    print(f"{x:12.1f} {N:10d} {val:20.10f} {dev:+15.10f} {rel:12.2e}")

json.dump(dict(script="176c_gamma_bridge_verify", target=target, rows=rows),
          open("_out/176c_gamma_bridge_verify.json", "w"), indent=1)
print("done")
