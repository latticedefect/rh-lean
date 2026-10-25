"""177: pole vs comb dominance across the ladder. The identity 144 > 7
(Z_A^2 > phi^4+phi^-4) gives pole > comb at every level for the mirror mode.
Test: pole/comb ratio, margin, and arch kernel vs Casimir comparison.
Numbers only. Date 2026-07-06."""
import math, json
import numpy as np
from mpmath import mp, mpf, digamma, log, pi, re, euler as gamma

mp.dps = 30

def sieve_lambda(N):
    lam = np.zeros(N+1); comp = np.zeros(N+1, bool)
    for p in range(2, N+1):
        if not comp[p]:
            lp = math.log(p); pk = p
            while pk <= N: lam[pk] = lp; pk *= p
            for j in range(p*p, N+1, p): comp[j] = True
    return lam

# The balance constant
bal = 2 + float(gamma) - float(log(4*pi))
print(f"balance = 2 + gamma - ln4pi = {bal:.10f}")
print(f"positive: {bal > 0}")
print(f"144 - 7 = {144 - 7}")
print(f"144/7 = {144/7:.6f}")
print(f"7/144 = {7/144:.6f}")
print()

# Pole vs comb across the ladder (mirror mode)
rows = []
print("L       x          pole         comb       pole/comb    margin")
for L in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0]:
    x = math.exp(L); N = int(x)
    if N > 1e7:
        break
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    pole = 2 * math.sinh(L/2)**2
    comb = 0
    for n in ns:
        t = math.log(n)
        if t < L:
            comb += lam[n] / math.sqrt(n) * 2 * math.sinh((L - t)/2)
    ratio = pole / comb if comb > 0 else float('inf')
    margin = pole - comb
    rows.append(dict(L=L, x=x, pole=pole, comb=comb, ratio=ratio, margin=margin))
    print(f"{L:5.1f}  {x:10.1f}  {pole:11.2f}  {comb:11.2f}  {ratio:11.4f}  {margin:+.4f}")

print()

# Arch kernel vs Casimir symbol
print("tau      k(tau)      tau^2+1/4    k/(tau^2+1/4)")
arch_rows = []
for tau in [0, 1, 2, 4, 6, 6.29, 8, 10, 20]:
    s = mpf(0.5) + 1j*mpf(tau)
    k = float(2*re(digamma(s/2)) - 2*log(pi))
    cas = tau**2 + 0.25
    arch_rows.append(dict(tau=tau, k=k, casimir=cas))
    print(f"tau={tau:5.1f}  k={k:+10.4f}  cas={cas:10.2f}  k/cas={k/cas if cas > 0 else 0:.4f}")

json.dump(dict(script="177_pole_comb_dominance",
               balance=bal, rows=rows, arch_comparison=arch_rows),
          open("_out/177_pole_comb_dominance.json", "w"), indent=1)
print("\ndone")
