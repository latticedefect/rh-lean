"""176: verify the weighted-comb constant claim (docstring gate).
Claim (RouteBridges docstring, 2026-07-05): the WEIGHTED comb line
2L - 2*Sum Lambda(n)(L - log n)/n -> 2*gamma + 2, i.e.
Sum Lambda(n)(L - log n)/n = L - gamma - 1 + o(1). Numbers only."""
import math, json
import numpy as np

def sieve_lambda(N):
    lam = np.zeros(N+1); comp = np.zeros(N+1, bool)
    for p in range(2, N+1):
        if not comp[p]:
            lp = math.log(p); pk = p
            while pk <= N: lam[pk] = lp; pk *= p
            comp[p*p::p] = True
    return lam

gamma = 0.5772156649015329
rows = []
for L in [8.0, 10.0, 12.0, 14.0]:
    x = math.exp(L); N = int(x)
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    logs = np.log(ns)
    S_w = float((lam[ns]*(L - logs)/ns).sum())     # weighted sum
    S_u = float((lam[ns]/ns).sum())                # unweighted
    dev_w = S_w - (L - gamma - 1)                  # claim: -> 0
    dev_u = S_u - (L - gamma)                      # classical: -> 0
    comb_w = 2*L - 2*S_w                           # claim: -> 2g+2 = 3.1544
    comb_u = 2*L - 2*S_u                           # proved: -> 2g = 1.1544
    rows.append(dict(L=L, S_w=S_w, dev_w=dev_w, dev_u=dev_u, comb_w=comb_w, comb_u=comb_u))
    print(f"L={L:5.1f} dev_w={dev_w:+.5f} dev_u={dev_u:+.5f} comb_w={comb_w:.5f} comb_u={comb_u:.5f}")
print(f"targets: comb_w -> {2*gamma+2:.5f}, comb_u -> {2*gamma:.5f}")

# Addendum: the CORRECT weld mechanism. Sharp carrier autocorr = 2sinh((L-t)/2)
# => comb/e^{L/2} = 2*Sum Lambda/n - 2*psi(x)/x -> 2L - 2gamma - 2.
print("--- addendum: weld comb = 2*S_u - 2*psi/x ---")
addendum_rows = []
for L in [8.0, 10.0, 12.0, 14.0]:
    x = math.exp(L); N = int(x)
    lam = sieve_lambda(N)
    ns = np.nonzero(lam)[0]
    S_u = float((lam[ns]/ns).sum())
    psi = float(lam[ns].sum())
    weld_line = 2*L - (2*S_u - 2*psi/x)
    dev = weld_line - (2*gamma + 2)
    addendum_rows.append(dict(L=L, S_u=S_u, psi=psi, psi_over_x=psi/x,
                               weld_line=weld_line, dev=dev))
    print(f"L={L:5.1f} weld_line={weld_line:.5f}  target 2g+2={2*gamma+2:.5f}  dev={dev:+.5f}")

json.dump(dict(script="176_weighted_comb_check", rows=rows, addendum_rows=addendum_rows),
          open("_out/176_weighted_comb_check.json","w"), indent=1)
