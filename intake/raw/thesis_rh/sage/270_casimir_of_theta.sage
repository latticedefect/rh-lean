"""
270_casimir_of_theta.sage (2026-09-02)
The Goldstone kernel is the Casimir of the theta kernel:  2 Phi(u) = -1/2 (-d^2/du^2 + 1/4) K(u),
K(u) = 2 e^{u/2} sum_{n>=1} exp(-pi n^2 e^{2u})  (Jacobi theta on the log scale; transform Lambda(1/2 + i tau)).
As u -> -inf, K(u) = e^{-u/2} - e^{u/2} + O(e^{-pi e^{-2u}}) — the two pole pieces, zero modes of -d^2 + 1/4.
Receipt: _out/270_casimir_of_theta.json
"""
import json, os
import mpmath as mp
mp.mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
def Phi(u, N=60):
    u = abs(mp.mpf(u)); e2u = mp.exp(2*u)
    return mp.fsum((2*mp.pi**2*n**4*mp.exp(9*u/2) - 3*mp.pi*n**2*mp.exp(5*u/2))*mp.exp(-mp.pi*n*n*e2u) for n in range(1, N+1))
def K(u, N=400):
    u = mp.mpf(u)
    return 2*mp.exp(u/2)*mp.fsum(mp.exp(-mp.pi*n*n*mp.exp(2*u)) for n in range(1, N+1))
rows = []
for u in ["0.0", "0.3", "0.7", "-0.4", "-0.9", "1.2"]:
    lhs = 2*Phi(u); rhs = -mp.mpf(1)/2*(-mp.diff(K, mp.mpf(u), 2) + K(u)/4)
    rows.append(dict(u=float(u), twoPhi=mp.nstr(lhs, 25), casimirK=mp.nstr(rhs, 25), rel=float((lhs-rhs)/lhs)))
tails = []
for u in ["-2.0", "-3.0", "-4.0"]:
    uu = mp.mpf(u)
    tails.append(dict(u=float(u), K=mp.nstr(K(uu), 15), pole_pieces=mp.nstr(mp.exp(-uu/2)-mp.exp(uu/2), 15),
                      K_minus_pole=float(K(uu)-(mp.exp(-uu/2)-mp.exp(uu/2))), casimirK=float(-mp.diff(K, uu, 2)+K(uu)/4)))
out = dict(identity_rows=rows, pole_tail_rows=tails)
json.dump(out, open(os.path.join(HERE, "_out", "270_casimir_of_theta.json"), "w"), indent=1)
for r in rows: print(f"u={r['u']:+.1f}  2Phi={r['twoPhi'][:22]}  -1/2 A^dagger A K={r['casimirK'][:22]}  rel={r['rel']:.1e}")
for r in tails: print(f"u={r['u']:+.1f}  K={r['K']}  e^(-u/2)-e^(u/2)={r['pole_pieces']}  K-poles={r['K_minus_pole']:.1e}  (A^dagger A)K={r['casimirK']:.1e}")
