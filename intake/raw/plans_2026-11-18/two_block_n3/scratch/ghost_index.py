"""ghost_index (quick test; Tom: "you not thinking about this corectorly"): the Hodge-index form of photon-free positivity,
sealed RH.Hodge.photonFree_of_index_le_one / index_le_one_of_photonFree: with A the pole-free Gram (arch + primes, no 2M0^2)
and c the pole vector (M0 = pairing with cosh(w/2)), photon-free positivity <=> index(A) <= 1 and c.A^{-1}c < 0.
Measured on the even Legendre modes of a level-x window (zeta: widen_budget.level, exact cache, mp; Q(i): kform.matrices):
mu1(A) < 0 (the ghost), mu2(A) (how robust index 1 is), s = c.A^{-1}c (the photon condition, in units ||c|| = 1), the
photon energy e = 1/s = inf{A(g) : M0(g) = 1}, and e + 2 = inf{weilForm(g) : M0(g) = 1} (record's weilForm = 2 M0^2 + A;
a first version printed ||c||^2/s, the energy at unit ||c||, and its e + 2 was not the full form's value).  Usage: sage -python ghost_index.py <cache.json> <J> <x,x,...>"""
import sys, os
import numpy as np
import mpmath as mp
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 5))
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "widen_budget")); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import widen_budget as wb
import kform
cache, J, xs = sys.argv[1], int(sys.argv[2]), [int(t) for t in sys.argv[3].split(",")]
mp.mp.dps = 120
data = wb._load(cache, mp, J); nodes = wb.gl_nodes(mp, 300)
print("| field | x | mu1(A) | mu2(A) | mu3(A) | photon-free min | ||c|| | s = c.A^-1 c | e = 1/s = inf{A : M0 = 1} | e + 2 = inf{weilForm : M0 = 1} |")
for x in xs:
    L = wb.level(mp, data, nodes, x, J, mp.mpf(1))
    A = L["Ar"] + wb.msum(mp, J, L["Pr"].values()); G, c = L["G"], L["c"]
    d = [1 / mp.sqrt(G[i, i]) for i in range(J)]
    Am = mp.matrix(J, J)
    for i in range(J):
        for j in range(J): Am[i, j] = A[i, j] * d[i] * d[j]
    cm = mp.matrix([c[i] * d[i] for i in range(J)]); nc = mp.norm(cm)
    E, U = mp.eigsy(Am)
    ev = sorted(E)
    y = mp.lu_solve(Am, cm)
    s = (cm.T * y)[0]
    # photon-free min (constrained), for reference
    Z = []
    for k in range(J):
        v = mp.matrix([1 if i == k else 0 for i in range(J)])
        for w in [cm / nc] + Z: v = v - (w.T * v)[0] * w
        if mp.norm(v) > mp.mpf(10) ** (-40) and len(Z) < J - 1: Z.append(v / mp.norm(v))
    Zm = mp.matrix(J, J - 1)
    for k, v in enumerate(Z):
        for i in range(J): Zm[i, k] = v[i]
    pf = min(mp.eigsy(Zm.T * Am * Zm, eigvals_only=True))
    # record's weilForm pole term: 2 M0^2 where M0(g) = <c, g> in these coordinates (c = int P cosh(w/2) dw, a-scaled)
    e = 1 / s
    print(f"| zeta | {x} | {mp.nstr(ev[0], 6)} | {mp.nstr(ev[1], 6)} | {mp.nstr(ev[2], 6)} | {mp.nstr(pf, 6)} | "
          f"{mp.nstr(nc, 8)} | {mp.nstr(s, 8)} | {mp.nstr(e, 10)} | {mp.nstr(e + 2, 8)} |", flush=True)
for x in xs:
    a, A, c, _ = kform.matrices(float(x), J)
    ev = np.linalg.eigvalsh(A); s = c @ np.linalg.solve(A, c); e = 1 / s
    pf = kform.cmin(A, c)[0]
    print(f"| Q(i) | {x} | {ev[0]:.6g} | {ev[1]:.6g} | {ev[2]:.6g} | {pf:.6g} | {np.sqrt(c@c):.8g} | {s:.8g} | {e:.10g} | {e+2:.8g} |", flush=True)
