"""
245_resonance_prime.sage (2026-08-31)
H-245: resonance<->prime correspondence on Brandt graphs B_2(p).
Modes = eigenvalues; resonance-on-Ramanujan-circle <=> cuspidal |lambda|<=2sqrt2;
count of cuspidal modes = genus X0(p). Eigenvalue form (stable) — the
Ihara-zeta reciprocal det(I-Bu+q u^2) rootfinding is unstable at deg>=46.
"""
import numpy as np, json, os
os.makedirs("sage/_out", exist_ok=True)
res = {"cells": []}
for p in [167,197,263,349,401,499]:
    B = BrandtModule(p).hecke_matrix(2); n = B.nrows()
    ev = sorted(np.linalg.eigvals(np.array(matrix(RDF,B).numpy(),dtype=float)).real)
    cusp = [l for l in ev if abs(l-3) > 1e-6]
    maxabs = max(abs(l) for l in cusp); genus = Gamma0(p).genus()
    c = {"p": int(p), "n": int(n), "eisenstein": float(max(ev)),
         "max_abs_cusp": float(maxabs), "two_sqrt2": float(2*np.sqrt(2)),
         "ramanujan": bool(maxabs <= 2*np.sqrt(2)+1e-9),
         "n_cusp": len(cusp), "genus": int(genus),
         "count_match": bool(len(cusp)==genus)}
    res["cells"].append(c)
    print("p=%d max|cusp|=%.5f Ramanujan=%s  #cusp=%d genus=%d match=%s" %
          (p, maxabs, c["ramanujan"], len(cusp), genus, c["count_match"]))
json.dump(res, open("sage/_out/245_resonance_prime.json","w"), indent=1)
print("245 DONE")
