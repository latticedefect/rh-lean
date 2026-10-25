"""
303_unitary_frobenius_tower_167.sage  (2026-09-04; registered 2026-09-04an; rewritten with @parallel the same night —
per-prime computation identical to the serial first run sealed in 2026-09-04ap, which reached p = 257)

U_p(t) = exp(-i S_p t), S_p = D^{-1/2} B_p D^{1/2} (Eichler-symmetrized Brandt matrix at level 167), for primes
p <= 1000, p != 167.  Per cuspidal eigenline j (eigenbasis of S_2): the Frobenius companion F_p = [[a_p,-p],[1,0]],
F_p F_p^dagger = p, unitarity defect delta_j(p) = a_p^2/(4p).  Photon line: eigenvalue p+1, roots 1 and 1/p of the
pencil, log-defects -+ (1/2) log p.  Unitarity residual of U_p(t) at t in {0.5, 1, ln(phi)}.  Numbers only.
Parallel: Sage @parallel(ncpus=7) over the primes (fork; B and the S_2 eigenbasis inherited by the workers).
Receipt: _out/303_unitary_frobenius_tower_167.{json,jsonl,stdout.txt}
"""
import json, os, time
import numpy as np
from math import log, sqrt
from sage.all import BrandtModule, prime_range, parallel

t0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
JL = os.path.join(OUT, "303_unitary_frobenius_tower_167.jsonl")

B = BrandtModule(167); n = int(B.dimension())
B2 = np.array([[float(B.hecke_matrix(2)[i,j]) for j in range(n)] for i in range(n)])
d = np.zeros(n); d[0] = 1.0; seen = {0}; frontier = [0]
while frontier:
    i = frontier.pop()
    for j in range(n):
        if j not in seen and B2[i,j] != 0 and B2[j,i] != 0:
            d[j] = d[i] * B2[j,i] / B2[i,j]; seen.add(j); frontier.append(j)
assert len(seen) == n
Dm = np.diag(d); assert np.allclose(B2 @ Dm, Dm @ B2.T)
Dh = np.diag(np.sqrt(d)); Dhi = np.diag(1/np.sqrt(d))
S2 = Dhi @ B2 @ Dh; assert np.allclose(S2, S2.T)
evals, evecs = np.linalg.eigh(S2); order = np.argsort(-evals); evals = evals[order]; evecs = evecs[:, order]
photon = int(np.argmin(np.abs(evals - 3.0))); assert abs(evals[photon] - 3) < 1e-9
cusp_idx = [j for j in range(n) if j != photon]
PHI = float((1 + sqrt(5))/2); T_GRID = [float(0.5), float(1.0), float(log(PHI))]
print("S2 eigenvalues:", np.round(evals, 6)); print("photon index", photon)

@parallel(ncpus=7)
def cell(p):
    p = int(p)
    Bp = np.array([[float(B.hecke_matrix(p)[i,j]) for j in range(n)] for i in range(n)])
    Sp = Dhi @ Bp @ Dh
    ap = np.array([evecs[:, j] @ Sp @ evecs[:, j] for j in range(n)])
    offd = max(abs(evecs[:, j] @ Sp @ evecs[:, k]) for j in range(n) for k in range(n) if j != k)
    defects = [float(ap[j]**2 / (4.0*p)) for j in cusp_idx]
    w, V = np.linalg.eigh(Sp); ures = 0.0
    for t in T_GRID:
        U = V @ np.diag(np.exp(-1j*w*t)) @ V.T
        ures = max(ures, float(np.abs(U @ U.conj().T - np.eye(n)).max()))
    return {"p": int(p), "photon_eigenvalue": float(ap[photon]), "a_p_cusp": [float(ap[j]) for j in cusp_idx],
            "max_defect": max(defects), "min_defect": min(defects), "offdiag": float(offd),
            "unitarity_residual": float(ures), "photon_log_defects": [float(-0.5*log(p)), float(0.5*log(p))]}

primes = [int(p) for p in prime_range(3, 1001) if int(p) != 167]
rows = []
if os.path.exists(JL):                                                  # resume: keep finished cells, compute only the rest
    rows = [json.loads(l) for l in open(JL) if l.strip()]
done = {r["p"] for r in rows}
todo = [p for p in primes if p not in done]
print("resume: %d cells on disk, %d to compute" % (len(rows), len(todo)), flush=True)
for (args, kw), res in cell(todo):
    rows.append(res)
    with open(JL, "a") as fh: fh.write(json.dumps(res) + "\n")      # incremental: a timeout keeps every finished cell
    print("p=%d done (%d/%d, %.0fs)" % (res["p"], len(rows), len(primes), time.time()-t0), flush=True)
rows.sort(key=lambda r: r["p"])
viol = sum(1 for r in rows for a in r["a_p_cusp"] if a*a > 4*r["p"]*(1+1e-12))
md = max((r["max_defect"], r["p"]) for r in rows); ur = max(r["unitarity_residual"] for r in rows)
od = max(r["offdiag"] for r in rows); pe = max(abs(r.get("photon_eigenvalue", r["p"]+1) - (r["p"]+1)) for r in rows)   # serial rows (p ≤ 257) carry no photon_eigenvalue field
ps = max(abs(sum(r["photon_log_defects"])) for r in rows)
print("primes: %d  cells: %d  violations a_p^2 > 4p: %d" % (len(rows), 14*len(rows), viol))
print("max defect a_p^2/(4p) = %.6f at p=%d ; photon eigenvalue = p+1 to %.1e" % (md[0], md[1], pe))
print("max unitarity residual: %.2e ; max |offdiag| in S2 eigenbasis: %.2e ; photon log-defect |sum| max: %.1e" % (ur, od, ps))
json.dump({"script": "303_unitary_frobenius_tower_167", "date": "2026-09-04", "level": int(167), "dim": int(n), "parallel_ncpus": int(7),
           "S2_eigenvalues": [float(v) for v in evals], "photon_index": photon, "n_primes": len(rows), "violations": int(viol),
           "max_defect": {"value": float(md[0]), "p": int(md[1])}, "max_unitarity_residual": float(ur), "max_offdiag": float(od),
           "max_photon_eigenvalue_error": float(pe), "max_photon_defect_sum": float(ps), "t_grid": [float(t) for t in T_GRID],
           "rows": rows, "elapsed_s": float(time.time()-t0)},
          open(os.path.join(OUT, "303_unitary_frobenius_tower_167.json"), "w"), indent=1)
print("total %.1f s" % (time.time()-t0))
