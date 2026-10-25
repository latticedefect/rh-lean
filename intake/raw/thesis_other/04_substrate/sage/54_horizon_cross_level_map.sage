"""
54_horizon_cross_level_map.sage
===============================
For each framework prime p in {23,67,107,167,197,263,349}: the Krein index
idx(T_q) = n_+ - n_- of the Hecke operators T_q (primes q), the signature-flip
horizon q_H (first idx <= 0), the all-positive onset q_+ (first n_- = 0 below p),
and the orbit-b reflection Q_b^(p)(+-1).

Tests: does each level's horizon q_H equal an invariant of another level?
Records the muon (263) anomaly (idx(T_2), q_H, Q_b(-1) = largest Heegner -163).

Date: 2026-06-30
"""
import json, os
OUT = "/Users/tbids/Projects/New Physics/thesis_final/04_substrate/sage/_out"
os.makedirs(OUT, exist_ok=True)

FW = {2:"q", 3:"n_c", 4:"sigma1", 5:"S", 6:"Z_B", 7:"b", 8:"rankE8", 9:"hvF4",
      10:"moddeg", 11:"beta0", 12:"Z_A", 13:"N+", 14:"dimG2", 15:"H167",
      16:"sigma1^2", 17:"H197", 18:"hE7", 19:"m6", 20:"NB2", 23:"H263",
      29:"H349", 43:"Heegner_d2", 47:"L8", 56:"E7fund", 163:"Heegner_dmax"}
def lab(n):
    return FW.get(int(n), "")

levels = [23, 67, 107, 167, 197, 263, 349]
names = {23:"seed", 67:"spacetime", 107:"n_e", 167:"vacuum",
         197:"electron", 263:"muon", 349:"tau"}

def krein(Bq, H):
    ec = Bq.change_ring(CDF).eigenvalues()
    er = sorted(e.real() for e in ec)
    tol = 1e-7
    npos = sum(1 for e in er if e > tol)
    nneg = sum(1 for e in er if e < -tol)
    return npos, nneg, H - npos - nneg

def orbit_b_refl(p):
    M = BrandtModule(p)
    B2 = matrix(QQ, M.hecke_matrix(2))
    T = polygen(QQ, 'T')
    P = B2.charpoly(T)
    Q = P // (T - 3)                    # remove Eisenstein photon (lambda=3)
    ga = T**2 + T - 1
    if Q % ga == 0:                    # remove orbit-a at golden levels
        Q = Q // ga
    return ZZ(Q(1)), ZZ(Q(-1))

txt = os.path.join(OUT, "54_horizon_cross_level_map.txt")
fh = open(txt, "w")
def emit(s):
    print(s); fh.write(s + "\n"); fh.flush()

emit("# Krein horizons + orbit-b reflection across the framework tower")
emit("# p   name       H   idx(T2)  q_H   q_+   Qb(+1)  Qb(-1)   idx-traj")

rows = []
for p in levels:
    M = BrandtModule(p)
    H = M.dimension()
    traj = []; q_H = None; q_pos = None
    for q in prime_range(2, min(p, 50) + 1):
        Bq = matrix(QQ, M.hecke_matrix(q))
        np_, nn_, nz_ = krein(Bq, H)
        idx = np_ - nn_
        traj.append((int(q), int(idx), int(nn_)))
        if q_H is None and idx <= 0:
            q_H = int(q)
        if q_pos is None and nn_ == 0:
            q_pos = int(q)
    idx_T2 = traj[0][1]
    qb1, qbm1 = orbit_b_refl(p)
    tstr = " ".join("%d:%+d" % (q, i) for (q, i, _) in traj if q <= (q_H or 30) + 4)
    emit("%4d %-10s %3d  %+5d  %4s  %4s   %+6d  %+6d   %s"
         % (p, names[p], H, idx_T2, str(q_H), str(q_pos), qb1, qbm1, tstr))
    rows.append(dict(p=int(p), name=names[p], H=int(H), idx_T2=int(idx_T2),
                     q_H=q_H, q_allpos=q_pos, Qb_1=int(qb1), Qb_m1=int(qbm1),
                     traj=[[int(q), int(i), int(n)] for (q, i, n) in traj]))

emit("")
emit("# CROSS-MAP  (q_H of each level, and what framework integer it names)")
for r in rows:
    qh = r["q_H"]
    emit("  %-10s (p=%d): q_H=%s = %-8s |  Qb(-1)=%+d = %s"
         % (r["name"], r["p"], str(qh), lab(qh) if qh else "?",
            r["Qb_m1"], lab(abs(r["Qb_m1"])) or str(r["Qb_m1"])))
fh.close()
with open(os.path.join(OUT, "54_horizon_cross_level_map.json"), "w") as jf:
    json.dump(rows, jf, indent=2)
print("saved:", txt)
