"""
276_brandt_traces_class_numbers_167.sage (2026-09-02)
Verify EXACTLY the level-p Eichler trace formula for Brandt matrices
(Gross, "Heights", Sec 1; Butenuth Thm 4.2) at p = 167, for the nine
Hecke indices m in {2,3,4,5,6,7,9,10,15} (all coprime to 167):
  Tr B_167(m) = sum_{s: s^2 <= 4m} H_167(4m - s^2)
  H_167(0)          = (p-1)/24
  H_167(N), N > 0    = H(N) * (1 - kronecker(-N, p)) / 2
Conventions match sage/224c_gross_form_verify.sage EXACTLY (hur()/Hp shape;
kronecker(-N,p) = 0 automatically when p | N, so no separate ramified branch
is needed -- confirmed unused here since 4m <= 60 < 167 for all nine m).
LHS ground truth: BrandtModule(167).hecke_matrix(m).trace() (Sage integer).
Cross-check: trace of the Lean literal matrices B167 (= B_167(2), from
lean_rh_final/ClassicalRH/BrandtData.lean) and B3,B4,B5,B6,B7,B9,B10,B15
(from lean_rh_final/ClassicalRH/HeckeComposition.lean), diagonal transcribed
by hand from the Lean source text (see lean_traces table below), compared
against Sage's hecke_matrix(m).trace().
"""
import json, os
os.makedirs("_out", exist_ok=True)

def hur(N):
    return QQ(pari(N).qfbhclassno()) if N > 0 else QQ(0)

def Hp(N, p):
    if N == 0:
        return QQ(p - 1) / 24
    return hur(N) * (1 - kronecker(-N, p)) / 2

p = 167

# Lean literal traces: hand-transcribed diagonal sums from
# lean_rh_final/ClassicalRH/BrandtData.lean (B167 = B_167(2)) and
# lean_rh_final/ClassicalRH/HeckeComposition.lean (B3,B4,B5,B6,B7,B9,B10,B15).
lean_traces = {
    2: 4,
    3: 6,
    4: 20,
    5: 8,
    6: 4,
    7: 14,
    9: 27,
    10: 16,
    15: 22,
}

M = BrandtModule(p)
ms = [2, 3, 4, 5, 6, 7, 9, 10, 15]

out_path = "_out/276_brandt_traces_class_numbers_167.json"
out = {"p": int(p), "H0": str(QQ(p - 1) / 24), "per_m": {}, "H_table": {}, "lean_ready": {}}

def save():
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)

save()

H_table = {}
rows = []
for m in ms:
    trace_sage = ZZ(M.hecke_matrix(m).trace())
    s0 = floor(2 * sqrt(m))
    cells = []
    rhs = QQ(0)
    for s in range(-s0, s0 + 1):
        N = 4 * m - s * s
        if N < 0:
            continue
        h = hur(N) if N > 0 else QQ(0)
        chi = int(kronecker(-N, p)) if N > 0 else None
        hp = Hp(N, p)
        rhs += hp
        cells.append({"s": int(s), "N": int(N),
                      "H": (str(h) if N > 0 else None),
                      "chi": chi, "Hp": str(hp)})
        if N > 0 and N not in H_table:
            H_table[N] = h
    passed = bool(rhs == trace_sage)
    lean_tr = lean_traces[m]
    trace_match = bool(lean_tr == trace_sage)
    row = {
        "m": int(m),
        "trace_lean": int(lean_tr),
        "trace_sage": int(trace_sage),
        "trace_lean_eq_sage": trace_match,
        "cells": cells,
        "rhs": str(rhs),
        "pass": passed,
    }
    out["per_m"][str(m)] = row
    Npairs = [[c["N"], c["H"]] for c in cells if c["N"] > 0]
    out["lean_ready"][str(m)] = {"rhs": str(rhs), "N_H_pairs": Npairs}
    rows.append((m, lean_tr, trace_sage, trace_match, str(rhs), passed))
    save()

out["H_table"] = {str(N): str(H_table[N]) for N in sorted(H_table)}
save()

print("=== 276 Brandt traces / class numbers at p=167 ===")
for m, lt, ts, tm, rhs, pas in rows:
    print("m=%2d  trace_lean=%3d  trace_sage=%3d  trace_match=%s  rhs=%s  PASS=%s"
          % (m, lt, ts, tm, rhs, pas))
print("H(N) table:", {N: str(H_table[N]) for N in sorted(H_table)})
allpass = all(r[5] for r in rows)
alltrmatch = all(r[3] for r in rows)
print("ALL PASS:", allpass, " ALL TRACE MATCH:", alltrmatch)
print("276 DONE")
