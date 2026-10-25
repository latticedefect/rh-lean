# 111a_kz_large_D_parallel.sage  (2026-09-05)
# STATUS: 29 of 44 rows computed (|D| <= 420 plus a few); the OS killed the job twice for low memory (6 workers, then
# 2 workers with a 600 MB PARI cap) on the largest conductors (167*D^2 up to 4.2e7 at |D| < 500). Stopped there on
# purpose: the check is decisive on 29 rows and the machine has crashed on memory before. Resumable: rerun to finish
# when memory allows (one worker).
# Twisted central values L(f_6^sigma x chi_D, 1) at both real places for every fundamental Heegner D with
# 200 < |D| < 500 (167 split), 20 digits, computed in PARI from inside Sage with @parallel(ncpus=2): one task per D,
# results streamed back as they finish and appended to _out/111a_kz_large_D.rows.jsonl (RowLog: resumable; rerun skips
# rows already on disk).  Consumed by 111_kz_large_D.sage (Kohnen-Zagier check against receipt 110's form).  Data only.
import os, json
load("_rows.py")
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
Ds = [D for D in range(-201, -500, -1) if ZZ(D).is_fundamental_discriminant() and kronecker(D, 167) == 1]
log = RowLog(os.path.join(OUT, "111a_kz_large_D.rows.jsonl"))
todo = [D for D in Ds if not log.done(-D)]
print("Heegner D in (200, 500):", len(Ds), "; to compute:", len(todo))

@parallel(ncpus=2)
def one(D):
    from sage.all import pari, ZZ, QuadraticField
    pari.allocatemem(600*10**6, silent=True); pari.set_real_precision(20)
    mf = pari('mfinit([167,2,1],0)'); E = mf.mfeigenbasis(); K = mf.mffields()
    idx = [i for i in range(len(K)) if K[i].poldegree() == 2][0]; F = E[idx]
    L = pari.lfunmf(mf, F)
    out = []
    for j in (0, 1):
        T = pari.lfuntwist(L[j], D); v = pari.lfun(T, 1); fq = pari.lfuncheckfeq(T)
        out.append((str(v), int(fq)))
    return {"D": int(D), "h": int(QuadraticField(D).class_number()), "L1": out[0][0], "L2": out[1][0], "feq": [out[0][1], out[1][1]]}

for (args, kw), res in one(todo):
    if isinstance(res, dict): log.add(-args[0], res)
    else: print("[fail]", args, res)
rows = log.finish(os.path.join(OUT, "111a_kz_large_D.json"))
print("rows on disk:", len(rows))
