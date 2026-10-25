"""
224_level_trace_identity_gate.sage (2026-08-30)

Conventions gate (validator): solve EXACTLY over QQ for the per-level
Eichler-Selberg channel identity of Tr(T_n | S2(Gamma0(p))), (n,p)=1, in the basis
  (p+1)[n=sq], [n=sq], sqrt(n)[n=sq], SH, SHchi, SHp, lam', sigma1, 1
SH   = sum_{t^2<4n} H(4n-t^2)                       (strict)
SHchi= sum_{t^2<4n} H(4n-t^2)*kronecker(t^2-4n, p)
SHp  = sum_{t^2<4n, p | 4n-t^2} H(4n-t^2)           (degenerate local cells)
lam' = sum_{dd'=n, d != d'} min(d,d')
Fit grid p in {11,37,101,211}, n<=37; verify EXACTLY on holdout p in {131,151,179}, n<=49.
Traces via CuspForms (ground truth = Brandt - sigma1 per check220conv).
"""
import json, os
os.makedirs("_out", exist_ok=True)
def hur(N): return QQ(-1)/12 if N == 0 else (QQ(0) if N < 0 else QQ(pari(N).qfbhclassno()))
def channels(n, p):
    SH = QQ(0); SHchi = QQ(0); SHp = QQ(0)
    t = -floor(2*sqrt(n))
    while t*t < 4*n:
        N = 4*n - t*t; h = hur(N)
        SH += h; SHchi += h*kronecker(-N, p)
        if N % p == 0: SHp += h
        t += 1
    lamp = sum(min(d, n//d) for d in divisors(n) if d != n//d)
    return SH, SHchi, SHp, QQ(lamp)
def rowfor(n, p):
    sq = 1 if ZZ(n).is_square() else 0
    rt = ZZ(sqrt(n)) if sq else 0
    SH, SHchi, SHp, lamp = channels(n, p)
    return [QQ((p+1)*sq), QQ(sq), QQ(rt), SH, SHchi, SHp, lamp, QQ(sigma(n,1)), QQ(1)]
PS = [11, 37, 101, 211]; NS = list(range(2, 38))
rows = []; vals = []; cells = []
for p in PS:
    S = CuspForms(Gamma0(p), 2)
    for n in NS:
        if n % p == 0: continue
        rows.append(rowfor(n, p)); vals.append(QQ(S.hecke_matrix(n).trace())); cells.append((p, n))
M = matrix(QQ, rows); v = vector(QQ, vals)
print("fit cells:", len(cells), " rank:", M.rank())
try:
    sol = M.solve_right(v); consistent = True
except ValueError:
    sol = (M.transpose()*M).solve_right(M.transpose()*v); consistent = False
res = M*sol - v
badfit = [(cells[i], str(res[i])) for i in range(len(cells)) if res[i] != 0]
print("exact-consistent:", consistent, " nonzero residuals in fit:", len(badfit))
names = ["(p+1)sq","sq","rt(n)sq","SH","SHchi","SHp","lam'","sigma1","const"]
for nm, x in zip(names, sol): print("  %-8s %s" % (nm, x))
for c in badfit[:12]: print("  FITRES", c)
bad = []; nheld = 0
if consistent:
    for p in [131, 151, 179]:
        S = CuspForms(Gamma0(p), 2)
        for n in range(2, 50):
            if n % p == 0: continue
            nheld += 1
            pred = vector(QQ, rowfor(n, p)).dot_product(sol)
            tr = QQ(S.hecke_matrix(n).trace())
            if pred != tr: bad.append((p, n, str(tr), str(pred)))
    print("holdout cells:", nheld, " mismatches:", len(bad))
    for b in bad[:12]: print("  MISMATCH", b)
json.dump({"basis": names, "solution": [str(x) for x in sol], "consistent": bool(consistent),
           "fit_cells": len(cells), "fit_bad": [[list(c), r] for c, r in badfit[:50]],
           "holdout": nheld, "holdout_bad": bad[:50]},
          open("_out/224_level_trace_identity_gate.json", "w"), indent=1)
print("224 DONE")
