"""
224c_gross_form_verify.sage (2026-08-30)
Verify EXACTLY, on a 7-prime grid, the pure elliptic form of the Brandt trace:
  Tr B_p(n) = sum_{s^2 <= 4n} Hp(4n - s^2),   (n, p) = 1
  Hp(0)          = (p-1)/24
  Hp(N), p ∤ N   = H(N) * (1 - kronecker(-N, p)) / 2
  Hp(N), p | N   = H(N) / 2          [first guess at ramified rule]
Ground truth: Tr B = Tr(S2(Gamma0(p))) + sigma1(n).  Residual cells listed
with the factorization of each ramified N in range.
"""
import json
def hur(N): return QQ(pari(N).qfbhclassno()) if N > 0 else QQ(0)
def predB(n, p):
    s0 = floor(2*sqrt(n)); tot = QQ(0)
    for s in range(-s0, s0+1):
        N = 4*n - s*s
        if N == 0: tot += QQ(p-1)/24
        elif N % p: tot += hur(N)*(1 - kronecker(-N, p))/2
        else: tot += hur(N)/2
    return tot
bad = []; ncells = 0
for p in [11, 37, 101, 131, 151, 179, 211]:
    S = CuspForms(Gamma0(p), 2)
    for n in range(2, 61):
        if n % p == 0: continue
        ncells += 1
        tb = QQ(S.hecke_matrix(n).trace()) + sigma(n, 1)
        pb = predB(n, p)
        if tb != pb:
            rams = [(int(4*n-s*s), str(factor(4*n-s*s))) for s in range(-int(2*sqrt(n)), int(2*sqrt(n))+1)
                    if 4*n-s*s > 0 and (4*n-s*s) % p == 0]
            bad.append((int(p), int(n), str(tb), str(pb), str(tb-pb), rams))
print("cells:", ncells, " mismatches:", len(bad))
for b in bad[:25]:
    print("  p=%3d n=%2d tr=%s pred=%s res=%s ram_cells=%s" % b[:6])
json.dump({"cells": int(ncells), "mismatches": len(bad),
           "bad": bad[:60]}, open("_out/224c_gross_form_verify.json", "w"), indent=1)
print("224c DONE")
