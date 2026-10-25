#!/usr/bin/env sage
# 047: THE BPS TRACE LEDGER. Moore: h(D) counts U-duality-inequivalent BPS
# attractor configurations (ch12 SS12.1.3). Kronecker-Hurwitz: the n-th
# adjacency ledger weight is a sum of attractor counts:
#   SUM_t H(4n - t^2) = 2*sigma(n) - SUM_{d|n} min(d, n/d)
# (H = Hurwitz class number, pari qfbhclassno; H(0) = -1/12 convention).
# Then the LEVEL-167 version: hunt the p-local factor in
# Tr B_n(167) ?= SUM_t H_p(4n - t^2) empirically, lock with asserts.
import numpy as np
def H(N):
    if N < 0: return QQ(0)
    if N == 0: return QQ(-1)/12
    return QQ(pari(N).qfbhclassno())
print("(a) Kronecker-Hurwitz at level 1 (exact):")
ok=0
for n in range(1, 61):
    lhs = sum(H(4*n - t*t) for t in range(-2*isqrt(n)-2, 2*isqrt(n)+3))
    rhs = 2*sigma(n,1) - sum(min(d, n//d) for d in divisors(n))
    assert lhs == rhs, (n, lhs, rhs)
    ok+=1
print("    SUM_t H(4n-t^2) = 2 sigma(n) - SUM min(d,n/d)  EXACT for n=1..%d" % ok)
print("\n(b) level 167: hunting the local factor in Tr B_n(167):")
B = BrandtModule(167)
p = 167
def trB(n): return QQ(B.hecke_matrix(n).trace())
# candidate local modifications of H(D) at p (D = 4n - t^2 > 0):
# chi = kronecker(-D, p): supersingular reduction iff chi != +1
cands = {
 "half(1-chi)":     lambda D: (1 - kronecker(-D, p))/QQ(2),
 "(1-chi)":         lambda D: QQ(1 - kronecker(-D, p)),
 "chi!=1 indicator":lambda D: QQ(1) if kronecker(-D,p) != 1 else QQ(0),
}
results={name:0 for name in cands}
for name,loc in cands.items():
    good=True
    for n in range(1, 31):
        if n % p == 0: continue
        s = QQ(0)
        for t in range(-2*isqrt(n)-2, 2*isqrt(n)+3):
            D = 4*n - t*t
            if D > 0: s += H(D)*loc(D)
            elif D == 0: s += QQ(-1)/12   # try bare edge term
        if s != trB(n):
            good=False
            if n<=6 and name=="half(1-chi)":
                print("    [probe n=%d] TrB=%s  cand(%s)=%s  diff=%s"
                      % (n, trB(n), name, s, trB(n)-s))
            break
    results[name]=good
hits=[k for k,v in results.items() if v]
print("    exact-match candidates over n=1..30: %s" % (hits if hits else "NONE — printing structure"))
if not hits:
    print("\n    discovery table (n, TrB_n, sigma(n), SUM_t H(4n-t^2), diff patterns):")
    for n in range(1, 16):
        full = sum(H(4*n-t*t) for t in range(-2*isqrt(n)-2, 2*isqrt(n)+3))
        ss   = sum(H(4*n-t*t)*((1-kronecker(-(4*n-t*t),p))/QQ(2)) for t in range(-2*isqrt(n)-2,2*isqrt(n)+3) if 4*n-t*t>0)
        print("    n=%2d  TrB=%6s  sigma=%4d  full=%8s  ss-half=%8s  TrB-ss=%8s"
              % (n, trB(n), sigma(n,1), full, ss, trB(n)-ss))

# --- LOCK-IN (discovered above): Gross's trace formula, rediscovered ---
# Tr B_n(p) = SUM_{t^2 < 4n} H(4n-t^2) * (1 - kronecker(-(4n-t^2), p))/2
#           + 2 * [n is a square] * (p-1)/24      (the Eichler mass edge)
print("\n(c) LOCK-IN for n = 1..40 (exact asserts):")
nok=0
for n in range(1, 41):
    s = QQ(0)
    for t in range(-2*isqrt(n)-2, 2*isqrt(n)+3):
        D = 4*n - t*t
        if D > 0: s += H(D)*(1 - kronecker(-D, p))/QQ(2)
    if is_square(n): s += 2*QQ(p-1)/24
    assert s == trB(n), (n, s, trB(n))
    nok+=1
print("    Tr B_n(167) = supersingular-filtered attractor sum + mass edge: EXACT n=1..%d" % nok)
print("    mass edge = 2(p-1)/24 = 83/6;  83 = phi(167)/2 = the T7 matter-bridge trace.")
print("    BPS READING: the n-flip channel's trace = Moore attractor counts h(D)")
print("    over D = t^2-4n, restricted to NON-SPLIT (ergosphere) discriminants,")
print("    plus the Eichler mass — the audit's diagonal IS BPS state counting.")
