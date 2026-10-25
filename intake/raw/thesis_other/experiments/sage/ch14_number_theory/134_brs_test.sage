# -*- coding: utf-8 -*-
"""
134_brs_test.sage -- the bounded-remainder test of link 6 (2026-06-13).

133 was confounded: each S tested at a different small height, so polylog ~ sqrt(N)
and the signature was invisible. This pushes each S to LARGE N via meet-in-the-middle
and tracks max|D|/sqrt(N) AS N GROWS. The discriminator is unambiguous:
  - bounded-remainder / lattice / polylog (RH side):  max|D|/sqrt(N) -> 0  (FALLS)
  - random (anti-RH side):                            max|D|/sqrt(N) ~ const, and
                                                       max|D|/N -> 0 still (no floor)
  - persistence (the real anti-RH):                   max|D|/N -> const > 0
And the UNIFORMITY across S: does the falling hold at every S (so the bounded-
remainder constant stays bounded as places are added)?

No asserted verdict -- the max|D|/sqrt(N) trajectory per S decides.
"""
import math, bisect, json
LOG = [math.log(p) for p in (2,3,5,7,11,13)]
U = 0.5

def halfvecs(idx, H):
    Ls = [LOG[i] for i in idx]
    out = []
    def rec(i, ht, Lv, asum):
        if i == len(idx):
            out.append((Lv, ht, asum)); return
        Li = Ls[i]
        rec(i+1, ht, Lv, asum)
        a = 1
        while ht + a*Li <= H:
            rec(i+1, ht+a*Li, Lv+a*Li, asum+a)
            rec(i+1, ht+a*Li, Lv-a*Li, asum-a)
            a += 1
    rec(0, 0.0, 0.0, 0)
    return out

def commas_mitm(k, H):
    A = list(range(0, (k+1)//2)); B = list(range((k+1)//2, k))
    VA = halfvecs(A, H); VB = halfvecs(B, H)
    VB.sort(); LB = [v[0] for v in VB]
    out = []
    for (La, hA, sA) in VA:
        lo = bisect.bisect_left(LB, -La - U); hi = bisect.bisect_right(LB, -La + U)
        for j in range(lo, hi):
            Lb, hB, sB = VB[j]
            ht = hA + hB
            if ht > H: continue
            Lv = La + Lb
            if 0 < abs(Lv) <= U:
                out.append((ht, 1 if ((sA + sB) % 2 == 0) else -1))
    return out

print("="*72)
print("link 6, the bounded-remainder test: does max|D|/sqrt(N) FALL with N per S?")
print("="*72)
results = {}
for k, H in [(2, 60), (3, 60), (4, 56), (5, 46)]:
    cs = commas_mitm(k, H)
    cs.sort()                                 # filtration by height
    N = len(cs)
    if N < 50:
        print("  |S|=%d: only %d commas, skip" % (k, N)); continue
    # accumulate signed sum; record max|D| and ratio at log-spaced checkpoints
    checkpts = [int(N*f) for f in (0.06, 0.12, 0.25, 0.5, 1.0)]
    D = 0; maxD = 0; ci = 0; traj = []
    for n, (h, s) in enumerate(cs, 1):
        D += s
        if abs(D) > maxD: maxD = abs(D)
        if ci < len(checkpts) and n == checkpts[ci]:
            traj.append((n, maxD, maxD/math.sqrt(n), maxD/n)); ci += 1
    print("  |S|=%d  (H=%d, N=%d commas):" % (k, H, N))
    print("     %-9s | max|D| | max|D|/sqrtN | max|D|/N" % "N")
    for (n, md, r, rn) in traj:
        print("     %-9d | %-6d | %-12.4f | %.5f" % (n, md, r, rn))
    falls = traj[-1][2] < traj[0][2]
    print("     => max|D|/sqrtN %s (%.4f -> %.4f); max|D|/N -> %.5f (floor? %s)"
          % ("FALLS" if falls else "does NOT fall", traj[0][2], traj[-1][2],
             traj[-1][3], "yes" if traj[-1][3] > 0.01 else "no"))
    results["S%d" % k] = {"H": H, "N": N, "traj": traj, "falls": bool(falls),
                          "final_sqrt_grade": traj[-1][2], "final_lin": traj[-1][3]}

print("\n  UNIFORMITY across S: the final max|D|/sqrtN per S = %s"
      % ["%.4f" % results[key]["final_sqrt_grade"] for key in sorted(results)])
print("  the linear floor (max|D|/N) per S = %s"
      % ["%.5f" % results[key]["final_lin"] for key in sorted(results)])
print("  reading: FALLS at every S + no linear floor => bounded-remainder / sub-sqrtN")
print("  uniformly => link 6 holds. A non-falling S with a floor => the residual, w/ a number.")
with open("_out/134_brs_test.json","w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[JSON -> _out/134_brs_test.json]")
