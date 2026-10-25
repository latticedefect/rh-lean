# -*- coding: utf-8 -*-
"""
133_s_uniformity.sage -- TEST link 6: is the comma S-uniformity uniform across S?
(2026-06-13). The closure chain (132) reduces RH to link 6 = the lim^1 vanishing
of the retract tower = the comma S-uniformity. This TESTS it: enumerate the comma
vectors v in Z^k (k=|S|) with height(v)=sum|a_i|log p_i <= H and 0 < |L(v)| <= U,
sign chi(v)=(-1)^{sum a_i} (119's parity character), accumulate the signed sum
D ordered by height, and measure max|D|, the random grade max|D|/sqrt(N), and the
polylog constant C(S)=max|D|/log^{k-1}(N). The Mittag-Leffler / lim^1=0 condition
is: C(S) BOUNDED (does not blow up with S). If C(S) stays O(1) the residual
closes; if it grows, it is open with a number.

No print-asserted verdicts -- the numbers decide.
"""
import math, itertools, json
LOG = [math.log(p) for p in (2,3,5,7,11,13)]
U = 0.5            # the 119/084 window
results = {"rows": []}

def commas(k, H):
    """all v in Z^k, sum|a_i| log p_i <= H, 0 < |sum a_i log p_i| <= U;
       DFS with height-pruning (visits the height-<=H simplex, not the box)."""
    L = LOG[:k]
    out = []
    def rec(i, ht, Lv, asum):
        if i == k:
            if ht > 0 and 0 < abs(Lv) <= U:
                out.append((ht, 1 if (asum % 2 == 0) else -1))
            return
        Li = L[i]
        rec(i+1, ht, Lv, asum)            # a_i = 0
        a = 1
        while ht + a*Li <= H:             # a_i = +a and -a, pruned by height
            rec(i+1, ht + a*Li, Lv + a*Li, asum + a)
            rec(i+1, ht + a*Li, Lv - a*Li, asum - a)
            a += 1
    rec(0, 0.0, 0.0, 0)
    return out

print("="*72)
print("TEST link 6: the comma S-uniformity  (max|D|, /sqrtN, /log^{k-1}N across S)")
print("="*72)
print("  %-4s | H   | N (commas) | final D | max|D| | max|D|/sqrtN | C(S)=max|D|/log^{k-1}N"
      % "|S|")
# match the height so the comparison is fair; smaller H at larger k for cost
for k, H in [(2, 40), (3, 36), (4, 30), (5, 24), (6, 20)]:
    cs = commas(k, H)
    cs.sort()                          # accumulate ordered by height
    D = 0; maxD = 0
    for (h, s) in cs:
        D += s
        if abs(D) > maxD: maxD = abs(D)
    N = len(cs)
    if N < 4:
        print("  %-4d | %-3d | %-10d | (too few commas)" % (k, H, N)); continue
    sqrtgrade = maxD/math.sqrt(N)
    poly = maxD/(math.log(N)**(k-1)) if N > 1 else float('nan')
    print("  %-4d | %-3d | %-10d | %-7d | %-6d | %-12.4f | %.4f"
          % (k, H, N, D, maxD, sqrtgrade, poly))
    results["rows"].append({"S": k, "H": H, "N": N, "D": D, "maxD": maxD,
                            "sqrt_grade": sqrtgrade, "C_S": poly})

# the verdict from the numbers: is C(S) bounded? is sqrt-grade falling?
Cs = [r["C_S"] for r in results["rows"]]
sg = [r["sqrt_grade"] for r in results["rows"]]
print("\n  C(S) across |S| = %s" % ["%.3f" % c for c in Cs])
print("  max|D|/sqrtN across |S| = %s" % ["%.3f" % s for s in sg])
print("\n  reading (the numbers, not an assertion):")
print("   - if C(S) stays O(1): the polylog bound is uniform -> lim^1 = 0 -> link 6 closes.")
print("   - if max|D|/sqrtN falls with N: sub-random cancellation (consistent with closure).")
print("   - if either GROWS with S: the residual is real and now has a number (anti-RH live).")
with open("_out/133_s_uniformity.json","w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[JSON -> _out/133_s_uniformity.json]")
