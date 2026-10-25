#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
135_s_uniformity_v2.sage — CORRECTED link-6 test (2026-06-13)

Fixes from the 133 audit:
  (F1) C(S) normalization: use log(H)^{k-1}, NOT log(N)^{k-1}.
       The polylog bound (119 P3) is |D(H)| <= C(S) * log^{|S|-1}(H).
       N is the population (slab volume); H is the height parameter.
  (F2) Matched heights: run every S at the SAME set of H values where
       computationally feasible, so the across-S comparison is fair.
  (F3) Within-S trajectory: track max|D|/sqrt(N) and C(S) as H grows
       at FIXED S (134's design), not just the endpoint.

The object: D(H) = sum_{commas v with height <= H} chi(v),
  chi(v) = (-1)^{sum a_i} = (-1)^{sum |a_i|} (the parity character,
  119's verified identity: difference = 2*sum_{a_i<0} |a_i| = even).

The test: does C(S) = max|D| / log^{k-1}(H) stay BOUNDED as S grows?
  - YES => Mittag-Leffler / lim^1 = 0 => link 6 closes
  - GROWS => the residual has a number (anti-RH live)
"""
import math, json, bisect

LOG = [math.log(p) for p in (2, 3, 5, 7, 11, 13)]
U = 0.5  # the 119/084 window

# =====================================================================
# ENUMERATION — meet-in-the-middle for k >= 4, brute DFS for k <= 3
# =====================================================================

def commas_brute(k, H):
    """DFS enumeration of commas at |S|=k, height <= H, |L(v)| in (0,U]."""
    L = LOG[:k]
    out = []
    def rec(i, ht, Lv, asum):
        if i == k:
            if ht > 0 and 0 < abs(Lv) <= U:
                out.append((ht, 1 if (asum % 2 == 0) else -1))
            return
        Li = L[i]
        rec(i+1, ht, Lv, asum)
        a = 1
        while ht + a*Li <= H:
            rec(i+1, ht + a*Li, Lv + a*Li, asum + a)
            rec(i+1, ht + a*Li, Lv - a*Li, asum - a)
            a += 1
    rec(0, 0.0, 0.0, 0)
    return out

def halfvecs(idx, H):
    """Half-enumeration for MITM."""
    Ls = [LOG[i] for i in idx]
    out = []
    def rec(i, ht, Lv, asum):
        if i == len(idx):
            out.append((Lv, ht, asum))
            return
        Li = Ls[i]
        rec(i+1, ht, Lv, asum)
        a = 1
        while ht + a*Li <= H:
            rec(i+1, ht + a*Li, Lv + a*Li, asum + a)
            rec(i+1, ht + a*Li, Lv - a*Li, asum - a)
            a += 1
    rec(0, 0.0, 0.0, 0)
    return out

def commas_mitm(k, H):
    """Meet-in-the-middle enumeration for larger k."""
    A = list(range(0, (k+1)//2))
    B = list(range((k+1)//2, k))
    VA = halfvecs(A, H)
    VB = halfvecs(B, H)
    VB.sort()
    LB = [v[0] for v in VB]
    out = []
    for (La, hA, sA) in VA:
        lo = bisect.bisect_left(LB, -La - U)
        hi = bisect.bisect_right(LB, -La + U)
        for j in range(lo, hi):
            Lb, hB, sB = VB[j]
            ht = hA + hB
            if ht > H:
                continue
            Lv = La + Lb
            if 0 < abs(Lv) <= U:
                out.append((ht, 1 if ((sA + sB) % 2 == 0) else -1))
    return out

def get_commas(k, H):
    if k <= 3:
        return commas_brute(k, H)
    else:
        return commas_mitm(k, H)

# =====================================================================
# THE TEST — matched heights, corrected normalization
# =====================================================================

print("=" * 72)
print("135: CORRECTED link-6 S-uniformity test")
print("    C(S) = max|D| / log(H)^{k-1}  (the CORRECT normalization)")
print("=" * 72)

# Heights to test: shared where feasible
# At |S|=2,3: cheap, go to H=60. At |S|=4: H=50. At |S|=5: H=40.
# For the across-S comparison: use the COMMON height H=20 (all S can reach it)
# plus each S's own maximum for the within-S trajectory.

configs = [
    (2, [10, 15, 20, 25, 30, 40, 50, 60]),
    (3, [10, 15, 20, 25, 30, 36, 40]),
    (4, [10, 15, 20, 25, 30]),
    (5, [10, 15, 20, 24]),
]

results = {}

for k, H_list in configs:
    print(f"\n  |S| = {k}, primes = {[2,3,5,7,11,13][:k]}")
    print(f"  {'H':>5s} | {'N':>8s} | {'finalD':>7s} | {'max|D|':>7s} | {'max|D|/sqN':>11s} | {'C(S)=mD/lgH^k1':>15s} | {'max|D|/N':>9s}")
    print(f"  {'-'*5}-+-{'-'*8}-+-{'-'*7}-+-{'-'*7}-+-{'-'*11}-+-{'-'*15}-+-{'-'*9}")

    rows = []
    for H in H_list:
        cs = get_commas(k, H)
        cs.sort()  # order by height for accumulation
        N = len(cs)
        if N < 4:
            print(f"  {H:5d} | {N:8d} | (too few)")
            continue

        D = 0
        maxD = 0
        for (h, s) in cs:
            D += s
            if abs(D) > maxD:
                maxD = abs(D)

        sqrtgrade = maxD / math.sqrt(N)
        logH_power = math.log(H) ** (k - 1) if k > 1 else 1.0
        C_S = maxD / logH_power if logH_power > 0 else float('nan')
        linfloor = maxD / float(N)

        print(f"  {H:5d} | {N:8d} | {D:7d} | {maxD:7d} | {sqrtgrade:11.4f} | {C_S:15.4f} | {linfloor:9.5f}")
        rows.append({
            'H': int(H), 'N': int(N), 'D': int(D), 'maxD': int(maxD),
            'sqrt_grade': sqrtgrade, 'C_S': C_S, 'lin_floor': linfloor,
        })

    results[f'S{k}'] = rows

# =====================================================================
# THE ACROSS-S COMPARISON AT MATCHED HEIGHT H=20
# =====================================================================
print("\n" + "=" * 72)
print("ACROSS-S COMPARISON AT MATCHED HEIGHT H = 20")
print("=" * 72)

H_match = 20
print(f"\n  {'|S|':>4s} | {'N':>8s} | {'max|D|':>7s} | {'max|D|/sqN':>11s} | {'C(S)=mD/lgH^k1':>15s} | {'max|D|/N':>9s}")
print(f"  {'-'*4}-+-{'-'*8}-+-{'-'*7}-+-{'-'*11}-+-{'-'*15}-+-{'-'*9}")

matched_CS = []
for k, H_list in configs:
    # Find the H=20 row
    rows = results[f'S{k}']
    row20 = [r for r in rows if r['H'] == H_match]
    if row20:
        r = row20[0]
        print(f"  {k:4d} | {r['N']:8d} | {r['maxD']:7d} | {r['sqrt_grade']:11.4f} | {r['C_S']:15.4f} | {r['lin_floor']:9.5f}")
        matched_CS.append(r['C_S'])
    else:
        print(f"  {k:4d} | (H=20 not available)")

# =====================================================================
# THE WITHIN-S TRAJECTORY (does max|D|/sqrtN fall as H grows at fixed S?)
# =====================================================================
print("\n" + "=" * 72)
print("WITHIN-S TRAJECTORIES (does max|D|/sqrtN fall as H grows?)")
print("=" * 72)

for k, H_list in configs:
    rows = results[f'S{k}']
    if len(rows) < 2:
        continue
    first_sg = rows[0]['sqrt_grade']
    last_sg = rows[-1]['sqrt_grade']
    falls = last_sg < first_sg
    sg_traj = ' -> '.join('%.3f' % r['sqrt_grade'] for r in rows)
    cs_traj = ' -> '.join('%.4f' % r['C_S'] for r in rows)
    lf_traj = ' -> '.join('%.5f' % r['lin_floor'] for r in rows)
    verdict = 'FALLS' if falls else 'does NOT fall'
    print(f"\n  |S|={k}: max|D|/sqrtN trajectory: {sg_traj}")
    print(f"         {verdict} ({first_sg:.4f} -> {last_sg:.4f})")
    print(f"         C(S) trajectory: {cs_traj}")
    print(f"         max|D|/N trajectory: {lf_traj}")

# =====================================================================
# THE VERDICT (the numbers, not an assertion)
# =====================================================================
print("\n" + "=" * 72)
print("VERDICT (from the numbers)")
print("=" * 72)

print(f"\n  C(S) at matched H=20 across |S| = {matched_CS}")
if len(matched_CS) >= 2:
    grows = matched_CS[-1] > matched_CS[0]
    print(f"  C(S) {'GROWS' if grows else 'does NOT grow'} with S at matched height.")
    if not grows:
        print(f"  => Mittag-Leffler coefficient BOUNDED (or falling) at this range.")
        print(f"  => CONSISTENT with lim^1 = 0 => link 6 closure.")
    else:
        print(f"  => the coefficient GROWS — the residual has a measured rate.")

# Also: the C(S) at each S's MAXIMUM height
print(f"\n  C(S) at each S's maximum height:")
for k, H_list in configs:
    rows = results[f'S{k}']
    if rows:
        r = rows[-1]
        print(f"    |S|={k}, H={r['H']}: C(S) = {r['C_S']:.4f}")

# Anti-RH floor check: does max|D|/N approach a positive constant?
print(f"\n  Anti-RH persistence floor (max|D|/N at largest H per S):")
for k, H_list in configs:
    rows = results[f'S{k}']
    if rows:
        r = rows[-1]
        print(f"    |S|={k}: max|D|/N = {r['lin_floor']:.6f} {'FLOOR?' if r['lin_floor'] > 0.01 else '-> 0'}")

print(f"""
  HONEST CAVEATS:
  - |S| = 2,3 have enough H-range to see clear trends; |S| = 4,5 are
    computationally limited (H <= 30 and 24 respectively).
  - The across-S comparison at H=20 is the FAIR test (matched height);
    the per-S max-height C(S) values are NOT comparable across S.
  - The 032 method point: these are consistency measurements, not proofs.
  - The polylog bound |D| <= C(S)*log^{{k-1}}(H) is PROVEN only at |S|=2
    (119, Ostrowski/Sturmian); at |S| >= 3 it is the ETK-shaped conjecture.
""")

# Save
with open('_out/135_s_uniformity_v2.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("[JSON -> _out/135_s_uniformity_v2.json]")
