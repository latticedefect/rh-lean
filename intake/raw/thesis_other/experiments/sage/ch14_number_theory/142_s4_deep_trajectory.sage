#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
142_s4_deep_trajectory.sage — Front 3, Experiment 142

THE TEST: push |S|=4 to H=35–50 via MITM and track C(S) = max|D|/log(H)^3
with the corrected normalization (135's fix). The 135 trajectory at |S|=4
fell 1.64 -> 0.81 over H=10-30. Does it stabilize? Continue falling? Grow?

REGISTERED PREDICTIONS (before any computation):
  P1: C(S) stays bounded (< 2) at H=50  =>  polylog bound holds at |S|=4
  P2: max|D|/sqrt(N) continues falling   =>  bounded-remainder signature
  P3: max|D|/N -> 0                      =>  no persistence floor (anti-RH dead)
Kill: C(S) grows past 2 at H>=35 => the polylog bound is under pressure at |S|=4.

CONVENTIONS (stated once, matching 119/135):
  - primes: {2, 3, 5, 7}
  - height: sum |a_i| * log p_i  (L1/Weil height)
  - window: 0 < |sum a_i * log p_i| <= 0.5
  - sign: (-1)^{sum a_i} = (-1)^{sum |a_i|} (the parity character, 119's identity)
  - normalization: C(S) = max|D| / log(H)^{k-1}, k = |S| = 4

MACHINE RULES (034g standing):
  - MITM with bisect, NOT brute DFS at |S|=4
  - NCPU = 1 (serial — the MITM is memory-light and fast enough)
  - RAM arithmetic: each halfvec is ~3 floats, manageable
"""
import math, bisect, json, time

LOG = [math.log(p) for p in (2, 3, 5, 7)]
U = 0.5
k = 4

def halfvecs(idx, H):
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

def commas_mitm(H):
    A = [0, 1]  # primes 2, 3
    B = [2, 3]  # primes 5, 7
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

print("=" * 72)
print("142: |S|=4 DEEP TRAJECTORY — C(S) = max|D| / log(H)^3")
print("     primes = {2, 3, 5, 7}, window U = 0.5")
print("=" * 72)

# The heights: 135's range (10-30) PLUS the new deep range (35-50)
H_list = [10, 15, 20, 25, 30, 35, 40, 45, 50]

print(f"\n  {'H':>5s} | {'N':>8s} | {'finalD':>7s} | {'maxD':>7s} | {'mD/sqN':>8s} | {'C(S)':>10s} | {'mD/N':>9s} | {'time':>5s}")
print(f"  {'-'*5}-+-{'-'*8}-+-{'-'*7}-+-{'-'*7}-+-{'-'*8}-+-{'-'*10}-+-{'-'*9}-+-{'-'*5}")

rows = []
for H in H_list:
    t0 = time.time()
    cs = commas_mitm(H)
    cs.sort()
    N = len(cs)
    elapsed = time.time() - t0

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
    logH3 = math.log(H) ** 3
    C_S = maxD / logH3
    linfloor = maxD / float(N)

    print(f"  {H:5d} | {N:8d} | {D:7d} | {maxD:7d} | {sqrtgrade:8.4f} | {C_S:10.4f} | {linfloor:9.5f} | {elapsed:5.1f}s")
    rows.append({
        'H': int(H), 'N': int(N), 'D': int(D), 'maxD': int(maxD),
        'sqrt_grade': sqrtgrade, 'C_S': C_S, 'lin_floor': linfloor,
        'time_s': elapsed,
    })

# =====================================================================
# ANALYSIS
# =====================================================================
print("\n" + "=" * 72)
print("ANALYSIS")
print("=" * 72)

# The trajectory
CS_traj = [r['C_S'] for r in rows]
sg_traj = [r['sqrt_grade'] for r in rows]
lf_traj = [r['lin_floor'] for r in rows]
H_traj = [r['H'] for r in rows]

print(f"\n  C(S) trajectory:      {', '.join('%.3f' % c for c in CS_traj)}")
print(f"  max|D|/sqrtN traj:    {', '.join('%.3f' % s for s in sg_traj)}")
print(f"  max|D|/N traj:        {', '.join('%.5f' % l for l in lf_traj)}")

# P1: does C(S) stay < 2?
max_CS = max(CS_traj)
print(f"\n  P1 (C(S) < 2): max C(S) = {max_CS:.4f} {'PASS' if max_CS < 2 else 'FAIL'}")

# P2: does max|D|/sqrtN fall overall?
falls = sg_traj[-1] < sg_traj[0]
print(f"  P2 (sqrtN falls): {sg_traj[0]:.4f} -> {sg_traj[-1]:.4f} {'FALLS' if falls else 'does NOT fall'}")

# P3: does max|D|/N -> 0?
floor_trend = lf_traj[-1] < lf_traj[0]
print(f"  P3 (no floor): {lf_traj[0]:.5f} -> {lf_traj[-1]:.5f} {'-> 0' if floor_trend else 'FLOOR?'}")

# The NEW data (H >= 35): does C(S) continue the 135 trajectory or diverge?
if len(rows) > 5:
    old_CS = [r['C_S'] for r in rows if r['H'] <= 30]
    new_CS = [r['C_S'] for r in rows if r['H'] > 30]
    print(f"\n  135 range (H<=30): C(S) = {', '.join('%.3f' % c for c in old_CS)}")
    print(f"  NEW range (H>30):  C(S) = {', '.join('%.3f' % c for c in new_CS)}")
    if new_CS:
        if max(new_CS) > max(old_CS) * 1.5:
            print(f"  WARNING: new C(S) significantly ABOVE old range — growth signal")
        elif max(new_CS) <= max(old_CS):
            print(f"  C(S) STAYS WITHIN the old range — boundedness continues")
        else:
            print(f"  C(S) MILDLY ABOVE old max — inconclusive, more data needed")

# Positive control: max|D| itself
print(f"\n  max|D| trajectory: {', '.join(str(r['maxD']) for r in rows)}")
print(f"  N trajectory:      {', '.join(str(r['N']) for r in rows)}")

# 032 standing
print(f"""
  TIER: computation-grade measurements with corrected normalization.
  The 032 method point: these are consistency checks, not proofs.
  The polylog bound |D| <= C(S)*log^3(H) is NOT proven at |S|=4
  (only at |S|=2 via 119's Ostrowski/Baker).
""")

# Save
with open('_out/142_s4_deep_trajectory.json', 'w') as f:
    json.dump({'k': k, 'rows': rows}, f, indent=2, default=str)
print("[JSON -> _out/142_s4_deep_trajectory.json]")
