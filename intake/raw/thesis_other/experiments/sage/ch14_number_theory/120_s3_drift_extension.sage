#!/usr/bin/env sage
# =============================================================================
# 120: THE S3-DRIFT EXTENSION (the detail-read's sharpest dropped item,
# fired at Tom's order). 091's per-stratum columns showed S2 pinned at
# +-1 forever while S3 (the omega=3 stratum's Liouville sum) trends
# sign-stable positive at the top of the ladder (-5 -> +3 -> +9 -> +10
# over H = 50..100), echoed at |S|=5 (-14 -> 0 -> +27). The only
# same-direction drift anywhere in the comma data — a nascent floor
# would look exactly like this. EXTEND: H x5 at |S|=3 (to 500), x2.5 at
# |S|=5 (to 100), per-stratum, conventions stated inline.
#
# CONVENTIONS (the detail-read rule): window 0 < L <= U = 1/2 (091's);
# height = SUM_i |a_i| log p_i <= H (L1/WEIL height — 091's, read from its script line 20; the first run used max-coordinate and the rail caught it); sign =
# Liouville lambda(num*den) = (-1)^(sum |a_i|); strata by omega =
# #distinct primes with nonzero exponent. |S|=3 pipeline INTEGER-EXACT
# (119f method, scaled logs 10^36, no floats); |S|=5 MITM float64 with
# edge-margin flags (the float approach 119f validated).
#
# RAIL: the |S|=3 ladder must REPRODUCE 091's table at H = 30..100:
#   totals (-2, -1, -6, +4, +8, +9), S2 = (+1,+1,-1,+1,-1,-1),
#   S3 = (-3,-2,-5,+3,+9,+10), N = (276, 495, 758, 1104, 1942, 3071).
#
# REGISTERED BRANCHES:
#  B-1 OSCILLATION (lattice): S3 returns through 0 with sign changes;
#      |S3| stays well below sqrt(N3). The drift was small numbers.
#  B-2 STRUCTURED DRIFT: S3 keeps one sign and grows ~ H (note: the
#      slab BOUNDARY is ~ H and sqrt(N) is ~ H too — a deterministic
#      boundary term is sqrt(N)-scale by accident of dimension; the
#      discriminator is DERIVABILITY, not scaling: if B-2, the next
#      receipt computes the boundary parity imbalance directly).
#  B-3 FLOOR (anti-RH, with a number): S3/N3 stalls at a nonzero level
#      (or sustained S3 ~ sqrt(N3) growth with one sign) — then the 092
#      validated detector is the cross-check before any claim.
# =============================================================================
import functools, os, json, math, bisect
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, log as mlog, floor as mfloor
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("=" * 74)
print("120: THE S3 DRIFT — 091's ladder extended x5 (|S|=3) and x2.5 (|S|=5)")
print("=" * 74)
results = {}

mp.dps = 50
SC = 10**36
def ilog(x):
    return int(mfloor(mlog(x)*SC + mpf('0.5')))
A2, A3, A5, A7, A11 = ilog(2), ilog(3), ilog(5), ilog(7), ilog(11)
U_int = SC // 2

# ---------------- Part A: |S| = 3, integer-exact, H to 500 -------------------
print("\n[A] |S| = {2,3,5}, integer-exact, log-height to 500:")
HEDGES = [30, 40, 50, 60, 80, 100, 130, 170, 220, 280, 360, 500]
amax = int(500*SC // A2) + 1
bmax = int(500*SC // A3) + 1
# per H-bin, per omega: [count, signed]
bins = {(h, om): [0, 0] for h in HEDGES for om in (2, 3)}
for a in range(-amax, amax + 1):
    aa = a*A2
    ha = abs(a)*A2
    if ha > 500*SC:
        continue
    for b in range(-bmax, bmax + 1):
        hb = abs(b)*A3
        if ha + hb > 500*SC:
            continue
        c = (-(aa + b*A3) + U_int) // A5
        L = aa + b*A3 + c*A5
        if L <= 0:
            continue
        if a == 0 and b == 0 and c == 0:
            continue
        h = ha + hb + abs(c)*A5          # L1/Weil height (091 line 20)
        if h > 500*SC:
            continue
        om = (1 if a != 0 else 0) + (1 if b != 0 else 0) + (1 if c != 0 else 0)
        if om < 2:
            continue
        s = 1 if ((abs(a) + abs(b) + abs(c)) % 2 == 0) else -1
        for H in HEDGES:
            if h <= H*SC:
                bins[(H, om)][0] += 1
                bins[(H, om)][1] += s
                break
# cumulative
print("    H      N(H)     S_tot   S2(om=2)  S3(om=3)  N3       |S3|/sqrtN3")
cum = {om: [0, 0] for om in (2, 3)}
tabA = []
r091 = {30: (-2, 1, -3, 276), 40: (-1, 1, -2, 495), 50: (-6, -1, -5, 758),
        60: (4, 1, 3, 1104), 80: (8, -1, 9, 1942), 100: (9, -1, 10, 3071)}
railA = True
for H in HEDGES:
    for om in (2, 3):
        cum[om][0] += bins[(H, om)][0]
        cum[om][1] += bins[(H, om)][1]
    N = cum[2][0] + cum[3][0]
    St = cum[2][1] + cum[3][1]
    rat = abs(cum[3][1])/math.sqrt(max(cum[3][0], 1))
    print("    %-6d %-8d %+-7d %+-9d %+-9d %-8d %.3f"
          % (H, N, St, cum[2][1], cum[3][1], cum[3][0], rat))
    tabA.append((H, N, St, cum[2][1], cum[3][1], cum[3][0]))
    if H in r091:
        e = r091[H]
        ok = (St == e[0] and cum[2][1] == e[1] and cum[3][1] == e[2]
              and N == e[3])
        railA = railA and ok
        if not ok:
            print("       RAIL MISMATCH vs 091 at H=%d: got (%d,%d,%d,%d)"
                  " expected %s" % (H, St, cum[2][1], cum[3][1], N, e))
assert railA, "091 rail failed!"
print("    RAIL: 091's six rows reproduced EXACTLY (integer pipeline).")
results["S3_ladder"] = tabA

# ---------------- Part B: |S| = 5 MITM, H to 100 -----------------------------
print("\n[B] |S| = {2,3,5,7,11}, MITM (float64, edge-flagged), H to 100:")
import numpy as np
H5 = 100.0
L2f, L3f, L5f, L7f, L11f = (math.log(2), math.log(3), math.log(5),
                            math.log(7), math.log(11))
# half A = {2,3}; half B = {5,7,11}
av = []
for a in range(-int(H5/L2f), int(H5/L2f) + 1):
    for b in range(-int(H5/L3f), int(H5/L3f) + 1):
        h = abs(a)*L2f + abs(b)*L3f
        if h <= H5:
            av.append((a*L2f + b*L3f, (abs(a) + abs(b)) % 2,
                       (a != 0) + (b != 0), h))
bv = []
for c in range(-int(H5/L5f), int(H5/L5f) + 1):
    for d in range(-int(H5/L7f), int(H5/L7f) + 1):
        hcd = abs(c)*L5f + abs(d)*L7f
        if hcd > H5:
            continue
        for e in range(-int(H5/L11f), int(H5/L11f) + 1):
            h = hcd + abs(e)*L11f
            if h <= H5:
                bv.append((c*L5f + d*L7f + e*L11f,
                           (abs(c) + abs(d) + abs(e)) % 2,
                           (c != 0) + (d != 0) + (e != 0), h))
print("    half sizes: |A| = %d, |B| = %d" % (len(av), len(bv)))
bv.sort()
bL = np.array([x[0] for x in bv])
bP = np.array([x[1] for x in bv], dtype=np.int8)
bZ = np.array([x[2] for x in bv], dtype=np.int8)
bH = np.array([x[3] for x in bv])
H5EDGES = [25.0, 32.0, 40.0, 50.0, 63.0, 80.0, 100.0]
acc = {}     # (Hidx, omega) -> [count, signed]
UF = 0.5
edge_flags = 0
for (la, pa, za, ha) in av:
    lo = bisect.bisect_right(bL, -la)
    hi = bisect.bisect_right(bL, -la + UF)
    if hi <= lo:
        continue
    sl = slice(lo, hi)
    # edge margins (float trust check)
    m1 = (bL[lo] + la)
    m2 = (-la + UF - bL[hi - 1])
    if m1 < 1e-10 or m2 < 1e-10:
        edge_flags += 1
    hh = bH[sl] + ha                  # L1 pair height (091 line 156)
    om = bZ[sl] + za
    sg = 1 - 2*((bP[sl] + pa) % 2)
    Hidx = np.searchsorted(H5EDGES, hh)
    valid = (om >= 2) & (Hidx < len(H5EDGES))
    for k in range(len(hh)):
        if valid[k]:
            key = (int(Hidx[k]), int(om[k]))
            if key not in acc:
                acc[key] = [0, 0]
            acc[key][0] += 1
            acc[key][1] += int(sg[k])
assert edge_flags == 0, "float edge margin < 1e-10 — needs exact recheck"
print("    edge flags: 0 (float window decisions all safe)")
print("    H      N(H)      S_tot    S2      S3      S4      S5      |S345|/sqrtN")
cum5 = {om: [0, 0] for om in (2, 3, 4, 5)}
tabB = []
r091b = {25.0: -14, 32.0: 0, 40.0: 27}
for i, H in enumerate(H5EDGES):
    for om in (2, 3, 4, 5):
        if (i, om) in acc:
            cum5[om][0] += acc[(i, om)][0]
            cum5[om][1] += acc[(i, om)][1]
    N = sum(cum5[o][0] for o in cum5)
    St = sum(cum5[o][1] for o in cum5)
    s345 = cum5[3][1] + cum5[4][1] + cum5[5][1]
    print("    %-6.0f %-9d %+-8d %+-7d %+-7d %+-7d %+-7d %.3f"
          % (H, N, St, cum5[2][1], cum5[3][1], cum5[4][1], cum5[5][1],
             abs(s345)/math.sqrt(max(N, 1))))
    tabB.append((H, N, St, cum5[2][1], cum5[3][1], cum5[4][1], cum5[5][1]))
    if H in r091b and St != r091b[H]:
        print("       NOTE vs 091 L5 at H=%.0f: got %+d, 091 read %+d"
              " (conventions/cap check owed if mismatch)" % (H, St, r091b[H]))
results["S5_ladder"] = tabB

# ---------------- verdict ----------------------------------------------------
print("""
[VERDICT — read against the registered branches]
   B-1 oscillation: S3 (and S_tot) return through 0 with sign changes
       as H grows, ratios falling.
   B-2 structured drift: one sign held, growth ~ H (derivable boundary
       candidate — the next receipt computes the slab-boundary parity
       imbalance directly).
   B-3 floor: ratio to sqrt(N) sustained/growing with one sign — the
       anti-RH number; 092 cross-check before any claim.
   The tables above are the data; the branch is read off them, not
   asserted here. (032 standing throughout.)""")

with open(os.path.join(OUT, "120_s3_drift.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("[saved] _out/120_s3_drift.json")
print("=" * 74)
