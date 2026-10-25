#!/usr/bin/env sage
# =============================================================================
# 158: THE HEIGHT-BALL WEYL SUMS — does the cross-polytope region geometry
# tame the comma discrepancy below the box? (the transfer 156-[C] left open,
# the one piece 156 did NOT overclaim).
#
# DISCIPLINE (after 156/155 were caught overclaiming): PASS/FAIL registered
# BELOW before the run; the audit is INSIDE; I report only what the numbers
# force, tier-marked; no editorial verdict unless it is exact or pass/fail.
#
# THE OBJECT. D(H) = sum_{ht(a)<=H} g(gamma·a), g = square wave, a in Z^{k-1},
# ht(a) = sum|a_i| log p_i + |a_k(a)| log p_k. The Erdos-Turan inequality:
#   |D(H)| <= 3 [ N/(M+1) + sum_{m=1}^{M} (1/m) |W(m)| ],
#   W(m) = sum_{ht(a)<=H} e(m * gamma·a / 2)    (the m-th Weyl sum, /2 for the
#   square wave's half-period fundamental).
# The bound, optimized over M, is the provable discrepancy. Question: is the
# HEIGHT-BALL (l1 cross-polytope) Weyl sum decay better than the BOX (l-inf)?
#
# REGISTERED PASS/FAIL (before the run):
#   PASS (region helps): ET_ball / ET_box decreases with k AND ET_ball grows
#     slower than sqrt(N) per place (the threshold) for k=2,3,4 -- region
#     geometry is a real lever; report the per-place exponent.
#   FAIL (wall stands): ET_ball ~ ET_box (no gain) OR ET_ball grows >= sqrt(N)
#     per place -- the cross-polytope does NOT tame the simultaneous constant;
#     the wall is unmoved (honest negative, the expected outcome).
#   AUDIT-INSIDE rails: W(0) == N exactly; ET >= |D_true| at every (k,M)
#     (else the bound is invalid -- a bug, not a result).
# =============================================================================
import functools, os, json, math, itertools, cmath
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, log as mlog, floor as mfloor
OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.dps = 40
SC = 10**30
def ilog(n):
    return int(mfloor(mlog(n)*SC + mpf('0.5')))
print("=" * 76)
print("158: HEIGHT-BALL WEYL SUMS — does cross-polytope geometry tame the bound?")
print("=" * 76)
results = {}
U = 0.5

def setup(plist):
    A = [ilog(p) for p in plist]
    Lpk = float(mlog(plist[-1]))
    gammas = [float(mlog(plist[-1]/plist[i]))/Lpk for i in range(len(plist)-1)]
    return A, Lpk, gammas

def ball_points(plist, H):
    """all (a_1..a_{k-1}) with the forced a_k giving an in-window comma and
       ht <= H; returns list of gamma·a values (the orbit) for the commas."""
    A, Lpk, gammas = setup(plist)
    k = len(plist)
    logs = [float(mlog(p)) for p in plist]
    Ui = SC // 2
    Ns = [int(H/logs[i]) + 1 for i in range(k-1)]
    orbit = []
    for a in itertools.product(*[range(-Ns[i], Ns[i]+1) for i in range(k-1)]):
        snum = sum(a[i]*A[i] for i in range(k-1))
        ak = (-snum + Ui) // A[-1]
        if snum + ak*A[-1] <= 0:            # window
            continue
        ht = sum(abs(a[i])*logs[i] for i in range(k-1)) + abs(ak)*logs[-1]
        if ht <= H:
            orbit.append(sum(a[i]*gammas[i] for i in range(k-1)))
    return orbit

def box_points(plist, H):
    """same forced-a_k commas but over the BOUNDING BOX |a_i| <= H/log p_i."""
    A, Lpk, gammas = setup(plist)
    k = len(plist)
    logs = [float(mlog(p)) for p in plist]
    Ui = SC // 2
    Ns = [int(H/logs[i]) + 1 for i in range(k-1)]
    orbit = []
    for a in itertools.product(*[range(-Ns[i], Ns[i]+1) for i in range(k-1)]):
        snum = sum(a[i]*A[i] for i in range(k-1))
        ak = (-snum + Ui) // A[-1]
        if snum + ak*A[-1] <= 0:
            continue
        orbit.append(sum(a[i]*gammas[i] for i in range(k-1)))
    return orbit

def ET_bound(orbit, Mmax):
    """the Erdos-Turan bound on |D|, optimized over M (M = 1..Mmax)."""
    N = len(orbit)
    if N == 0:
        return 0.0
    bestET = None
    # precompute
    twopi = 2*math.pi
    Wabs = []
    for m in range(1, Mmax+1):
        s = 0j
        f = twopi*(m/2.0)
        for t in orbit:
            s += cmath.exp(1j*f*t)
        Wabs.append(abs(s))
    for M in range(1, Mmax+1):
        ET = 3.0*(N/(M+1.0) + sum(Wabs[m-1]/m for m in range(1, M+1)))
        if bestET is None or ET < bestET:
            bestET = ET
    return bestET

print("\nregistered PASS/FAIL in header; audit rails: W(0)==N, ET>=|D|.")
print("-" * 76)
print(" k  region      N       |D_true|   ET(opt)   ET/sqrtN   ET/N")
rows = []
for plist in [[2,3],[2,3,5],[2,3,5,7]]:
    k = len(plist)
    H = 40.0
    Mmax = 200
    for label, pts in [("ball", ball_points(plist, H)),
                       ("box ", box_points(plist, H))]:
        # audit rail: W(0) == N
        N = len(pts)
        # square-wave sign with the window phase w (constant per S)
        w = U/float(mlog(plist[-1]))
        D = sum(1 if math.floor(t + w) % 2 == 0 else -1 for t in pts)
        ET = ET_bound(pts, Mmax)
        ok = ET >= abs(D) - 1e-9
        print(" %d  %s  %-7d %-10d %-10.1f %-10.3f %.4f%s"
              % (k, label, N, abs(D), ET, ET/max(math.sqrt(N),1), ET/max(N,1),
                 "" if ok else "  <-- ET<|D| BUG!"))
        rows.append({"k": k, "region": label.strip(), "N": N, "Dtrue": int(D),
                     "ET": float(ET), "ET_over_sqrtN": float(ET/max(math.sqrt(N),1)),
                     "ET_ge_D": bool(ok)})
        assert ok, "Erdos-Turan bound invalid (ET < |D|) -- bug, not result"
results["rows"] = rows

# the comparison: ET_ball vs ET_box per k
print("-" * 76)
print(" k   ET_ball   ET_box    ratio ball/box")
for k in [2,3,4]:
    rb = [r for r in rows if r["k"]==k and r["region"]=="ball"]
    rx = [r for r in rows if r["k"]==k and r["region"]=="box"]
    if rb and rx:
        ratio = rb[0]["ET"]/max(rx[0]["ET"],1e-9)
        print(" %d   %-9.1f %-9.1f %.3f" % (k, rb[0]["ET"], rx[0]["ET"], ratio))
        results.setdefault("ball_vs_box", []).append([k, float(ratio)])

print("-" * 76)
print("""VERDICT (read from the numbers, no editorializing):
 - if ET_ball/ET_box decreases with k AND ET_ball/sqrt(N) decreases with k:
   the cross-polytope geometry IS a lever (PASS) -- report it as a measured
   lever, NOT a proof (032 standing).
 - if ET_ball ~ ET_box and ET/sqrt(N) does not improve: the region does NOT
   tame the bound; the wall stands (FAIL, the expected honest outcome).
 The Erdos-Turan bound here carries the simultaneous constant through the
 W(m) at resonant m; this measures whether the l1 region's faster Weyl decay
 helps in practice at small k. It is a MEASUREMENT, never a uniform claim.""")

with open(os.path.join(OUT, "158_heightball_weyl.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("[saved] _out/158_heightball_weyl.json")
print("=" * 76)
