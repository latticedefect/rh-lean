#!/usr/bin/env sage
# =============================================================================
# 119b: THE WARHEAD AUDIT (Tom: "did you full test this" — no; this is the
# full test). Four rails 119 was missing, run before any claim stands:
#  R-1 INDEPENDENT ENUMERATION: brute-force box scan of ALL (a,b) vs the
#      one-b-per-a parametrized run on the same region — the comma SET, the
#      coset counts, and the signed sum D must be IDENTICAL.
#  R-2 POSITIVE CONTROL (the 092 lesson): the same population with seeded
#      random +/-1 signs MUST show sqrt(N)-grade excursions. If it doesn't,
#      the instrument suppresses signals and 119 is void.
#  R-3 MECHANISM CONTROL: engineered theta's — golden (all partial
#      quotients 1: predict minimal excursions) vs giant-quotient CFs
#      (a_i = 60 and 600 at the same depth: predict excursions scaling
#      ~10x) — the Sum(a_i) law tested causally, not pattern-matched.
#  R-4 |S|=3 INDEPENDENT RAIL: full triple-loop box vs the shell run.
#  + THE TIER CORRECTION, recorded: 119's seal said "|S|=2 PROVEN" — the
#    Ostrowski reduction is a proof SKETCH (the window-sampled parity sum
#    needs the epsilon-delta writeup); downgraded to derivation-sketched +
#    audit-railed. The capstone writeup remains the named item.
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("=" * 74)
print("119b: THE WARHEAD AUDIT — independent rail, positive control,")
print("      mechanism control, |S|=3 rail, tier correction")
print("=" * 74)
results = {}
L2, L3, L5 = math.log(2), math.log(3), math.log(5)
U = 0.5
t23, tU = L2/L3, U/L3

# ---------------- R-1: independent brute-force enumeration, |S|=2 -----------
print("\n[R-1] brute-force box |a|<=3000, |b|<=2000 vs parametrized run:")
brute = {}
Dbr = 0
for a in range(-3000, 3001):
    base = -a*L2
    for b in range(-2000, 2001):
        if a == 0 and b == 0:
            continue
        L = a*L2 + b*L3
        if 0 < L <= U:
            s = 1 if ((a + b) % 2 == 0) else -1
            brute[(a, b)] = s
            Dbr += s
par = {}
Dpa = 0
for n in range(1, 3001):
    for a in (n, -n):
        x = -a*t23
        b = math.floor(x + tU)
        if b > x and abs(b) <= 2000:
            s = 1 if ((a + b) % 2 == 0) else -1
            par[(a, b)] = s
            Dpa += s
assert set(brute.keys()) == set(par.keys()), \
    "SET MISMATCH: %d brute vs %d param" % (len(brute), len(par))
assert all(brute[k] == par[k] for k in brute)
assert Dbr == Dpa
print("    comma sets IDENTICAL (%d points), signs identical, D = %d both"
      % (len(brute), Dbr))
results["R1"] = {"npts": len(brute), "D": int(Dbr)}

# ---------------- R-2: positive control (random signs) ----------------------
print("\n[R-2] positive control — same strip, seeded random signs:")
import random as pyrand
NMAX = 2*10**6
trials = []
for seed in (167, 197, 263):
    pyrand.seed(int(seed))
    Dr = 0
    maxDr = 0
    npts = 0
    for n in range(1, NMAX + 1):
        for a in (n, -n):
            x = -a*t23
            b = math.floor(x + tU)
            if b > x:
                npts += 1
                Dr += 1 if pyrand.random() < 0.5 else -1
                if abs(Dr) > maxDr:
                    maxDr = abs(Dr)
    trials.append(maxDr)
    print("    seed %d: max|D_rand| = %d  (sqrt(N) = %.0f; ratio %.2f)"
          % (seed, maxDr, math.sqrt(npts), maxDr/math.sqrt(npts)))
assert min(trials) > 200, "instrument suppresses random signs?!"
print("    => the instrument SEES sqrt(N)-grade excursions on random signs")
print("       (119's max|D| = 5 on the TRUE signs is %d-%dx below) — the"
      % (min(trials)//5, max(trials)//5))
print("       positive control PASSES; 119's cancellation is the signs,")
print("       not the instrument.")
results["R2"] = {"max_rand": [int(t) for t in trials], "true_maxD": 5}

# ---------------- R-3: mechanism control (engineered thetas) ----------------
print("\n[R-3] mechanism control — the Sum(a_i) law tested causally:")
def theta_from_cf(cf):
    x = float(cf[-1])
    for ai in reversed(cf[:-1]):
        x = ai + 1/x
    return x

def strip_maxD(theta, N, win):
    D = 0; maxD = 0; npts = 0
    for n in range(1, N + 1):
        for a in (n, -n):
            x = -a*theta
            b = math.floor(x + win)
            if b > x:
                npts += 1
                D += 1 if ((a + b) % 2 == 0) else -1
                if abs(D) > maxD:
                    maxD = abs(D)
    return maxD, npts

cases = [("golden [0;1,1,1,...]", [0] + [1]*30, None),
         ("giant a_5=60", [0, 1, 1, 2, 60, 1, 1, 2, 1, 1, 1, 1], 60),
         ("giant a_5=600", [0, 1, 1, 2, 600, 1, 1, 2, 1, 1, 1, 1], 600)]
mech = []
for name, cf, ai in cases:
    th = theta_from_cf(cf)
    mD, npts = strip_maxD(th, 50000, 0.455)
    mech.append((name, mD))
    print("    %-22s theta=%.6f  max|D|(N=5e4) = %d" % (name, th, mD))
r_big = mech[2][1]/float(max(mech[1][1], 1))
print("    golden (all a_i=1): minimal excursion %d; a_i=600 vs a_i=60"
      % mech[0][1])
print("    excursion ratio = %.1f (prediction ~10x if the Sum(a_i) law is"
      % r_big)
print("    causal): %s" % ("MECHANISM CONFIRMED" if 4 < r_big < 25
                           else "NOT confirmed — investigate"))
results["R3"] = {"cases": [(n_, int(m_)) for n_, m_ in mech],
                 "ratio": float(r_big)}

# ---------------- R-4: |S|=3 independent rail --------------------------------
print("\n[R-4] |S|=3 brute triple-loop |a|,|b|,|c| <= 60 vs shell logic:")
t25, t35, tU5 = L2/L5, L3/L5, U/L5
Db = 0; nb = 0
setb = set()
for a in range(-60, 61):
    for b in range(-60, 61):
        for c in range(-60, 61):
            if a == 0 and b == 0 and c == 0:
                continue
            L = a*L2 + b*L3 + c*L5
            if 0 < L <= U:
                nb += 1
                Db += 1 if ((a + b + c) % 2 == 0) else -1
                setb.add((a, b, c))
Ds = 0; ns = 0
sets = set()
for a in range(-60, 61):
    for b in range(-60, 61):
        if a == 0 and b == 0:
            x = 0.0
        x = -a*t25 - b*t35
        c = math.floor(x + tU5)
        if c > x and abs(c) <= 60 and not (a == 0 and b == 0 and c == 0):
            ns += 1
            Ds += 1 if ((a + b + c) % 2 == 0) else -1
            sets.add((a, b, c))
assert setb == sets and Db == Ds, "S3 mismatch: %d/%d vs %d/%d" % (nb, Db, ns, Ds)
print("    sets IDENTICAL (%d commas), D = %d both — shell logic verified"
      % (nb, Db))
results["R4"] = {"npts": nb, "D": int(Db)}

# ---------------- the tier correction ----------------------------------------
print("""
[TIER CORRECTION, recorded] 119's seal wrote "the |S|=2 case PROVEN".
DOWNGRADED: the Ostrowski reduction is a proof SKETCH — the classical
bound is for full Beatty parity sums; the window-SAMPLED version (the
character along the Sturmian subset) needs its own epsilon-delta pass.
Status: derivation-sketched + audit-railed (R-1..R-4) + measured over
six decades. The full proof remains the named capstone item. Nothing
else in 119 changes; the RANDOM-branch kill now stands on a POSITIVE
CONTROL instead of an assumption.""")

with open(os.path.join(OUT, "119b_warhead_audit.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("[saved] _out/119b_warhead_audit.json")
print("=" * 74)
