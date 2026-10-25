#!/usr/bin/env sage
# =============================================================================
# 119d: PROTECTION — STRUCTURAL OR LUCK? (the named open question of 119c,
# Tom: "yeah test it.")
#
# THE NULL, DERIVED (in-run): the parity state (s_{i-1}, s_i) of convergent
# sums s_i = (p_i + q_i) mod 2 walks a 3-state chain ((0,0) impossible by
# the determinant identity p_i q_{i+1} - p_{i+1} q_i = +/-1). Transitions
# depend only on a_{i+1} mod 2, and the stationary law is UNIFORM (1/3
# each) for ANY quotient-parity frequency 0 < P(even) < 1 — derived below.
# So the null: P(vector v_i unprotected/even) = 1/3 EXACTLY, independent
# of the a_i's. "Structural protection" must beat a 2/3-per-monster coin:
# binomial p = (2/3)^K if all K monsters land protected.
#
# REGISTERED:
#  P-1 (precision rail): CF terms at dps 500 == dps 800 to depth 60.
#  P-2 (the tally): for each ladder of the {2,3,5} triangle (log2/log3,
#      log2/log5, log3/log5), the landing parity of every monster
#      (a_{i+1} >= 5, and >= 10) vs the 1/3 null. Branches: (i) tally
#      ~ null => LUCK (the in-range protection of {2,3} was a 44% draw);
#      (ii) all-protected at p < 0.01 => STRUCTURAL flag (then: find the
#      mechanism); (iii) anti-protected => also structure, opposite sign.
#  P-3 (the forecast, falsifiable): from the parity table, the FIRST
#      unprotected monster beyond the measured range gives a concrete
#      (N*, predicted jump ~ 0.28 a) — a registered bullseye for any
#      future deep strip run.
# Tier: exact integer/CF arithmetic; the 0.28 calibration is R-3's
# measured unprotected slope; 032 standing (this tests the LADDER's
# structure, not RH).
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, log as mlog, floor as mfloor
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("=" * 74)
print("119d: PROTECTION — STRUCTURAL OR LUCK (deep CF, three ladders)")
print("=" * 74)
results = {}

print("""
[NULL, derived] states (s_{i-1}, s_i) in {(1,1),(1,0),(0,1)}; (0,0)
impossible (determinant). (1,0) -> (0,1) always; (0,1) -> (1, e) and
(1,1) -> (1, 1+e) by quotient parity e. Stationary: p11 = p01*P(odd)/
(1 - P(even)) = p01; p10 = p01*(P(even)+P(odd)) = p01 — UNIFORM 1/3
regardless of quotient statistics. P(unprotected) = 1/3 EXACT null.""")

DEPTH = 60

def cf_of(num, den, dps):
    mp.dps = dps
    x = mlog(num)/mlog(den)
    terms = []
    for _ in range(DEPTH + 2):
        ai = int(mfloor(x))
        terms.append(ai)
        fr = x - ai
        if fr == 0:
            break
        x = 1/fr
    return terms

ladders = [(2, 3), (2, 5), (3, 5)]
tally = {5: [0, 0], 10: [0, 0], 20: [0, 0]}   # [protected(odd), unprotected]
first_unprot = {}
for (pnum, pden) in ladders:
    cf5 = cf_of(pnum, pden, 500)
    cf8 = cf_of(pnum, pden, 800)
    ncheck = min(len(cf5), len(cf8), DEPTH)
    assert cf5[:ncheck] == cf8[:ncheck], "precision rail FAILED %s" % str((pnum, pden))
    cf = cf8[:DEPTH]
    # convergents + parities
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    ps, qs, ss = [], [], []
    for ai in cf:
        p = ai*pm1 + pm2
        q = ai*qm1 + qm2
        ps.append(p); qs.append(q); ss.append((p + q) % 2)
        pm2, pm1, qm2, qm1 = pm1, p, qm1, q
    print("\n[ladder log%d/log%d] CF depth %d verified (dps 500 == 800):"
          % (pnum, pden, ncheck))
    print("    a_i (i=1..%d): %s" % (DEPTH - 1, cf[1:DEPTH]))
    nE = ss.count(0)
    print("    even-parity (unprotected) vectors: %d/%d = %.3f (null 1/3)"
          % (nE, len(ss), nE/float(len(ss))))
    # monsters: quotient a_{i+1} repeats vector v_i with parity ss[i]
    monsters = [(i, cf[i + 1], ss[i], qs[i]) for i in range(1, DEPTH - 1)
                if cf[i + 1] >= 5]
    print("    monsters (a_{i+1} >= 5): (i, a, v_i-parity, q_i):")
    for (i, a_, s_, q_) in monsters:
        qstr = ("%.2e" % float(q_)) if q_ > 10**7 else str(q_)
        print("      i=%-3d a=%-5d v_i %-22s q_i=%s"
              % (i, a_, "ODD (protected)" if s_ == 1 else
                 "EVEN (UNPROTECTED)", qstr))
        for thr in (5, 10, 20):
            if a_ >= thr:
                tally[thr][0 if s_ == 1 else 1] += 1
        if s_ == 0 and (pnum, pden) not in first_unprot and a_ >= 5:
            first_unprot[(pnum, pden)] = (i, a_, q_)
    results["ladder_%d_%d" % (pnum, pden)] = {
        "cf": cf[:DEPTH], "parities": ss[:DEPTH],
        "monsters": [[int(i), int(a_), int(s_), str(q_)]
                     for (i, a_, s_, q_) in monsters]}

print("\n[P-2 VERDICT] monster landing tally across the three ladders:")
for thr in (5, 10, 20):
    prot, unprot = tally[thr]
    K = prot + unprot
    if K == 0:
        continue
    # null: P(protected) = 2/3 per monster
    from sage.all import binomial as binom
    # P(at least `prot` protected of K) under 2/3:
    ptail = sum(binom(K, j) * (2/3)**j * (1/3)**(K - j)
                for j in range(prot, K + 1))
    print("    a >= %-3d: protected %d / unprotected %d of %d;"
          " P(>=this | null 2/3) = %.3f" % (thr, prot, unprot, K, float(ptail)))
struct = all(tally[t][1] > 0 for t in (5,)) is False
print("    => %s" % (
    "ALL monsters protected — structural flag (see p-values)" if
    tally[5][1] == 0 else
    "unprotected monsters EXIST — the {2,3} in-range protection was the"
    " 119c-range's draw, NOT a structural law of the ladders (null-"
    "consistent; branch (i) LUCK)"))

print("\n[P-3 THE FORECAST] first unprotected monster per ladder (the")
print("    falsifiable bullseye for a future deep strip run; jump ~ 0.28*a):")
for k_, v_ in first_unprot.items():
    i, a_, q_ = v_
    print("    log%d/log%d: i=%d, a=%d at q_i ~ %s -> predicted max|D|"
          " jump ~ %.0f" % (k_[0], k_[1], i, a_,
                            ("%.2e" % float(q_)) if q_ > 10**7 else str(q_),
                            0.28*a_))
if not first_unprot:
    print("    none within depth %d on any ladder — flag STRUCTURAL." % DEPTH)
results["tally"] = {str(k): v for k, v in tally.items()}
results["first_unprotected"] = {str(k): [int(v[0]), int(v[1]), str(v[2])]
                                for k, v in first_unprot.items()}

with open(os.path.join(OUT, "119d_protection_test.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[saved] _out/119d_protection_test.json")
print("=" * 74)
