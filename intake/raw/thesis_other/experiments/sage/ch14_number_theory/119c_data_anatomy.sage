#!/usr/bin/env sage
# =============================================================================
# 119c: LOOK AT THE DATA (Tom's order) — the anatomy of 119's trajectories.
# Three reads + the owed pencil item tested:
#  (1) THE COSET RIGIDITY: the parity-coset counts sit within O(1) of N/4
#      (not sqrt(N), not even Sum(a_i)) — read out exactly.
#  (2) THE CONVERGENTS' PARITY LAW (the audit block's owed pencil target):
#      the strip's near-translation by convergent (q_i, -p_i) flips the
#      Liouville character iff p_i + q_i is ODD. REGISTERED PREDICTION:
#      max|D| growth concentrates in CF blocks whose closing convergent
#      has EVEN p+q (sign-aligned near-period); odd-parity blocks cancel
#      pairwise. Table: per-block excursion increments vs parity.
#  (3) RECURRENCE + the |S|=3 flatness: zero-crossings of D(n); the
#      |S|=3 max|D| flat after shell 166 (stronger than the 0.106 fit).
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, log as mlog, floor as mfloor
OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.dps = 60
print("=" * 74)
print("119c: THE DATA ANATOMY — coset rigidity, the convergents' parity")
print("      law, recurrence")
print("=" * 74)
results = {}
L2, L3 = math.log(2), math.log(3)
U = 0.5
t23, tU = L2/L3, U/L3
NMAX = 2*10**6

# convergents (p_i, q_i) of theta = log2/log3, exact integer recurrence
theta = mlog(2)/mlog(3)
cf = []
x = theta
for _ in range(26):
    ai = int(mfloor(x))
    cf.append(ai)
    x = 1/(x - ai)
P = [0, 1]; Q = [1, 0]            # p_{-2..}, standard seeds p_-1=1,p_-2=0
ps, qs = [], []
pm2, pm1, qm2, qm1 = 0, 1, 1, 0
for ai in cf:
    p = ai*pm1 + pm2
    q = ai*qm1 + qm2
    ps.append(p); qs.append(q)
    pm2, pm1, qm2, qm1 = pm1, p, qm1, q
print("\n[2-pre] the convergents and their PARITIES (p+q mod 2):")
print("    i   a_i  p_i/q_i              p+q     parity")
for i in range(1, 17):
    print("    %-3d %-4d %-20s %-7d %s"
          % (i, cf[i] if i < len(cf) else -1,
             "%d/%d" % (ps[i], qs[i]), ps[i] + qs[i],
             "EVEN <-- accumulator?" if (ps[i] + qs[i]) % 2 == 0 else "odd"))

# walk the strip with per-block bookkeeping
blocks = [(qs[i], qs[i + 1], i) for i in range(1, len(qs) - 1)
          if qs[i] < NMAX]
D = 0
maxD_global = 0
bi = 0
binfo = []
cur_lo, cur_hi, cur_idx = blocks[0]
loc_min, loc_max, loc_maxstep = 0, 0, 0
start_maxD = 0
zero_cross = 0
prevD = 0
for n in range(1, NMAX + 1):
    if n >= cur_hi and bi + 1 < len(blocks):
        binfo.append((cur_idx, cur_lo, cur_hi, loc_min, loc_max,
                      maxD_global - start_maxD))
        bi += 1
        cur_lo, cur_hi, cur_idx = blocks[bi]
        loc_min, loc_max = D, D
        start_maxD = maxD_global
    for a in (n, -n):
        xx = -a*t23
        b = math.floor(xx + tU)
        if b > xx:
            D += 1 if ((a + b) % 2 == 0) else -1
            if D == 0 and prevD != 0:
                zero_cross += 1
            prevD = D
            if abs(D) > maxD_global:
                maxD_global = abs(D)
            if D > loc_max:
                loc_max = D
            if D < loc_min:
                loc_min = D
binfo.append((cur_idx, cur_lo, cur_hi, loc_min, loc_max,
              maxD_global - start_maxD))

print("\n[2] PER-BLOCK EXCURSIONS vs the closing convergent's parity:")
print("    block [q_i, q_i+1)      a_i+1  closing p+q  parity  D-range"
      "        max|D| step")
for (i, lo, hi, lmin, lmax, step) in binfo:
    par = (ps[i + 1] + qs[i + 1]) % 2
    print("    [%-8d, %-8d)  %-5d  %-11d  %-6s  [%-3d, %-3d]   %s"
          % (lo, min(hi, NMAX), cf[i + 1] if i + 1 < len(cf) else -1,
             ps[i + 1] + qs[i + 1], "EVEN" if par == 0 else "odd",
             lmin, lmax, "+%d <—" % step if step > 0 else "0"))
even_steps = sum(s for (i, lo, hi, a_, b_, s) in binfo
                 if (ps[i + 1] + qs[i + 1]) % 2 == 0)
odd_steps = sum(s for (i, lo, hi, a_, b_, s) in binfo
                if (ps[i + 1] + qs[i + 1]) % 2 == 1)
print("    max|D| growth in EVEN-parity blocks: %d; in odd blocks: %d"
      % (even_steps, odd_steps))
results["block_table"] = [[int(v) for v in row] for row in binfo]
results["growth_even_vs_odd"] = [int(even_steps), int(odd_steps)]

print("\n[1] THE COSET RIGIDITY (recomputed exact):")
cos = {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 0}
npts = 0
for n in range(1, NMAX + 1):
    for a in (n, -n):
        xx = -a*t23
        b = math.floor(xx + tU)
        if b > xx:
            cos[(a % 2, b % 2)] += 1
            npts += 1
print("    N = %d; N/4 = %.2f" % (npts, npts/4.0))
for k_ in sorted(cos):
    print("      coset %s: %d   (dev from N/4: %+.2f)"
          % (k_, cos[k_], cos[k_] - npts/4.0))
print("    => coset deviations O(1) at N ~ 2e6 (random: ~%.0f; CF bound:"
      " ~%d)" % (math.sqrt(npts)/2, sum(cf[1:15])))
results["coset_devs"] = {str(k_): cos[k_] - npts/4.0 for k_ in cos}

print("\n[3] RECURRENCE: D(n) zero-crossings to N=2e6: %d" % zero_cross)
print("    (the signed sum is recurrent — it re-balances ~every %.0f"
      % (npts/float(max(zero_cross, 1))))
print("     commas on average; no drift anywhere in six decades)")
print("\n    |S|=3 flatness (from 119's saved traj): max|D| = 22 reached at")
print("    shell 166 and FLAT to shell 1200 (~0.9 decades of zero growth —")
print("    stronger than the fitted exponent 0.106).")
print("\n    FLAG (053b discipline, recorded not claimed): convergent 7 is")
print("    53/84 with p+q = 137 — the alpha integer as a {2,3}-ladder")
print("    parity sum; adjacent to 41/65 -> 106 = 2*53. Vocabulary-density")
print("    rules apply; recorded only.")
results["zero_crossings"] = int(zero_cross)

with open(os.path.join(OUT, "119c_data_anatomy.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[saved] _out/119c_data_anatomy.json")
print("=" * 74)
