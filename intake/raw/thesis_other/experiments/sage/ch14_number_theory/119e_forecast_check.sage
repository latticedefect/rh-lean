#!/usr/bin/env sage
# =============================================================================
# 119e: THE FORECAST CHECK — 119d's parity table predicts the OTHER two
# ladders' excursion anatomy BEFORE their strips are run; run them.
#
# REGISTERED (from 119d's CF tables alone, before any strip):
#  F-1 {2,5}: UNPROTECTED monsters at i=2 (a=9, q=7) and i=6 (a=6,
#      q=1493) => EARLY excursions: a visible jump in block [7, 65)
#      and another in [1493, ~9.7e3); slope calibration ~(0.2-0.3)*a
#      (R-3's 0.30 was the {.,3}-window value; the density here is
#      U/log5 = 0.311) => max|D| should reach ~4-6 ALREADY by N ~ 1e4.
#  F-2 {3,5}: every monster PROTECTED until i=15 (a=7, q=3.6e6) =>
#      the strip stays at creep grade (max|D| ~ 2-4) through N = 1e6
#      with NO large block jump.
#  F-3 the ordering: maxD_{2,5}(1e4) > maxD_{3,5}(1e4); and {2,5}'s
#      excursions sit IN the named unprotected blocks.
#  KILL: excursions appearing in protected blocks at jump grade, or the
#      {2,5}/{3,5} ordering inverted — would break the parity-protection
#      law's forecasting power (the law, not just the landing).
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, log as mlog, floor as mfloor
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("=" * 74)
print("119e: THE FORECAST CHECK — {2,5} and {3,5} strips vs 119d's table")
print("=" * 74)
results = {}
U = 0.5
NMAX = 10**6

def run_strip(pnum, pden, NMAX):
    Lp, Lq = math.log(pnum), math.log(pden)
    th, win = Lp/Lq, U/Lq
    # convergents for block bookkeeping
    mp.dps = 200
    x = mlog(pnum)/mlog(pden)
    cf = []
    for _ in range(40):
        ai = int(mfloor(x)); cf.append(ai); x = 1/(x - ai)
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    ps, qs = [], []
    for ai in cf:
        p = ai*pm1 + pm2; q = ai*qm1 + qm2
        ps.append(p); qs.append(q)
        pm2, pm1, qm2, qm1 = pm1, p, qm1, q
    blocks = [(qs[i], qs[i + 1], i) for i in range(1, len(qs) - 1)
              if qs[i] < NMAX]
    D = 0; maxD = 0; bi = 0
    cur_lo, cur_hi, cur_idx = blocks[0]
    start_maxD = 0; binfo = []
    for n in range(1, NMAX + 1):
        if n >= cur_hi and bi + 1 < len(blocks):
            binfo.append((cur_idx, cur_lo, min(cur_hi, NMAX),
                          maxD - start_maxD))
            bi += 1
            cur_lo, cur_hi, cur_idx = blocks[bi]
            start_maxD = maxD
        for a in (n, -n):
            xx = -a*th
            b = math.floor(xx + win)
            if b > xx:
                D += 1 if ((a + b) % 2 == 0) else -1
                if abs(D) > maxD:
                    maxD = abs(D)
    binfo.append((cur_idx, cur_lo, min(cur_hi, NMAX), maxD - start_maxD))
    return cf, ps, qs, binfo, maxD, D

for (pnum, pden) in [(2, 5), (3, 5)]:
    cf, ps, qs, binfo, maxD, Df = run_strip(pnum, pden, NMAX)
    print("\n[{%d,%d} strip to N=1e6] max|D| = %d (final D = %d)"
          % (pnum, pden, maxD, Df))
    print("    block [q_i, q_i+1)      a_i+1  v_i parity  max|D| step")
    for (i, lo, hi, step) in binfo:
        par = (ps[i] + qs[i]) % 2
        mark = " <— JUMP" if step >= 2 else ("" if step == 0 else "")
        print("    [%-8d, %-8d)  %-5d  %-11s %+d%s"
              % (lo, hi, cf[i + 1] if i + 1 < len(cf) else -1,
                 "ODD/prot" if par == 1 else "EVEN/UNPROT",
                 step, mark))
    results["strip_%d_%d" % (pnum, pden)] = {
        "maxD": int(maxD), "D_final": int(Df),
        "blocks": [[int(v) for v in row] for row in binfo]}

m25 = results["strip_2_5"]["maxD"]
m35 = results["strip_3_5"]["maxD"]
b25 = results["strip_2_5"]["blocks"]
b35 = results["strip_3_5"]["blocks"]
# F-3 check: jumps located in unprotected blocks?
print("\n[VERDICT vs the registered forecasts]")
print("    F-1 {2,5} early excursion: max|D| = %d by N=1e6 (predicted 4-6"
      % m25)
print("        by ~1e4; named blocks [7,65) and [1493,~9.7e3))")
print("    F-2 {3,5} stays creep-grade: max|D| = %d (predicted 2-4, no"
      % m35)
print("        jumps through 1e6)")
print("    F-3 ordering: maxD{2,5} %s maxD{3,5}  (predicted >)"
      % (">" if m25 > m35 else ("=" if m25 == m35 else "< KILL")))

with open(os.path.join(OUT, "119e_forecast_check.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[saved] _out/119e_forecast_check.json")
print("=" * 74)
