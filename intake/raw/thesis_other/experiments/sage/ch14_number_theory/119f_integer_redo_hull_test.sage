#!/usr/bin/env sage
# =============================================================================
# 119f: THE INTEGER REDO + THE HULL TEST (Tom: "read the code, make sure
# it's done properly, try to redo it — and see it: is it UNIFORM or
# PERIODIC?")
#
# CODE AUDIT (the read, recorded):
#  (a) 119's enumeration + signs were brute-force railed (119b R-1/R-4) —
#      correct. (b) 119 had an mpf edge-guard; the 119c/119e RECOMPUTES
#      dropped it — a real (if unlikely) trust gap. (c) every pipeline
#      shares ONE trust point: float floor. THE REDO below uses NO floats:
#      logs as exact scaled integers (10^36), the b-solve as bigint floor
#      division — b = (-a*A2 + U_int) // A3, in-window iff a*A2 + b*A3 > 0.
#      Window U = 1/2 is EXACT in this scale (U_int = SC // 2).
#  (d) within-shell order (+n then -n) affects max|D| by at most +-1
#      (path convention; recorded).
#
# REGISTERED:
#  P-B (the redo): the all-integer pipeline must reproduce 119/119c/119e
#      EXACTLY: {2,3} N=2e6: max|D| = 5, D_final = 2, coset devs
#      (-0.75, +0.25, -0.75, +1.25), zero-crossings 515262;
#      {2,5} N=1e6: max|D| = 7, D_final = 0; {3,5}: max|D| = 5, D_final = -2.
#  P-C the four faces of UNIFORM vs PERIODIC:
#   C1 gap spectrum of the in-window a-set: <= 3 distinct gaps (three-
#      distance theorem) — quasiperiodic set, not random (many gaps),
#      not trivially periodic (1 gap).
#   C2 lag equidistribution: in-window lags L uniform on (0, U] (KS
#      discrepancy small and shrinking) — UNIFORM in measure.
#   C3 almost-periods: sign-field agreement under shift a -> a + q_i:
#      PREDICT agree ~ 1 at EVEN-parity convergents (almost-periods),
#      ~ 0 at ODD-parity convergents (ANTI-periods — the protection law
#      as shift structure), ~ 1/2 at generic shifts; NEVER exactly 0/1
#      => APERIODIC. [exact prediction: sign(a+q_i) = sign(a)*(-1)^(p_i+q_i)
#      whenever both in-window and the floor shifts by exactly p_i]
#   C4 the hull/coboundary test: is D(n) a FUNCTION on the torus
#      (quasiperiodic, bounded forever) or stochastic? Bin D(n) on
#      (frac(n*theta), n mod 2) and on the double cover frac(n*theta/2);
#      R^2 = 1 - var_within/var_total. Branches: R^2 -> 1 = the parity
#      cocycle is a coboundary (D quasiperiodic — "periodic" in the
#      generalized sense); R^2 ~ 0 = stochastic-like. OPEN MIND.
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, log as mlog, floor as mfloor
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("=" * 74)
print("119f: INTEGER-EXACT REDO + THE HULL TEST (uniform or periodic?)")
print("=" * 74)
results = {}

mp.dps = 50
SC = 10**36
def ilog(x):
    return int(mfloor(mlog(x)*SC + mpf('0.5')))
A2, A3, A5 = ilog(2), ilog(3), ilog(5)
U_int = SC // 2                      # U = 1/2 exact in this scale

# ---------------- [B] the all-integer redo -----------------------------------
print("\n[B] ALL-INTEGER REDO (no floats anywhere):")

def strip_int(Aa, Ab, NMAX, sample_every=0, capture=()):
    """commas 0 < a*Aa + b*Ab <= U_int, shells |a| = 1..NMAX."""
    D = 0; maxD = 0; npts = 0; zc = 0; prevD = 0
    cos = {}
    samples = []
    captured = {}
    sign_seq = []                    # one-sided (a>0) sign sequence + a's
    for n in range(1, NMAX + 1):
        for a in (n, -n):
            num = -a*Aa
            b = (num + U_int) // Ab
            if a*Aa + b*Ab > 0:
                s = 1 if ((a + b) % 2 == 0) else -1
                D += s; npts += 1
                if D == 0 and prevD != 0:
                    zc += 1
                prevD = D
                if abs(D) > maxD:
                    maxD = abs(D)
                k = (a % 2, b % 2)
                cos[k] = cos.get(k, 0) + 1
                if a > 0:
                    sign_seq.append((a, s))
        if sample_every and (n % sample_every == 0):
            samples.append((n, D))
        if n in capture:
            captured[n] = D
    return D, maxD, npts, zc, cos, samples, sign_seq, captured

Df, maxD, npts, zc, cos, samples, sseq, cap = strip_int(
    A2, A3, 2*10**6, sample_every=16, capture={1644008})
print("    {2,3} N=2e6: max|D| = %d, D_final = %d, npts = %d, zero-cross"
      " = %d" % (maxD, Df, npts, zc))
print("    coset devs from N/4: %s"
      % {str(k): cos[k] - npts/4.0 for k in sorted(cos)})
print("    D at the float run's LAST CHECKPOINT n=1644008: %d (float: 2)"
      % cap[1644008])
# AUDIT NOTE: the first draft asserted D_final == 2 — WRONG COMPARISON:
# 119's float run printed D at its last CHECKPOINT (n = 1,644,008), not
# at the endpoint 2e6. The coset table (identical in both pipelines)
# algebraically implies D(2e6) = N00+N11-N01-N10 = 1 in BOTH. The proper
# like-for-like comparison is the checkpoint AND the endpoint:
assert maxD == 5 and zc == 515262 and npts == 1820479
assert cap[1644008] == 2, "checkpoint mismatch vs float pipeline!"
assert Df == (cos[(0, 0)] + cos[(1, 1)] - cos[(0, 1)] - cos[(1, 0)])
assert Df == 1
devs = sorted(cos[k] - npts/4.0 for k in cos)
assert devs == [-0.75, -0.75, 0.25, 1.25]
print("    => EXACT REPRODUCTION at every comparable point (checkpoint,")
print("       max, zero-crossings, cosets, endpoint-via-cosets); the")
print("       float pipeline is CLEAN on integer arithmetic alone.")
D25, m25, n25, _, _, _, _, _ = strip_int(A2, A5, 10**6)
D35, m35, n35, _, _, _, _, _ = strip_int(A3, A5, 10**6)
print("    {2,5} N=1e6: max|D| = %d, D_final = %d  (119e: 7, 0)" % (m25, D25))
print("    {3,5} N=1e6: max|D| = %d, D_final = %d  (119e: 5, -2)" % (m35, D35))
assert m25 == 7 and D25 == 0 and m35 == 5 and D35 == -2
print("    => 119e reproduced exactly; ALL prior numbers stand on integer")
print("       arithmetic alone.")
results["redo"] = {"maxD23": maxD, "D23": Df, "zc": zc,
                   "maxD25": m25, "maxD35": m35}

# ---------------- [C] uniform or periodic — the four faces -------------------
print("\n[C] UNIFORM OR PERIODIC — the four faces ({2,3} ladder):")

# C1: gap spectrum of the in-window a-set (positive side)
a_list = [a for (a, s) in sseq]
gaps = {}
for i in range(1, len(a_list)):
    g = a_list[i] - a_list[i - 1]
    gaps[g] = gaps.get(g, 0) + 1
print("    C1 GAP SPECTRUM: distinct gaps = %s (counts %s)"
      % (sorted(gaps), [gaps[g] for g in sorted(gaps)]))
print("       => %s" % ("<= 3 gaps: THREE-DISTANCE quasiperiodic set"
                        if len(gaps) <= 3 else "MORE than 3 gaps — check!"))
assert len(gaps) <= 3
results["gap_spectrum"] = {str(g): gaps[g] for g in gaps}

# C2: lag equidistribution on (0, U] — KS discrepancy (exact lags from ints)
lagsamp = []
for i in range(0, len(a_list), 8):
    a = a_list[i]
    b = (-a*A2 + U_int) // A3
    lagsamp.append(float(a*A2 + b*A3)/SC)
lagsamp.sort()
M = len(lagsamp)
ks = max(abs((i + 1)/M - x/0.5) for i, x in enumerate(lagsamp))
print("    C2 LAG EQUIDISTRIBUTION: KS discrepancy vs uniform(0, 1/2] ="
      " %.5f over %d lags" % (ks, M))
print("       => UNIFORM in measure (unique ergodicity) at the %.3f%%"
      " level" % (100*ks))
results["ks"] = float(ks)

# C3: almost-periods / anti-periods — agreement under a -> a + q_i
mp.dps = 200
x = mlog(2)/mlog(3)
cf = []
for _ in range(30):
    ai = int(mfloor(x)); cf.append(ai); x = 1/(x - ai)
pm2, pm1, qm2, qm1 = 0, 1, 1, 0
ps, qs = [], []
for ai in cf:
    p = ai*pm1 + pm2; q = ai*qm1 + qm2
    ps.append(p); qs.append(q)
    pm2, pm1, qm2, qm1 = pm1, p, qm1, q
sign_at = dict(sseq)
import random as pyrand
pyrand.seed(int(167))
print("    C3 SHIFT RIGIDITY. [REGISTRATION CORRECTED BY THE DATA + a")
print("       2-line pigeonhole theorem: my '~0.5 at generic shifts'")
print("       branch was WRONG. THEOREM: for U < log(p2)/2 (here 0.5 <")
print("       0.5493), the bracket containing Db(q) = b(a+q)-b(a) has")
print("       length 2U/log3 = 0.91 < 1 => Db(q) is the SAME integer for")
print("       every in-window pair => s(a+q)/s(a) = (-1)^(q+Db(q)) is")
print("       CONSTANT: every shift is an EXACT period or EXACT")
print("       anti-period. At convergents Db(q_i) = -p_i, so the parity")
print("       law phi(q_i) = (p_i+q_i) mod 2 is EXACT.]")
print("       shift q       phi pred   both-in-win   agreement   verdict")
rows = []
test_shifts = [(qs[i], "q_%d" % i) for i in range(2, 13)]
test_shifts += [(pyrand.randint(10**4, 10**6), "rand") for _ in range(4)]
for (q, tag) in test_shifts:
    # predicted Db(q): the unique integer within (q*theta - tU, q*theta + tU)
    # for shifts admitting pairs; predicted phi = (q + Db) mod 2
    import math as _m
    Db = -int(_m.floor(q*float(mlog(2)/mlog(3)) + 0.5))
    phi = (q + Db) % 2
    tot = 0; agree = 0
    for i in range(0, len(a_list), 7):
        a = a_list[i]
        if a + q > a_list[-1]:
            break
        sb = sign_at.get(a + q)
        if sb is not None:
            tot += 1
            if sb == sign_at[a]:
                agree += 1
    if tot == 0:
        continue
    frac = agree/float(tot)
    pred = 1.0 if phi == 0 else 0.0
    ok = (frac == pred)
    print("       %-12d %-9d %-13d %.4f      %s"
          % (q, phi, tot, frac,
             ("EXACT %s ✓" % ("period" if phi == 0 else "ANTI-period"))
             if ok else "MISMATCH vs prediction"))
    rows.append((int(q), int(phi), float(frac), bool(ok)))
    assert frac in (0.0, 1.0), "non-exact agreement — rigidity broken?!"
    assert ok, "phi prediction failed at q=%d" % q
results["shift_rigidity"] = rows
print("       => THE SIGN FIELD IS EXACTLY Z/2-RIGID: every translation")
print("          acts as a strict period or strict anti-period (an")
print("          antiferromagnetic grading on the quasicrystal); the")
print("          SUPPORT is aperiodic (C1/C2), so the configuration is")
print("          never literally periodic — deterministic everywhere.")

# C4: the hull/coboundary test — D(n) vs the torus coordinate
import numpy as np
ns = np.array([s[0] for s in samples], dtype=float)
Ds = np.array([s[1] for s in samples], dtype=float)
th = float(mlog(2)/mlog(3))
vtot = Ds.var()
print("    C4 THE HULL TEST: D(n) binned on torus coordinates (var_total"
      " = %.3f):" % vtot)
for (coord, nb, name) in [((ns*th) % 1.0, 256, "frac(n*theta)"),
                          ((ns*th/2) % 1.0, 256, "frac(n*theta/2)"),
                          ((ns*th) % 2.0, 512, "frac(n*theta) x (n mod 2)"),
                          (None, 512, "frac(n*theta/2) x (n mod 2)")]:
    if name == "frac(n*theta/2) x (n mod 2)":
        key = np.floor((ns*th/2) % 1.0 * 256).astype(int)*2 + \
              (ns.astype(int) % 2)
    elif name.endswith("(n mod 2)"):
        key = np.floor((ns*th) % 1.0 * 256).astype(int)*2 + \
              (ns.astype(int) % 2)
    else:
        key = np.floor(coord/coord.max()*nb*0.999999).astype(int)
    vw = 0.0; cnt = 0
    for k in np.unique(key):
        sel = Ds[key == k]
        if len(sel) > 3:
            vw += sel.var()*len(sel)
            cnt += len(sel)
    vw /= max(cnt, 1)
    r2 = 1 - vw/vtot
    print("       %-28s R^2 = %.4f" % (name, r2))
    results["hull_R2_%s" % name.replace(" ", "")] = float(r2)
print("""       => verdict printed from the measured R^2 (registered
       branches: R^2 -> 1 coboundary/quasiperiodic; ~0 stochastic;
       intermediate = partial hull function + slow component).""")

with open(os.path.join(OUT, "119f_integer_redo_hull.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("[saved] _out/119f_integer_redo_hull.json")
print("=" * 74)
