# =============================================================================
# 27_down_quark_base_rate.sage
#
# The 167 down-quark result (rank 1 of 70, |dev| = 0.203%, "22.8x margin over
# the runner-up") needs a BASE RATE before it can carry weight. The 22.8x is a
# ratio to the runner-up: that measures the local SPACING of the mass values,
# not the significance of the hit.
#
# The honest question: given the empirical distribution of |Z(t_d)|*m_e across
# the swept primes, how surprising is it that the nearest value to 4.67 MeV
# lands within 0.203%?
#
#   S1  the local spacing of mass values around the target
#   S2  the hit expressed in units of that spacing
#   S3  a permutation/uniform null: P(nearest of n values within this distance)
#   S4  control targets: sweep fake targets across the range and ask how often
#       SOME prime lands within 0.203% -- the honest false-positive rate
#
# DATE: 2026-09-04
# =============================================================================

from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath("__file__")), "_out")
RES = {}
RR200 = RealField(200)
CC200 = ComplexField(200)
M_E = RR200("0.51099895069")
TARGET = RR200("4.67")
HIT_PCT = RR200("0.203")

def dLs(pp, q1, q2):
    B1 = matrix(ZZ, BrandtModule(pp).hecke_matrix(q1))
    B2 = matrix(ZZ, BrandtModule(pp).hecke_matrix(q2))
    D = (q2 - q1) * identity_matrix(ZZ, B1.nrows()) - (B2 - B1)
    return sorted([CC200(r).real() for r, m in D.charpoly().roots(CC200) for _ in range(m)])

t_d = CC200(RR200(1) / 6, RR200(pi) / 13)

print("=" * 78)
print(" BASE RATE FOR THE 167 DOWN-QUARK HIT")
print("=" * 78)

masses = {}
for pp in prime_range(20, 400):
    if pp in (2, 3, 5):
        continue
    try:
        mus = dLs(pp, 3, 5)
    except Exception:
        continue
    masses[int(pp)] = abs(sum(exp(-t_d * CC200(m)) for m in mus)) * M_E

vals = sorted(masses.values())
n = len(vals)
print("\n  %d primes swept; mass range [%.4f, %.4f] MeV"
      % (n, float(min(vals)), float(max(vals))))

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" S1  LOCAL SPACING AROUND THE TARGET")
print("-" * 78)
near = sorted(masses.items(), key=lambda kv: abs(kv[1] - TARGET))[:8]
print("  %-7s %-14s %-14s" % ("p", "mass MeV", "|dev| %"))
for pp, m in near:
    star = "   *** 167 ***" if pp == 167 else ""
    print("  %-7d %-14.4f %-14.3f%s" % (pp, float(m), float(abs(100*(m-TARGET)/TARGET)), star))

below = [v for v in vals if v < TARGET]
above = [v for v in vals if v >= TARGET]
lo = max(below) if below else None
hi = min(above) if above else None
print("\n  bracketing values: %.4f  <  target %.2f  <  %.4f" % (float(lo), float(TARGET), float(hi)))
print("  bracket width      = %.4f MeV" % float(hi - lo))
d167 = abs(masses[167] - TARGET)
print("  167's distance     = %.6f MeV  (%.3f%%)" % (float(d167), float(100*d167/TARGET)))
print("  distance / bracket = %.4f" % float(d167 / (hi - lo)))
RES["S1_bracket_width"] = float(hi - lo)
RES["S1_d167"] = float(d167)
RES["S1_ratio"] = float(d167 / (hi - lo))

# median local spacing in a window around the target
win = [v for v in vals if abs(v - TARGET) < 1]
win_sorted = sorted(win)
gaps = [win_sorted[i+1] - win_sorted[i] for i in range(len(win_sorted)-1)]
med_gap = sorted(gaps)[len(gaps)//2] if gaps else None
print("\n  values within +-1 MeV of target: %d;  median local gap = %.4f MeV"
      % (len(win), float(med_gap)))
print("  167's distance in units of the median local gap: %.4f" % float(d167 / med_gap))
RES["S1_median_gap"] = float(med_gap)
RES["S1_d167_over_gap"] = float(d167 / med_gap)

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" S2 / S3  HOW SURPRISING IS THAT?  (uniform null on the local window)")
print("-" * 78)
print("  If the k values near the target were placed uniformly in the window,")
print("  P(nearest lands within d) ~ 1 - (1 - 2d/W)^k  for window width W.")
W = RR200(2)                # +-1 MeV
k = len(win)
pnull = 1 - (1 - 2*d167/W)**k
print("    W = %.1f MeV, k = %d, d = %.6f MeV" % (float(W), k, float(d167)))
print("    P(some value within d of the target) = %.4f   (~ 1 in %.1f)"
      % (float(pnull), float(1/pnull)))
RES["S2_p_uniform_null"] = float(pnull)
RES["S2_one_in"] = float(1/pnull)

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" S4  CONTROL TARGETS — the honest false-positive rate")
print("-" * 78)
print("  sweep fake targets across the observed mass range; for each, ask")
print("  whether SOME swept prime lands within 0.203%. If that happens often,")
print("  the 167 hit is not evidence.")
lo_t, hi_t = RR200("3.0"), RR200("8.0")
ntest = 500
hits = 0
hit_targets = []
for i in range(ntest):
    T = lo_t + (hi_t - lo_t) * RR200(i) / RR200(ntest - 1)
    best = min(abs(100*(v - T)/T) for v in vals)
    if best <= HIT_PCT:
        hits += 1
        hit_targets.append(float(T))
print("  fake targets tested in [%.1f, %.1f] MeV : %d" % (float(lo_t), float(hi_t), ntest))
print("  fake targets with SOME prime within 0.203%%: %d  (%.1f%%)"
      % (hits, 100.0*hits/ntest))
print("  => a randomly chosen target in this range is matched to 0.203%% by")
print("     some prime about %.1f%% of the time." % (100.0*hits/ntest))
RES["S4_control_hit_rate"] = 100.0*hits/ntest

# and the sharper control: does 167 SPECIFICALLY win for fake targets?
win167 = 0
for i in range(ntest):
    T = lo_t + (hi_t - lo_t) * RR200(i) / RR200(ntest - 1)
    argmin_p = min(masses.items(), key=lambda kv: abs(kv[1] - T))[0]
    if argmin_p == 167:
        win167 += 1
print("\n  fake targets for which 167 is the ARGMIN: %d of %d (%.1f%%)"
      % (win167, ntest, 100.0*win167/ntest))
print("  (167 owns whatever share of the target axis its own mass value sits in;")
print("   winning is only informative if the hit is tight relative to that share.)")
RES["S4_167_argmin_share"] = 100.0*win167/ntest

# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print(" VERDICT")
print("=" * 78)
print("  167's |dev| = 0.203%% is %.3f of the median local gap and %.4f of the"
      % (float(d167/med_gap), float(d167/(hi-lo))))
print("  bracket width. Uniform null: ~1 in %.1f." % float(1/pnull))
print("  Control false-positive rate at the same tolerance: %.1f%%." % (100.0*hits/ntest))
if pnull < 0.05 and 100.0*hits/ntest < 10:
    print("  -> the hit is a genuine outlier at this sweep size.")
elif pnull < 0.2:
    print("  -> SUGGESTIVE, not decisive. Report with the base rate attached;")
    print("     do NOT quote the 22.8x runner-up ratio as a significance.")
else:
    print("  -> NOT significant. The 22.8x margin is a spacing artefact.")

if not os.path.isdir(OUT):
    os.makedirs(OUT)
with open(os.path.join(OUT, "27_down_quark_base_rate.json"), "w") as f:
    json.dump(RES, f, indent=2, sort_keys=True, default=float)
print("\n saved: _out/27_down_quark_base_rate.json")
print("=" * 78)
