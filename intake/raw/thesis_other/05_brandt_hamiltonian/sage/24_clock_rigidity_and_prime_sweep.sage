# =============================================================================
# 24_clock_rigidity_and_prime_sweep.sage
#
# Two completions of script 23.
#
# C1  CLOCK RIGIDITY.  Script 23 B2 tested ONE rescale (t -> t log q2) and it
#     failed. That is not enough to conclude "the clocks are different".
#     Here: scan the whole one-parameter family t -> c*t for c in (0, 3] and
#     find every c for which all three light quarks stay within tol of PDG.
#     If the admissible window is tight around c = 1 and excludes
#     c = log 2, log 3, log 5, the Ch7 clock is rigid and Ch7's Re(t)=1/2
#     is provably not the Ihara Re(s)=1/2.
#
# C2  FULL PRIME SWEEP for §7.7.1i.  Script 23 B3 printed only |dev| <= 12%.
#     Here: the whole distribution, the global argmin, the rank of 167, and
#     the same test for the up and strange quarks (does 167 win for those too,
#     or only for the down?).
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
phi = (1 + sqrt(RR200(5))) / 2

_cache = {}
def dL_spectrum(pp, q1, q2):
    key = (pp, q1, q2)
    if key in _cache:
        return _cache[key]
    B1 = matrix(ZZ, BrandtModule(pp).hecke_matrix(q1))
    B2 = matrix(ZZ, BrandtModule(pp).hecke_matrix(q2))
    D = (q2 - q1) * identity_matrix(ZZ, B1.nrows()) - (B2 - B1)
    ls = sorted([CC200(r).real() for r, m in D.charpoly().roots(CC200) for _ in range(m)])
    _cache[key] = ls
    return ls

def Zt(mus, t):
    return sum(exp(-CC200(t) * CC200(m)) for m in mus)

CASES = [
    ("up",      2, 3, CC200(0, RR200(pi) / 6),             RR200("2.16")),
    ("down",    3, 5, CC200(RR200(1) / 6, RR200(pi) / 13), RR200("4.67")),
    ("strange", 3, 5, CC200(2 * log(phi), 0),              RR200("93.4")),
]

# ---------------------------------------------------------------------------
print("=" * 76)
print(" C1  CLOCK RIGIDITY — scan t -> c*t over the whole family")
print("=" * 76)

spec = {(q1, q2): dL_spectrum(167, q1, q2) for _, q1, q2, _, _ in CASES}

def worst_dev(c):
    w = RR200(0)
    for name, q1, q2, t, pdg in CASES:
        m = abs(Zt(spec[(q1, q2)], c * t)) * M_E
        w = max(w, abs(100 * (m - pdg) / pdg))
    return w

print("\n  worst |dev| across the three light quarks, as a function of c:")
print("  %-10s %-14s %-40s" % ("c", "worst dev %", "note"))
marks = {
    RR200(1): "Ch7's own clock",
    RR200(log(2)): "log 2  (Ihara t at q=2)",
    RR200(log(3)): "log 3  (Ihara t at q=3)",
    RR200(log(5)): "log 5  (Ihara t at q=5)",
    1 / RR200(log(2)): "1/log 2",
    1 / RR200(log(5)): "1/log 5",
}
grid = [RR200(x) / 200 for x in range(20, 601, 4)]
for c in sorted(set(grid) | set(marks.keys())):
    wd = worst_dev(c)
    note = marks.get(c, "")
    if note or wd < 25:
        print("  %-10.6f %-14.3f %-40s" % (float(c), float(wd), note))

print("\n  admissible windows (worst dev <= tol), scanned on a fine grid:")
fine = [RR200(x) / 2000 for x in range(200, 6001)]
for tol in [RR200(3), RR200(5), RR200(10)]:
    good = [c for c in fine if worst_dev(c) <= tol]
    if good:
        print("    tol %4.1f%%  ->  c in [%.4f, %.4f]   (width %.4f)"
              % (float(tol), float(min(good)), float(max(good)),
                 float(max(good) - min(good))))
        RES["C1_window_tol_%d" % int(tol)] = [float(min(good)), float(max(good))]
    else:
        print("    tol %4.1f%%  ->  EMPTY" % float(tol))
        RES["C1_window_tol_%d" % int(tol)] = None

print("\n  verdict inputs:")
for c, lab in sorted(marks.items()):
    print("    c = %-10.6f (%-24s) worst dev = %8.2f%%" % (float(c), lab, float(worst_dev(c))))
RES["C1_worst_dev_at_1"] = float(worst_dev(RR200(1)))
RES["C1_worst_dev_at_log2"] = float(worst_dev(RR200(log(2))))
RES["C1_worst_dev_at_log5"] = float(worst_dev(RR200(log(5))))

# ---------------------------------------------------------------------------
print("\n" + "=" * 76)
print(" C2  FULL PRIME SWEEP — is 167 singled out, and for which quarks?")
print("=" * 76)

sweep_primes = [pp for pp in prime_range(20, 400) if pp not in (2, 3, 5)]

for name, q1, q2, t, pdg in CASES:
    print("\n" + "-" * 76)
    print("  %s quark   transition %d->%d   target %.2f MeV" % (name.upper(), q1, q2, float(pdg)))
    print("-" * 76)
    rows = []
    for pp in sweep_primes:
        try:
            mus = dL_spectrum(pp, q1, q2)
        except Exception:
            continue
        m = abs(Zt(mus, t)) * M_E
        rows.append((int(pp), len(mus), float(m), float(abs(100 * (m - pdg) / pdg))))
    rows_sorted = sorted(rows, key=lambda r: r[3])
    n = len(rows)
    rank167 = [i for i, r in enumerate(rows_sorted) if r[0] == 167]
    rank167 = rank167[0] + 1 if rank167 else None
    print("  primes swept: %d    best 8 by |dev|:" % n)
    print("    %-7s %-6s %-14s %-10s" % ("p", "H(p)", "mass MeV", "|dev|%"))
    for r in rows_sorted[:8]:
        star = "   *** 167 ***" if r[0] == 167 else ""
        print("    %-7d %-6d %-14.4f %-10.3f%s" % (r[0], r[1], r[2], r[3], star))
    within2 = [r[0] for r in rows if r[3] <= 2.0]
    within5 = [r[0] for r in rows if r[3] <= 5.0]
    print("  167 rank by |dev|: %s of %d" % (rank167, n))
    print("  within 2%%: %s" % within2)
    print("  within 5%%: %s" % within5)
    RES["C2_%s_rank167" % name] = rank167
    RES["C2_%s_n" % name] = n
    RES["C2_%s_within2" % name] = within2
    RES["C2_%s_within5" % name] = within5

# ---------------------------------------------------------------------------
if not os.path.isdir(OUT):
    os.makedirs(OUT)
with open(os.path.join(OUT, "24_clock_rigidity_and_prime_sweep.json"), "w") as f:
    json.dump(RES, f, indent=2, sort_keys=True, default=float)
print("\n" + "=" * 76)
print(" saved: _out/24_clock_rigidity_and_prime_sweep.json")
print("=" * 76)
