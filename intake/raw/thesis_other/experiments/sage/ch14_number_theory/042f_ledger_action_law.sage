#!/usr/bin/env sage
# =============================================================================
# 042f: THE LEDGER-ACTION LAW — a derivation candidate for the Kepler 3/2.
#
# CANDIDATE MECHANISM (posed before the run, falsifiable): the golden 2x2's
# soft eigenvalue decays at the TIME-SYMMETRIC FLIP RATE summed over the
# window's prime ledger:
#     ln S(lambda) = a - c * X_K(lambda),
#     X_K(lambda)  = SUM_{prime powers n <= lambda^2} Lambda_K(n) * n^{-1/4},
# where n^{-1/4} is the s = 1/2 symmetric split amplitude (receipt 033: the
# OPTIMAL split at every window; a_n b_n = n^{-1/2}, a = b = n^{-1/4}) and
# Lambda_K is the golden-field von Mangoldt (042's chK weights: split
# doubled, inert at even powers, 5 once). WHY THIS EXPLAINS 3/2: by PNT,
# SUM_{n<=x} Lambda(n) n^{-1/4} ~ (4/3) x^{3/4} = (4/3) lambda^{3/2} — the
# Kepler exponent IS the complement of the Bekenstein quarter (3/4 = 1-1/4,
# n^{-1/4} = n^{-1/sigma_1}). The 044 field-dependence would then live in
# the small-window ALPHABET structure (the partial sum's shape over each
# field's actual channels), not the universal asymptotic.
#
# TESTS (the data: 042e's nine-decade golden rows, identity-checked):
#  (1) regress ln S vs X_K (2 params a, c) head-to-head against the
#      lambda^{3/2} fit (3 params a, c, p) — FEWER parameters must win or
#      tie for the mechanism to stand;
#  (2) exponent scan: X_K^{(s)} with n^{-s}, s in [0.05, 0.50] — does the
#      data pick s = 1/4 (the symmetric flip) on its own?
#  (3) the residual structure: the partial-sum model predicts ln S has
#      STEPS exactly at the golden alphabet's channel entries (n = 4, 5,
#      9, 11, 16 = the windows where new flips enter) — the lambda^{3/2}
#      fit's U-shaped residual should straighten under X_K if the ledger
#      is the mechanism.
# =============================================================================
import numpy as np, json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
d = json.load(open(os.path.join(OUT, "042e_kepler_mechanism.json")))
rows = [(float(r[0]), float(r[1])) for r in d["rows"] if float(r[1]) > 1e-12]
lam2 = np.array([r[0] for r in rows])
lnS = np.log(np.array([r[1] for r in rows]))
lam = np.sqrt(lam2)
print("042f: THE LEDGER-ACTION LAW — %d golden windows, S spanning %.1e..%.1e\n"
      % (len(rows), np.exp(lnS[-1]), np.exp(lnS[0])))

def chK(p, m):
    if p == 5: return 1.0
    return 2.0 if (kronecker_symbol(p, 5) == 1 or m % 2 == 0) else 0.0

def ledger_action(x, s):
    """X_K^{(s)}(x) = SUM_{p^m <= x} chK(p,m) log(p) (p^m)^{-s}."""
    tot = 0.0
    for p in prime_range(2, int(x)+1):
        n = p; m = 1
        while n <= x:
            tot += chK(p, m)*float(np.log(p))*float(n)**(-s)
            n *= p; m += 1
    return tot

# the golden alphabet's channels in reach per window (for the record)
print("golden alphabet entries by window (channel n enters at lambda^2 = n):")
chans = []
for p in prime_range(2, 19):
    n = p; m = 1
    while n <= 18:
        if chK(p, m) > 0: chans.append(int(n))
        n *= p; m += 1
print("   ", sorted(chans), "\n")

# ---- (2) exponent scan ----
print("exponent scan: ln S = a - c * X_K^{(s)}   (2-parameter fit per s)")
print("    s    |    c      |    a      |   SSE")
best = None
for s in np.arange(0.05, 0.501, 0.025):
    X = np.array([ledger_action(l2*(1-1e-12), s) for l2 in lam2])
    A = np.vstack([np.ones_like(X), -X]).T
    coef, _, _, _ = np.linalg.lstsq(A, lnS, rcond=None)
    sse = float(np.sum((lnS - A@coef)**2))
    tag = ""
    if best is None or sse < best[0]:
        best = (sse, s, coef); tag = "  <-"
    print("  %5.3f  | %8.4f  | %8.4f  | %8.4f%s" % (s, coef[1], coef[0], sse, tag))
print("  best s = %.3f  (the symmetric-flip prediction: s = 1/4 = 0.250)" % best[1])

# ---- (1) head-to-head at s = 1/4 vs the Kepler fit ----
X14 = np.array([ledger_action(l2*(1-1e-12), 0.25) for l2 in lam2])
A14 = np.vstack([np.ones_like(X14), -X14]).T
c14, _, _, _ = np.linalg.lstsq(A14, lnS, rcond=None)
sse14 = float(np.sum((lnS - A14@c14)**2))
AK = np.vstack([np.ones_like(lam), -lam**1.5]).T
cK, _, _, _ = np.linalg.lstsq(AK, lnS, rcond=None)
sseK = float(np.sum((lnS - AK@cK)**2))
print("\nHEAD-TO-HEAD on the same 9 windows:")
print("  ledger action s=1/4 (2 params): a=%.4f  c=%.4f   SSE=%.4f"
      % (c14[0], c14[1], sse14))
print("  Kepler lambda^{3/2} (2 params): a=%.4f  c=%.4f   SSE=%.4f"
      % (cK[0], cK[1], sseK))
print("  [PNT check: X^{(1/4)}(x)/(4/3 x^{3/4}) at x=18: %.4f -> the two models"
      % (ledger_action(18.0, 0.25)/((4.0/3.0)*18.0**0.75)))
print("   converge asymptotically; the small-window ALPHABET is what differs]")

# ---- (3) residuals per window ----
print("\nresiduals (model - data) per window:")
print("  lam^2 | ledger s=1/4 | Kepler 3/2 | X_K^{(1/4)}")
rl = A14@c14 - lnS; rk = AK@cK - lnS
for i in range(len(lam2)):
    print("  %5.1f |   %+7.4f    |  %+7.4f   | %7.4f"
          % (lam2[i], rl[i], rk[i], X14[i]))

json.dump({"lam2": [float(v) for v in lam2], "lnS": [float(v) for v in lnS],
           "X14": [float(v) for v in X14],
           "fit_ledger": [float(v) for v in c14] + [sse14],
           "fit_kepler": [float(v) for v in cK] + [sseK],
           "best_s": float(best[1])},
          open(os.path.join(OUT, "042f_ledger_action_law.json"), "w"))
print("""
READING: if s = 1/4 wins the scan and the ledger fit beats/ties Kepler at
equal parameters with straighter residuals, the "Kepler law" DERIVES as
the Born cost of the window's full ledger at the time-symmetric flip
amplitude n^{-1/4} = n^{-1/sigma_1} — the 3/2 exponent is PNT's x^{1-1/4},
the complement of the Bekenstein quarter, and the 044 field-dependence is
the small-window alphabet shape. If s drifts or the fit loses, the
candidate dies here and the extremal-problem route resumes.""")
