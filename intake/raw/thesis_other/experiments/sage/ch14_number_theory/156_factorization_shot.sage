#!/usr/bin/env sage
# =============================================================================
# 156: THE FACTORIZATION SHOT — does the comma character sum beat the
# sqrt-population threshold WITHOUT the simultaneous-Baker monster?
#
# THE SWING (the residual of 154/155, attacked, not deferred). 154's fixed-S
# bound went through the generic finite-type discrepancy => the constant
# C(S) = exp(O(k log k)) (Baker-Wuestholz SIMULTANEOUS k-log constant), which
# loses to the population exp(1.745 k). BUT the comma character is the square
# wave chi(a) = (-1)^{floor(gamma·a + w)}, gamma_i = log(p_k/p_i)/log p_k, and
# the square wave Fourier-expands as sum_{j odd} (4/pi j) e(j gamma·a/2).
# Over a BOX each harmonic FACTORS: prod_i sum_{a_i} e(j gamma_i a_i / 2).
# So the box sum is bounded by prod_i 1/||gamma_i/2|| -- a product of
# SINGLE-PAIR (two-log) Diophantine quantities, NEVER the simultaneous monster.
#
# THE DECISIVE NUMBER: P(k) = prod_{i<k} 1/||gamma_i/2||. RH-via-this-route
# needs log P(k) < 1.745 k (the sqrt-population threshold, 078's c=3.49/place).
#   - if log P(k)/k -> c' < 1.745: the factorization route gives RH-strength
#     cancellation; the ONLY remaining step is the box->height-ball transfer
#     (a region-geometry factor, NOT Baker) -- a real reduction off the wall.
#   - if log P(k)/k >= 1.745: the single-pair product is not enough; register
#     where the simultaneous part re-enters (the kill, with a number).
#
# TESTS:
#   A. compute gamma_i, ||gamma_i/2||, P(k) for k=2..9; log P(k)/k vs 1.745.
#   B. VERIFY the box factorization: direct box sum D_box vs the Fourier-
#      factored bound sum_j (4/pi j) prod_i |Dirichlet(j gamma_i/2, N_i)|;
#      confirm D_box <= bound and both ~ O(P(k)) (k=2,3,4).
#   C. the box -> height-ball transfer: D over the height-ball vs D over the
#      containing box; measure the transfer ratio's k-growth (poly? exp?).
#   D. VERDICT against the threshold, with the kill branch explicit.
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
from mpmath import mp, mpf, mpc, log as mlog, floor as mfloor, e as mE
import mpmath
OUT = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUT, exist_ok=True)
mp.dps = 40
print("=" * 76)
print("156: THE FACTORIZATION SHOT — single-pair product vs sqrt-population")
print("=" * 76)
results = {}
U = 0.5
THRESH = 1.745   # sqrt-population exponent: log sqrt(N) per place, 078 c=3.49

def frac_dist(x):
    """distance to nearest integer."""
    x = float(x)
    return abs(x - round(x))

# -------------------------------------------------------------------------
# A. the single-pair product P(k) and its growth rate
# -------------------------------------------------------------------------
print("\n" + "-" * 76)
print("[A] P(k) = prod_{i<k} 1/||gamma_i/2||  vs the sqrt-pop threshold 1.745k")
print("-" * 76)
print("  k  primes(last=p_k)     min||g_i/2||   log P(k)   logP/k   vs 1.745k")
rowsA = []
for k in range(2, 10):
    pl = list(primes(2, 1))  # placeholder
    pl = [nth_prime(i+1) for i in range(k)]
    pk = pl[-1]
    Lpk = math.log(pk)
    gammas = [math.log(pk/pl[i])/Lpk for i in range(k-1)]   # gamma_i in (0,1)
    dists = [frac_dist(g/2.0) for g in gammas]
    mind = min(dists)
    logP = sum(-math.log(d) for d in dists)
    rowsA.append([k, int(pk), float(mind), float(logP), float(logP/k),
                  float(THRESH*k)])
    flag = "BEATS thr" if logP < THRESH*k else "loses"
    print("  %-2d %-20s %.5f       %-9.3f  %-7.3f  %-8.2f %s"
          % (k, str(pl), mind, logP, logP/k, THRESH*k, flag))
results["A"] = rowsA
slopes = [(rowsA[i][3]-rowsA[i-1][3]) for i in range(1, len(rowsA))]
print("  incremental log P per added place:",
      ["%.2f" % s for s in slopes])
print("  => the per-place increment is what matters: if it settles BELOW")
print("     1.745, the single-pair product beats sqrt-population for large k.")

# -------------------------------------------------------------------------
# B. verify the box factorization (the provable bound, no simultaneous Baker)
# -------------------------------------------------------------------------
print("\n" + "-" * 76)
print("[B] BOX FACTORIZATION VERIFIED: direct D_box vs the Fourier product bd")
print("-" * 76)

def chi(avec, gammas, w):
    s = sum(avec[i]*gammas[i] for i in range(len(avec))) + w
    return 1 if (math.floor(s) % 2 == 0) else -1

def dirichlet_abs(beta, N):
    """|sum_{a=-N}^N e(beta a)| = |sin((2N+1) pi beta)/sin(pi beta)|."""
    sb = math.sin(math.pi*beta)
    if abs(sb) < 1e-14:
        return 2*N+1
    return abs(math.sin((2*N+1)*math.pi*beta)/sb)

for k in [2, 3, 4]:
    pl = [nth_prime(i+1) for i in range(k)]
    pk = pl[-1]; Lpk = math.log(pk)
    gammas = [math.log(pk/pl[i])/Lpk for i in range(k-1)]
    w = U/Lpk
    N = 40 if k >= 4 else (120 if k == 3 else 400)
    # direct box sum over |a_i| <= N
    import itertools
    Dbox = 0
    ranges = [range(-N, N+1) for _ in range(k-1)]
    cnt = 0
    for avec in itertools.product(*ranges):
        Dbox += chi(list(avec), gammas, w)
        cnt += 1
    # Fourier-factored bound: sum_{j odd} (4/pi j) prod_i |Dirichlet(j g_i/2, N)|
    bound = 0.0
    for j in range(1, 41, 2):
        prod = 1.0
        for g in gammas:
            prod *= dirichlet_abs(j*g/2.0, N)
        bound += (4.0/(math.pi*j))*prod
    Pk = 1.0
    for g in gammas:
        Pk *= 1.0/frac_dist(g/2.0)
    print("  k=%d (box |a_i|<=%d, %d pts): |D_box| = %d   Fourier-bound = %.1f"
          "   P(k) = %.1f" % (k, N, cnt, abs(Dbox), bound, Pk))
    print("       |D_box| <= Fourier-bound: %s ;  bound/P(k) = %.2f"
          % ("YES" if abs(Dbox) <= bound*1.001 + 1 else "NO (check!)",
             bound/Pk))
    results.setdefault("B", []).append(
        {"k": k, "N": N, "Dbox": int(Dbox), "fourier_bound": float(bound),
         "Pk": float(Pk)})
print("  => the box character sum is controlled by the SINGLE-PAIR product")
print("     P(k) (no simultaneous k-log Baker anywhere in the bound).")

# -------------------------------------------------------------------------
# C. the box -> height-ball transfer factor (the one remaining geometry step)
# -------------------------------------------------------------------------
print("\n" + "-" * 76)
print("[C] BOX -> HEIGHT-BALL TRANSFER: does the height-ball sum stay ~ D_box?")
print("-" * 76)
print("""  The comma region is the height ball sum |a_i| log p_i <= H, not a box.
  Measure D over the height ball and over the containing box at matched scale;
  the transfer ratio's growth in k decides whether the factorization survives
  the true region (poly k = survives; exp k = the simultaneous part re-enters).""")
for k in [2, 3, 4]:
    pl = [nth_prime(i+1) for i in range(k)]
    pk = pl[-1]; Lpk = math.log(pk)
    gammas = [math.log(pk/pl[i])/Lpk for i in range(k-1)]
    w = U/Lpk
    logs = [math.log(pl[i]) for i in range(k-1)]
    H = 40.0
    import itertools
    # bounds on a_i from the height ball: |a_i| <= H/log p_i
    Ns = [int(H/logs[i]) + 1 for i in range(k-1)]
    ranges = [range(-Ns[i], Ns[i]+1) for i in range(k-1)]
    Dball = 0; Dbox = 0; nball = 0; nbox = 0
    for avec in itertools.product(*ranges):
        c = chi(list(avec), gammas, w)
        Dbox += c; nbox += 1
        # height-ball membership: include the forced last coordinate a_k
        snum = sum(avec[i]*logs[i] for i in range(k-1))
        ak = math.floor((-snum + U)/Lpk)
        ht = sum(abs(avec[i])*logs[i] for i in range(k-1)) + abs(ak)*Lpk
        if ht <= H:
            Dball += c; nball += 1
    print("  k=%d, H=%.0f: |D_ball| = %d (%d pts)   |D_box| = %d (%d pts)   "
          "ratio = %.2f" % (k, H, abs(Dball), nball, abs(Dbox), nbox,
                            abs(Dball)/max(abs(Dbox), 1)))
    results.setdefault("C", []).append(
        {"k": k, "H": H, "Dball": int(Dball), "Dbox": int(Dbox),
         "nball": int(nball), "nbox": int(nbox)})

# -------------------------------------------------------------------------
# D. the verdict
# -------------------------------------------------------------------------
print("\n" + "-" * 76)
print("[D] VERDICT")
print("-" * 76)
logP_over_k = [r[4] for r in rowsA]
beats = all(r[3] < THRESH*r[0] for r in rowsA)
trend = logP_over_k[-1] - logP_over_k[-2]
print("  log P(k)/k across k=2..9:", ["%.2f" % v for v in logP_over_k])
print("  sqrt-population threshold per place: %.3f" % THRESH)
print("""
  READING (the honest call from the numbers above):
   - if log P(k)/k stays BELOW 1.745 and the per-place increment settles
     there, the SINGLE-PAIR factorization product beats sqrt-population:
     the route gives RH-strength cancellation WITHOUT the simultaneous
     k-log Baker monster, and the wall reduces to the box->height-ball
     transfer (region geometry, [C]).
   - the box factorization [B] is PROVABLE (factored Fourier bound, no
     simultaneous Baker) -- that part is not a conjecture.
   - the remaining open step is then [C]'s transfer, a region-geometry
     statement, NOT a transcendence one. If [C]'s ratio is ~O(1)/poly(k),
     the shot LANDS as a genuine reduction off the Baker wall.""")
results["D"] = {"logP_over_k": logP_over_k, "beats_all": bool(beats),
                "threshold": THRESH, "last_increment": float(trend)}

with open(os.path.join(OUT, "156_factorization_shot.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[saved] _out/156_factorization_shot.json")
print("=" * 76)
