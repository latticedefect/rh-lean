# hecke_angle_law (2026-12-14). Tom: "Put it all in".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_hecke_angle_law/RUN.md):
#   QUESTION: For q = 2, 3, 5, 7 and k = 1..6, compare (a) the one-link Wilson ratio decayRatio k at beta*(q)
#   (RH.ClassGaugeBridge; r1(beta*) = sech(log q / 2)), (b) the Hecke edge ratio (k + 1)/B_k(eta), B_k the boost
#   character of RH.BoostRotation (matter at the Ramanujan edge over the vacuum at range k), and (c) the Plancherel
#   average e^{-k eta}/(k + 1) for even k, 0 for odd k (RH.HeckeAngleLaw.plancherel_decay). Does Wilson match Hecke
#   beyond spin 1/2? Where do the earlier reader's q = 2 pairs (0.855, 0.857) at "k = 2" and (0.392, 0.441) at "k = 3"
#   sit in the table? (e) As q -> 1 (q = 1.01, 1.1, 1.5, 2), how does the Wilson - Hecke gap scale with eta?
#   HYPOTHESIS: (a) = (b) at every k <= 6 (the bridge holds at every spin), to 1e-9. Context, not the claim: both expand
#   as 1 - k(k + 2) eta^2/6 + O(eta^4), so a gap, if any, should scale as eta^4.
#   REFUTES: any (q, k >= 2) with |(a) - (b)| > 1e-9. Stop (a Lean statement contradicted): k = 1 (a) != (b) beyond
#   1e-25; the quadrature moments of mu_q differ from q^{-k/2} (even k) or 0 (odd k) beyond 1e-25; the mass differs
#   from 1; the Hecke edge by recursion differs from (k + 1)/B_k(eta); the cosh form of mu_q differs from its definition.
# Run: sage -python compute/sage/hecke_angle_law/hecke_angle_law.py > compute/receipts/2026-12-14_hecke_angle_law/log.txt
import time

import mpmath as mp

mp.mp.dps = 40
T0 = time.time()
TOL_LEAN = mp.mpf("1e-25")
TOL_MATCH = mp.mpf("1e-9")
QS = [2, 3, 5, 7]
KS = range(1, 7)


def chi(k, t):
    """su2Char k t = sum_j cos((k - 2j) t)."""
    return mp.fsum(mp.cos((k - 2 * j) * t) for j in range(k + 1))


def boost_char(k, eta):
    """boostChar k eta = sum_j cosh((k - 2j) eta)."""
    return mp.fsum(mp.cosh((k - 2 * j) * eta) for j in range(k + 1))


def hecke_pow(q, lam, k):
    """heckePow: a_0 = 1, a_1 = lam, a_{k+2} = lam a_{k+1} - q a_k."""
    a, b = mp.mpf(1), mp.mpf(lam)
    if k == 0:
        return a
    for _ in range(k - 1):
        a, b = b, lam * b - q * a
    return b


def rapidity(q):
    return mp.log(q) / 2


def sech_eta(q):
    return 2 * mp.sqrt(q) / (q + 1)


# ---- the one-link Wilson law: w = exp(2 beta cos t) sin^2 t on [0, pi] ----
def decay_bessel(k, beta):
    """decayRatio k beta = int chi_k w / ((k + 1) int w) = I_{k+1}(2 beta)/I_1(2 beta)."""
    return mp.besseli(k + 1, 2 * beta) / mp.besseli(1, 2 * beta)


def decay_quad(k, beta):
    """decayRatio by its defining integrals (weight rescaled by exp(-2 beta), which cancels)."""
    w = lambda t: mp.exp(2 * beta * (mp.cos(t) - 1)) * mp.sin(t) ** 2
    pts = [0, mp.mpf(1) / 8, mp.mpf(1) / 4, mp.mpf(1) / 2, 1, 2, mp.pi]
    Z = mp.quad(w, pts)
    M = mp.quad(lambda t: chi(k, t) * w(t), pts)
    return M / ((k + 1) * Z)


def beta_star(q):
    """The coupling with r1(beta) = sech(log q / 2), by bisection (r1 is strictly increasing, r1_strictMono)."""
    s = sech_eta(q)
    lo, hi = mp.mpf(0), mp.mpf(1)
    while decay_bessel(1, hi) < s:
        hi *= 2
    for _ in range(220):
        mid = (lo + hi) / 2
        if decay_bessel(1, mid) < s:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ---- the Hecke angle law ----
def mu(q, t):
    """plancherel q t = (2/pi) sin^2 t (1 + 1/q)/(1 - (2/q) cos 2t + 1/q^2)."""
    r = mp.mpf(1) / q
    return 2 / mp.pi * mp.sin(t) ** 2 * (1 + r) / (1 - 2 * r * mp.cos(2 * t) + r ** 2)


def mu_cosh(q, t):
    """plancherel_eq_cosh: (2/pi)(q + 1) sin^2 t / (4 (cosh^2 eta - cos^2 t))."""
    return 2 / mp.pi * (q + 1) * mp.sin(t) ** 2 / (4 * (mp.cosh(rapidity(q)) ** 2 - mp.cos(t) ** 2))


def mu_int(q, f):
    return mp.quad(lambda t: f(t) * mu(q, t), [0, mp.pi / 4, mp.pi / 2, 3 * mp.pi / 4, mp.pi])


stop = []

print("== Lean checks on the Hecke angle law (RH.HeckeAngleLaw), q = 2, 3, 5, 7 ==")
for q in QS:
    eta = rapidity(q)
    mass = mu_int(q, lambda t: 1)
    worst_form = max(abs(mu(q, t) - mu_cosh(q, t)) for t in [mp.mpf(j) / 7 for j in range(1, 22)])
    print(f"q = {q}: mass - 1 = {mp.nstr(mass - 1, 3)}   max |mu - cosh form| on 21 angles = {mp.nstr(worst_form, 3)}")
    if abs(mass - 1) > TOL_LEAN or worst_form > TOL_LEAN:
        stop.append(f"mass or cosh form at q = {q}")
    for k in range(0, 9):
        m = mu_int(q, lambda t: chi(k, t))
        target = mp.power(q, -mp.mpf(k) / 2) if k % 2 == 0 else mp.mpf(0)
        avg_hecke = mu_int(q, lambda t: hecke_pow(q, 2 * mp.sqrt(q) * mp.cos(t), k))
        hecke_target = 1 if k % 2 == 0 else 0
        print(f"  k = {k}: int chi_k dmu = {mp.nstr(m, 15):>20}  target {mp.nstr(target, 15):>20}  "
              f"diff {mp.nstr(m - target, 3):>9}   int a_(p^k) dmu = {mp.nstr(avg_hecke, 12):>15}  "
              f"(target {hecke_target})  e^(-k eta) = {mp.nstr(mp.exp(-k * eta), 15)}")
        if abs(m - target) > TOL_LEAN or abs(avg_hecke - hecke_target) > TOL_LEAN:
            stop.append(f"moment q = {q}, k = {k}")
    for n in range(1, 9):
        c = mu_int(q, lambda t: mp.cos(n * t))
        target = -(q - 1) / (2 * mp.power(q, n // 2)) if n % 2 == 0 else mp.mpf(0)
        if abs(c - target) > TOL_LEAN:
            stop.append(f"cos average q = {q}, n = {n}")
    print(f"  int cos(n t) dmu, n = 1..8, against 0 (odd) and -(q - 1)/(2 q^(n/2)) (even): "
          f"{'all within 1e-25' if not any(s.startswith(f'cos average q = {q},') for s in stop) else 'FAILED'}")

print("\n== beta*(q) and the three ratios, k = 1..6 ==")
table = {}
for q in QS:
    eta = rapidity(q)
    bs = beta_star(q)
    print(f"q = {q}: eta = {mp.nstr(eta, 12)}  sech eta = {mp.nstr(sech_eta(q), 12)}  beta* = {mp.nstr(bs, 12)}  "
          f"r1(beta*) - sech = {mp.nstr(decay_bessel(1, bs) - sech_eta(q), 3)}")
    print(f"  {'k':>2} {'(a) Wilson':>14} {'quad - Bessel':>14} {'(b) Hecke edge':>15} {'recursion - B_k':>16} "
          f"{'(a) - (b)':>11} {'(a)/(b) - 1':>12} {'(c) Plancherel':>15}")
    for k in KS:
        a = decay_bessel(k, bs)
        aq = decay_quad(k, bs)
        b = (k + 1) / boost_char(k, eta)
        b_rec = hecke_pow(q, 2 * mp.sqrt(q), k) / hecke_pow(q, q + 1, k)
        c = mp.exp(-k * eta) / (k + 1) if k % 2 == 0 else mp.mpf(0)
        table[(q, k)] = (a, b, c)
        print(f"  {k:>2} {mp.nstr(a, 10):>14} {mp.nstr(aq - a, 2):>14} {mp.nstr(b, 10):>15} {mp.nstr(b_rec - b, 2):>16} "
              f"{mp.nstr(a - b, 5):>11} {mp.nstr(a / b - 1, 5):>12} {mp.nstr(c, 10):>15}")
        if abs(b_rec - b) > TOL_LEAN:
            stop.append(f"edge recursion q = {q}, k = {k}")
        if abs(aq - a) > mp.mpf("1e-20"):
            stop.append(f"Wilson quadrature vs Bessel q = {q}, k = {k}")
        if k == 1 and abs(a - b) > TOL_LEAN:
            stop.append(f"k = 1 Wilson vs edge q = {q}")

print("\n== the earlier reader's q = 2 pairs ==")
for label, wa, hb in [("'k = 2'", 0.855, 0.857), ("'k = 3'", 0.392, 0.441)]:
    hits = [(q, k) for (q, k), (a, b, c) in table.items() if abs(a - wa) < 0.0005 and abs(b - hb) < 0.0005]
    print(f"{label}: Wilson {wa}, Hecke {hb}: found at (q, k) = {hits}")
for k in (2, 3, 6):
    a, b, c = table[(2, k)]
    print(f"  q = 2, k = {k}: Wilson {mp.nstr(a, 6)}, Hecke edge {mp.nstr(b, 6)}")

print("\n== (e) the gap as q -> 1: (Wilson - Hecke)/eta^4, k = 2..6 ==")
for q in [mp.mpf("1.01"), mp.mpf("1.1"), mp.mpf("1.5"), mp.mpf(2)]:
    eta = rapidity(q)
    bs = beta_star(q)
    row = []
    for k in range(2, 7):
        gap = decay_bessel(k, bs) - (k + 1) / boost_char(k, eta)
        row.append(mp.nstr(gap / eta ** 4, 8))
    print(f"q = {mp.nstr(q, 4):>5}: eta = {mp.nstr(eta, 6):>10}  beta* = {mp.nstr(bs, 10):>14}  gap/eta^4 = {row}")

# Post hoc (added after the first run, not part of the proposal): the q = 1.01 row of (e) reads as
# gap/eta^4 -> -k(k + 2)(k - 1)(k + 3)/180. Checked closer to q = 1; a fit, not a derivation.
print("\n== post hoc: gap/eta^4 against -k(k + 2)(k - 1)(k + 3)/180 ==")
for q in [mp.mpf("1.001"), mp.mpf("1.0001")]:
    eta = rapidity(q)
    bs = beta_star(q)
    row = []
    for k in range(2, 7):
        gap = decay_bessel(k, bs) - (k + 1) / boost_char(k, eta)
        fit = -mp.mpf(k * (k + 2) * (k - 1) * (k + 3)) / 180
        row.append(f"k={k}: {mp.nstr(gap / eta ** 4, 8)} vs {mp.nstr(fit, 8)}")
    print(f"q = {mp.nstr(q, 6)}: eta = {mp.nstr(eta, 6)}  " + "; ".join(row))

beyond = [(q, k) for (q, k), (a, b, c) in table.items() if k >= 2 and abs(a - b) > TOL_MATCH]
if stop:
    VERDICT = "stop"
elif beyond:
    VERDICT = "negative"
else:
    VERDICT = "positive"
print(f"\nLean checks failed: {stop if stop else 'none'}")
print(f"(q, k >= 2) with |Wilson - Hecke| > 1e-9: {len(beyond)} of {sum(1 for (q, k) in table if k >= 2)}")
print(f"VERDICT: {VERDICT}")
print(f"wall time {time.time() - T0:.1f} s")
