# class_gauge_bridge (2026-12-13). Tom: "Yes, build it".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-13_class_gauge_bridge/RUN.md):
#   QUESTION: the one-link SU(2) class law at coupling beta, density ~ exp(2 beta cos t) sin^2 t on [0, pi]; its spin-1/2
#   ratio r1(beta) = int 2 cos t w / (2 int w); does it equal I_2(2 beta)/I_1(2 beta); the coupling beta*(q) with
#   r1(beta*) = sech(log q / 2) = 2 sqrt q / (q + 1) for q = 2, 3, 5, 7, 11, 2^11, 2^14; does beta*(2) land on the SU(2)
#   deconfinement crossover beta_W ~ 2.30 (time extent 4)?
#   HYPOTHESIS: r1 = I2/I1 to quadrature precision; beta* decreasing in q, inside the Lean bounds
#   3 sech/2 <= beta* < 1/(1 - sech) (RH.ClassGaugeBridge.couplingStar_bounds); beta*(2) in Wilson units at 2.30.
#   REFUTES: (a) |r1 - I2/I1| > 1e-10, a beta* outside the Lean bounds, or r1 not increasing on the grid;
#   (b) neither normalisation (plaquette beta_W = 2 beta'; 4D link, six aligned staples, beta_W = beta'/3) puts beta*(2)
#   within 10 % of 2.30.
# Normalisations: Wilson's action (beta_W/2) tr U_p. One plaquette (2D) has weight exp((beta_W/2) tr U) = exp(beta' tr U)
# with beta' = beta_W/2. A 4D link sees exp((beta_W/2) tr(U S)), S the sum of its six staples, S = kappa V with V in SU(2)
# and 0 <= kappa <= 6, so beta' = kappa beta_W / 2, at most 3 beta_W (all staples aligned, kappa = 6).
import math
import time

T0 = time.time()


def integrals(beta, N):
    """Trapezoid on [0, pi] of w = exp(2 beta cos t) sin^2 t and of 2 cos t w; endpoints vanish."""
    h = math.pi / N
    Z, M = [], []
    for j in range(1, N):
        t = j * h
        w = math.exp(2 * beta * math.cos(t)) * math.sin(t) ** 2
        Z.append(w)
        M.append(2 * math.cos(t) * w)
    return h * math.fsum(Z), h * math.fsum(M)


def r1(beta, N=4000):
    Z, M = integrals(beta, N)
    return M / (2 * Z)


def besselI(n, x, terms=400):
    s, m = [], 0
    term = (x / 2) ** n / math.factorial(n)
    while m < terms:
        s.append(term)
        m += 1
        term *= (x / 2) ** 2 / (m * (m + n))
        if term < 1e-30 * max(s):
            break
    return math.fsum(s)


def harmonic_ratio(k, beta, N=4000):
    """decayRatio k beta = int chi_k w / ((k + 1) int w), chi_k(t) = sum_j cos((k - 2j) t)."""
    h = math.pi / N
    Z, Mk = [], []
    for j in range(1, N):
        t = j * h
        w = math.exp(2 * beta * math.cos(t)) * math.sin(t) ** 2
        chi = sum(math.cos((k - 2 * i) * t) for i in range(k + 1))
        Z.append(w)
        Mk.append(chi * w)
    return math.fsum(Mk) / ((k + 1) * math.fsum(Z))


print("== strong coupling: Haar / Sato-Tate ==")
Z0, _ = integrals(0.0, 4000)
print(f"Z(0) = {Z0:.15f}   pi/2 = {math.pi/2:.15f}   (Lean classZ_zero)")
for k in range(1, 6):
    print(f"decayRatio {k} 0 = {harmonic_ratio(k, 0.0):+.3e}   (Lean decayRatio_zero: 0)")

print("\n== r1 against I2(2b)/I1(2b), quadrature convergence, Lean bounds ==")
grid = [0.0, 0.01, 0.1, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 5.0, 6.9, 8.0, 10.0, 13.0, 16.0, 20.0, 30.0]
maxdiff, maxconv, prev, mono = 0.0, 0.0, -1.0, True
for b in grid:
    a, a2 = r1(b, 4000), r1(b, 8000)
    bes = besselI(2, 2 * b) / besselI(1, 2 * b) if b > 0 else 0.0
    maxdiff = max(maxdiff, abs(a - bes))
    maxconv = max(maxconv, abs(a - a2))
    lo = max(0.0, 1 - 1 / b) if b > 0 else 0.0
    hi = min(1.0, 2 * b / 3)
    ok = (lo - 1e-14 <= a <= hi + 1e-14) and a < 1
    mono = mono and a > prev
    prev = a
    print(f"beta = {b:6.2f}: r1 = {a:.12f}  I2/I1 = {bes:.12f}  diff = {a - bes:+.1e}  "
          f"N->2N = {a2 - a:+.1e}  Lean [{lo:.4f}, {hi:.4f}] {'ok' if ok else 'VIOLATED'}  "
          f"beta(1 - r1) = {b * (1 - a):.6f}")
print(f"max |r1 - I2/I1| = {maxdiff:.2e};  max |r1(N) - r1(2N)| = {maxconv:.2e};  increasing on grid: {mono}")

print("\n== beta*(q): r1(beta*) = sech(log q / 2) = 2 sqrt q/(q + 1) ==")


def beta_star(s):
    lo, hi = 0.0, 1.0
    while r1(hi) < s:
        hi *= 2
    while hi - lo > 1e-12:
        mid = (lo + hi) / 2
        if r1(mid) < s:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


rows = []
for name, q in [("2", 2), ("3", 3), ("5", 5), ("7", 7), ("11", 11), ("2^11 (Delta)", 2 ** 11), ("2^14", 2 ** 14)]:
    s = 2 * math.sqrt(q) / (q + 1)
    assert abs(s - 1 / math.cosh(math.log(q) / 2)) < 1e-15
    bs = beta_star(s)
    lo, hi = 1.5 * s, 1 / (1 - s)
    inside = lo <= bs < hi
    rows.append((name, q, s, bs))
    print(f"q = {name:13s} sech = {s:.10f}  beta* = {bs:.8f}  Lean [{lo:.6f}, {hi:.6f}) {'ok' if inside else 'VIOLATED'}  "
          f"plaquette beta_W = 2 beta* = {2 * bs:.6f}  4D aligned beta_W = beta*/3 = {bs / 3:.6f}  "
          f"check I2/I1 at beta* = {besselI(2, 2 * bs) / besselI(1, 2 * bs):.10f}")
dec = all(rows[i][3] > rows[i + 1][3] for i in range(len(rows) - 1))
print(f"beta* decreasing in q: {dec}")

print("\n== beta*(2) against the SU(2) crossover beta_W ~ 2.30 (time extent 4) ==")
b2 = rows[0][3]
for label, bw in [("plaquette, beta_W = 2 beta'", 2 * b2), ("4D link, six aligned staples, beta_W = beta'/3", b2 / 3)]:
    print(f"{label}: beta_W = {bw:.6f}, relative to 2.30: {(bw - 2.30) / 2.30:+.1%}")
print(f"at beta_W = 2.30 the one-link beta' is kappa * 1.15 with kappa in [0, 6], so beta' <= 6.90;"
      f" r1(6.90) = {r1(6.9):.6f} against sech(log 2 / 2) = {2 * math.sqrt(2) / 3:.6f}")
print(f"\nwall time {time.time() - T0:.2f} s")

# Post hoc (added after the first run, not part of the proposal): which q has beta*(q) at the crossover beta_W = 2.30,
# for each normalisation. sech = s gives sqrt q = (1 + sqrt(1 - s^2))/s.
print("\n== post hoc: the q matched at beta_W = 2.30 ==")
for label, bp in [("plaquette, beta' = 1.15", 1.15), ("4D link, six aligned staples, beta' = 6.90", 6.90)]:
    s = r1(bp)
    q = ((1 + math.sqrt(1 - s * s)) / s) ** 2
    print(f"{label}: r1 = {s:.6f}, q with sech(log q / 2) = r1: {q:.4f}")
