#!/usr/bin/env sage
# 218_full_sequence_residue_sweep.sage
#
# Receipt 218 - comprehensive sequence-residue audit per Tom's request.
#
# Sequences:
#   F (Fibonacci):   F_0 = 0, F_1 = 1, F_n = F_{n-1} + F_{n-2}
#   L (Lucas):       L_0 = 2, L_1 = 1, L_n = L_{n-1} + L_{n-2}
#   T (triangular):  T_n = n(n+1)/2
#   P (pentagonal):  P_n = n(3n-1)/2  (positive arm only)
#   Pg (gen. pent.): g_n = m(3m-1)/2 for m = 1, -1, 2, -2, ...
#                    (partition-number indices: 0, 1, 2, 5, 7, 12, 15, 22, ...)
#
# Moduli (framework-relevant):
#   primes:   3, 5, 7, 11, 13, 17, 19, 47, 71, 107, 137, 167, 197, 263, 349
#   products: 143 = 11 x 13, 429 = 3 x 143, 1836 (proton ratio), 196883 (Monster)
#
# For each (sequence, modulus) pair compute:
#   - sequence period (Pisano for F/L; m/gcd(m,k) for T, P, Pg)
#   - entropy S of residue distribution
#   - deficit log m - S (max entropy deficit)
#   - most-probable residue r* and its probability
#   - number of residues hit / number missed (forbidden)
#   - "Boltzmann beta-E" between top and bottom of distribution
#
# Then SEARCH for cross-cutting patterns:
#   - Does deficit scale linearly with log m? (S = (1 - alpha) log m + const?)
#   - Are the most-probable residues a function of m mod some k?
#   - Does Lucas have a privileged status at any specific modulus?
#   - Do framework primes show anomalous (high or low) deficits?

from sage.all import *
import math

print("=" * 86)
print("RECEIPT 218: Full sequence-residue sweep (F, L, T, P, Pg) x framework moduli")
print("=" * 86)

# -------- sequence generators --------
def fib_mod(m, N):
    a, b, out = 0, 1, []
    for _ in range(N):
        out.append(a)
        a, b = b, (a + b) % m
    return out

def lucas_mod(m, N):
    a, b, out = 2, 1, []
    for _ in range(N):
        out.append(a)
        a, b = b, (a + b) % m
    return out

def tri_mod(m, N):
    return [(n * (n + 1) // 2) % m for n in range(N)]

def pent_mod(m, N):
    # Positive-arm pentagonal: P_n = n(3n-1)/2 for n = 0, 1, 2, ...
    return [(n * (3 * n - 1) // 2) % m for n in range(N)]

def gen_pent_mod(m, N):
    # Generalized pentagonal: sequence used in Euler's pentagonal number theorem
    # g_k for k = 0, 1, 2, ... gives 0, 1, 2, 5, 7, 12, 15, 22, ...
    out = []
    for k in range(N):
        if k == 0:
            out.append(0)
        else:
            sgn = (k + 1) // 2  # m = 1, -1, 2, -2, ...
            if k % 2 == 1:
                idx = (k + 1) // 2  # m = 1, 2, 3, ...
            else:
                idx = -(k // 2)
            val = idx * (3 * idx - 1) // 2
            out.append(val % m)
    return out

generators = {
    "Fib":     fib_mod,
    "Lucas":   lucas_mod,
    "Tri":     tri_mod,
    "Pent":    pent_mod,
    "GenPent": gen_pent_mod,
}

def pisano(m):
    """Pisano period of Fibonacci mod m."""
    if m == 1: return 1
    a, b = 0, 1
    for k in range(1, 6 * m + 100):
        a, b = b, (a + b) % m
        if a == 0 and b == 1:
            return k
    return None

def entropy(dist):
    s = 0.0
    for p in dist:
        if p > 0:
            s -= p * math.log(p)
    return s

def stats(seq, m):
    counts = [0] * m
    for x in seq:
        counts[x] += 1
    total = sum(counts)
    dist = [float(c) / float(total) for c in counts]
    S = entropy(dist)
    hit = sum(1 for c in counts if c > 0)
    missed = m - hit
    argmax = max(range(m), key=lambda r: dist[r])
    pmax = dist[argmax]
    argmin = min((r for r in range(m) if dist[r] > 0), key=lambda r: dist[r])
    pmin = dist[argmin]
    return {
        "dist": dist, "counts": counts, "S": S, "hit": hit, "missed": missed,
        "argmax": argmax, "pmax": pmax, "argmin": argmin, "pmin": pmin,
    }

# -------- moduli --------
prime_moduli = [3, 5, 7, 11, 13, 17, 19, 23, 47, 71, 107, 137, 167, 197, 263, 349]
composite_moduli = [
    (12, "Z_A"),
    (14, "dim G_2 / matter d=8"),
    (15, "B_2(167) nodes"),
    (143, "Z_A^2 - 1"),
    (240, "|Phi(E_8)|"),
    (248, "dim E_8"),
    (428, "electron cells"),
    (429, "photon closure"),
    (1836, "m_p / m_e"),
]

# -------------------------------------------------------------------
# Part A: at each prime modulus, tabulate every sequence's stats
# -------------------------------------------------------------------
print("\nPART A: PRIME MODULI - sequence stats")
print("-" * 86)
print(f"  {'m':>4s} | {'seq':<8s} | {'period':>6s} | "
      f"{'S':>8s} | {'deficit':>8s} | {'hit/m':>6s} | "
      f"{'argmax':>6s} | {'pmax':>7s}")
print("  " + "-"*4 + " | " + "-"*8 + " | " + "-"*6 + " | "
      f"{'-'*8:>8s} | {'-'*8:>8s} | {'-'*6:>6s} | "
      f"{'-'*6:>6s} | {'-'*7:>7s}")

prime_stats = {}
for m in prime_moduli:
    log_m = math.log(m)
    pi_m = pisano(m)
    N = max(5 * pi_m, 5000) if pi_m else 5000
    # Also need N large enough for T, P, Pg
    N = max(N, 8 * m)
    for label, gen in generators.items():
        seq = gen(m, N)
        st = stats(seq, m)
        st["log_m"] = log_m
        st["deficit"] = log_m - st["S"]
        prime_stats[(m, label)] = st
        print(f"  {m:>4d} | {label:<8s} | {pi_m if label in ['Fib','Lucas'] else N:>6} | "
              f"{st['S']:>8.4f} | {st['deficit']:>8.4f} | {st['hit']:>3d}/{m:<2d} | "
              f"{st['argmax']:>6d} | {st['pmax']:>7.4f}")
    print()

# -------------------------------------------------------------------
# Part B: at composite moduli, same stats
# -------------------------------------------------------------------
print("\nPART B: COMPOSITE / FRAMEWORK MODULI")
print("-" * 86)
print(f"  {'m':>5s} ({'role':<20s}) | {'seq':<8s} | {'S':>8s} | "
      f"{'deficit':>8s} | {'hit/m':>9s} | {'argmax':>6s} | {'pmax':>7s}")

composite_stats = {}
for m, role in composite_moduli:
    log_m = math.log(m)
    pi_m = pisano(m)
    N = max(5 * pi_m, 8 * m, 10000) if pi_m else max(8 * m, 10000)
    for label, gen in generators.items():
        seq = gen(m, N)
        st = stats(seq, m)
        st["log_m"] = log_m
        st["deficit"] = log_m - st["S"]
        composite_stats[(m, label)] = st
        print(f"  {m:>5d} ({role:<20s}) | {label:<8s} | "
              f"{st['S']:>8.4f} | {st['deficit']:>8.4f} | "
              f"{st['hit']:>4d}/{m:<4d} | {st['argmax']:>6d} | {st['pmax']:>7.4f}")
    print()

# -------------------------------------------------------------------
# Part C: PATTERN HUNT
# -------------------------------------------------------------------
print("\n" + "=" * 86)
print("PART C: PATTERN HUNT")
print("=" * 86)

# (1) Does S scale linearly with log m for each sequence?
print("\n[1] LINEAR FIT  S = a * log m + b  for each sequence over prime moduli")
print("    If a ≈ 1 and b ≈ 0, the sequence is asymptotically uniform.")
print("    Deviations from a = 1 are 'structural entropy gaps'.")
import statistics
for label in generators:
    xs = [math.log(m) for m in prime_moduli]
    ys = [prime_stats[(m, label)]["S"] for m in prime_moduli]
    n = len(xs)
    mean_x = sum(xs)/n
    mean_y = sum(ys)/n
    num = sum((xs[i]-mean_x)*(ys[i]-mean_y) for i in range(n))
    den = sum((xs[i]-mean_x)**2 for i in range(n))
    slope = num/den
    intercept = mean_y - slope * mean_x
    pred = [slope*xs[i] + intercept for i in range(n)]
    ss_tot = sum((y-mean_y)**2 for y in ys)
    ss_res = sum((ys[i]-pred[i])**2 for i in range(n))
    r2 = 1 - ss_res/ss_tot
    print(f"    {label:<8s}: S = {slope:.4f}*log(m) + {intercept:>+7.4f},  R^2 = {r2:.4f}")

# (2) Look for primes with anomalous (low) Fibonacci/Lucas deficit
print("\n[2] PRIMES WITH ANOMALOUSLY LOW Lucas DEFICIT")
print("    (Lucas is unusually flat at these primes - structural fact)")
sort_by_def = sorted(prime_moduli, key=lambda m: prime_stats[(m, "Lucas")]["deficit"])
print(f"    {'m':>4s} | {'Lucas def.':>11s} | {'Fib def.':>9s} | {'ratio L/F':>10s}")
for m in sort_by_def:
    ld = prime_stats[(m, "Lucas")]["deficit"]
    fd = prime_stats[(m, "Fib")]["deficit"]
    r = ld / fd if fd > 0 else float("inf")
    flag = "  <-- L flat" if r < 0.5 else ""
    print(f"    {m:>4d} | {ld:>11.4f} | {fd:>9.4f} | {r:>10.4f}{flag}")

# (3) Argmax pattern - which residue is most probable at each m?
print("\n[3] ARGMAX PATTERN: most-probable residue at each modulus")
print("    Does it correlate with m mod 3, or m mod 5, or m's residue class?")
print(f"    {'m':>4s} | {'m mod 3':>7s} | {'m mod 5':>7s} | "
      f"{'Fib argmax':>10s} | {'Lucas argmax':>12s} | {'Tri argmax':>10s}")
for m in prime_moduli:
    fa = prime_stats[(m, "Fib")]["argmax"]
    la = prime_stats[(m, "Lucas")]["argmax"]
    ta = prime_stats[(m, "Tri")]["argmax"]
    print(f"    {m:>4d} | {m%3:>7d} | {m%5:>7d} | "
          f"{fa:>10d} | {la:>12d} | {ta:>10d}")

# (4) Forbidden residues (missed): does the count match (m - hit) match the
#     icosian-prime structure (mod 5)?
print("\n[4] FORBIDDEN RESIDUE COUNTS  (m - #hit)  at prime moduli")
print(f"    {'m':>4s} | {'m mod 5':>7s} | {'Fib miss':>8s} | "
      f"{'Lucas miss':>10s} | {'Tri miss':>8s} | {'Pent miss':>9s}")
for m in prime_moduli:
    print(f"    {m:>4d} | {m%5:>7d} | "
          f"{prime_stats[(m,'Fib')]['missed']:>8d} | "
          f"{prime_stats[(m,'Lucas')]['missed']:>10d} | "
          f"{prime_stats[(m,'Tri')]['missed']:>8d} | "
          f"{prime_stats[(m,'Pent')]['missed']:>9d}")

# (5) Boltzmann-like analysis at mod 3 across sequences
print("\n[5] DETAILED MOD-3 DISTRIBUTIONS")
print(f"    {'seq':<8s} | {'P(0)':>7s} | {'P(1)':>7s} | {'P(2)':>7s} | "
      f"{'argmax':>6s} | {'beta*E':>8s}")
for label in generators:
    st = prime_stats[(3, label)]
    d = st["dist"]
    # beta*E between top and (next) state
    sorted_d = sorted(d, reverse=True)
    if sorted_d[1] > 0:
        beta_E_top = math.log(sorted_d[0]/sorted_d[1])
    else:
        beta_E_top = float("inf")
    print(f"    {label:<8s} | {d[0]:>7.4f} | {d[1]:>7.4f} | {d[2]:>7.4f} | "
          f"{st['argmax']:>6d} | {beta_E_top:>8.4f}")

# (6) phi vs ln 2 constants
print("\n[6] CONSTANT-LEVEL NEAR-COINCIDENCES (Tom's flag)")
phi = (1 + math.sqrt(5)) / 2
print(f"    phi              = {phi:.10f}")
print(f"    1/phi            = {1/phi:.10f}")
print(f"    ln(phi)          = {math.log(phi):.10f}")
print(f"    (ln 2)^2         = {math.log(2)**2:.10f}")
print(f"    ln(phi) - (ln 2)^2 = {math.log(phi) - math.log(2)**2:.10f}  ({100*(math.log(phi)-math.log(2)**2)/math.log(phi):.4f}% off)")
print(f"    ln 2 / ln phi    = {math.log(2)/math.log(phi):.10f}  (log_phi 2)")
print(f"    ln 3 / ln phi    = {math.log(3)/math.log(phi):.10f}  (log_phi 3)")
print(f"    log_2 phi        = {math.log(phi)/math.log(2):.10f}")
print(f"    ln 2             = {math.log(2):.10f}")
print(f"    log_2 phi - ln 2 = {math.log(phi)/math.log(2) - math.log(2):.10f}")
print(f"    -> log_2 phi ≈ ln 2 to {100*abs(math.log(phi)/math.log(2)-math.log(2))/math.log(2):.4f}%")

# (7) Cross-modulus structure: does Pisano period encode something?
print("\n[7] PISANO PERIODS at prime moduli")
print(f"    {'m':>4s} | {'pi(m)':>6s} | {'m mod 5':>7s} | {'pi(m)/m':>9s} | "
      f"{'L_E_S theorem?':<20s}")
print(f"    NOTE: pi(p) | p - 1 if p == ±1 (mod 5);  pi(p) | 2(p + 1) if p == ±2 (mod 5)")
for m in prime_moduli:
    pi_m = pisano(m)
    rat = pi_m / m if pi_m else 0
    if m == 5:
        note = "pi(5) = 20 = 4m"
    elif m % 5 in (1, 4):
        note = f"divides m-1 = {m-1}? {(m-1) % pi_m == 0}"
    elif m % 5 in (2, 3):
        note = f"divides 2(m+1)={2*(m+1)}? {(2*(m+1)) % pi_m == 0}"
    else:
        note = ""
    print(f"    {m:>4d} | {pi_m:>6d} | {m%5:>7d} | {rat:>9.4f} | {note}")

# (8) Strongest hits: argmax tracking for "+1 closure" at framework moduli
print("\n[8] FRAMEWORK-MODULUS argmax: which residue is most probable?")
print(f"    {'m':>5s} ({'role':<20s}) | Fib arg | Lucas arg | Tri arg | Pent arg")
for m, role in composite_moduli:
    fa = composite_stats[(m, "Fib")]["argmax"]
    la = composite_stats[(m, "Lucas")]["argmax"]
    ta = composite_stats[(m, "Tri")]["argmax"]
    pa = composite_stats[(m, "Pent")]["argmax"]
    print(f"    {m:>5d} ({role:<20s}) | {fa:>7d} | {la:>9d} | "
          f"{ta:>7d} | {pa:>8d}")

print("\n" + "=" * 86)
print("END")
print("=" * 86)
