# lucas_diophantine (2026-12-14). Tom: "I think we'll find fibonachi, lacus numbers and diophonatine here", then
# "Yes, build it". Lean: Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean (RH.LucasDiophantine).
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_lucas_diophantine/RUN.md):
#   A. QUESTION: solutions of R_a(p) = R_b(r), R_a(x) = (x^a - 1)/(x - 1), p != r prime, a, b >= 3, p, r <= 1e4 (and
#      1e6, extension), value <= 1e18. Photon counts photonCount(8k, p) = sum_{j < 8k-1} p^j + p^(4k-1), k >= 1,
#      p <= 1e6 prime, value <= 1e18: (i) photon(8k, p) = photon(8k', r), p != r? (ii) photon = R_b(r), b >= 3?
#      CONTROL: all integer bases 2..1e4 must give 31 = R_5(2) = R_3(5) and 8191 = R_13(2) = R_3(90), else stop.
#      HYPOTHESIS: prime bases give only 31; no photon-photon and no photon-repunit coincidence.
#      REFUTES: any other prime-base solution; any photon coincidence.
#      STOP: photonCount(8k, p) != R_4k(p)(p^(4k-1) + 1); R_m(q) not dividing R_mk(q); gcd(R_m, R_n) != R_gcd(m,n);
#      R_m(q) != U_m(q + 1, q); on q <= 50, m, n, k <= 30.
#   B. QUESTION: q = 2, lambda = +-1: which n <= 1e4 have |U_n| = 1? Every prime q <= 100, every integer lambda with
#      lambda^2 < 4q: which n <= 2000 have |U_n(lambda, q)| = 1, and the largest per pair?
#      Degenerate (alpha/beta a root of unity): lambda = 0, (q, |lambda|) = (2, 2), (3, 3). Others are Lucas pairs
#      (Bilu-Hanrot-Voutier 2001: U_n has a primitive divisor for n > 30).
#      HYPOTHESIS: (1) q = 2, lambda = +-1: exactly {1, 2, 3, 5, 13}; (2) every hit has V_n^2 + (4q - lambda^2) = 4 q^n;
#      (3) non-degenerate pairs: largest hit <= 30; (4) degenerate pairs: hits only at n = 1.
#      REFUTES: (1) fails. STOP: a non-degenerate hit with n > 30; a hit violating (2); U_n(1, 2), V_n(1, 2) at
#      n = 1, 2, 3, 5, 13 not (1, 1, -1, -1, -1), (1, -3, -5, 11, -181).
# Run: sage -python compute/sage/lucas_diophantine/lucas_diophantine.py > compute/receipts/2026-12-14_lucas_diophantine/log.txt
import math
import time

T0 = time.time()
LIMIT = 10**18
STOPS = []


def sieve(n):
    """All primes <= n."""
    is_p = bytearray([1]) * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if is_p[i]:
            is_p[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if is_p[i]]


def lucas_uv(P, Q, N):
    """[(U_n, V_n) for n = 0..N], U_0 = 0, U_1 = 1, V_0 = 2, V_1 = P, x_{n+2} = P x_{n+1} - Q x_n."""
    out = [(0, 2)]
    u0, u1, v0, v1 = 0, 1, 2, P
    for _ in range(N):
        out.append((u1, v1))
        u0, u1 = u1, P * u1 - Q * u0
        v0, v1 = v1, P * v1 - Q * v0
    return out


def ladder(q, m):
    """R_m(q) = 1 + q + ... + q^(m-1)."""
    return sum(q**j for j in range(m))


def photon_count(n, p):
    """RH.ShtukaFamily.photonCount n p = sum_{j < n-1} p^j + p^(n/2 - 1) (natural-number subtraction)."""
    return sum(p**j for j in range(max(n - 1, 0))) + p ** max(n // 2 - 1, 0)


# ---------------------------------------------------------------- Lean checks (stops)
print("== Lean checks (stops): lucasU_vacuum, ladder_dvd, ladder_gcd, photonCount_shtuka, lucas_norm ==")
n_checks = 0
for q in range(0, 51):
    U = [uv[0] for uv in lucas_uv(q + 1, q, 30 * 30 + 1)]
    for m in range(0, 31):
        if ladder(q, m) != U[m]:
            STOPS.append(f"lucasU_vacuum fails at q={q}, m={m}")
        n_checks += 1
    for m in range(0, 31):
        for k in range(0, 31):
            a, b = ladder(q, m), ladder(q, m * k)
            ok = (b == 0) if a == 0 else (b % a == 0)
            if not ok:
                STOPS.append(f"ladder_dvd fails at q={q}, m={m}, k={k}")
            n_checks += 1
        for n in range(0, 31):
            if math.gcd(ladder(q, m), ladder(q, n)) != ladder(q, math.gcd(m, n)):
                STOPS.append(f"ladder_gcd fails at q={q}, m={m}, n={n}")
            n_checks += 1
    for k in range(1, 7):
        if photon_count(8 * k, q) != ladder(q, 4 * k) * (q ** (4 * k - 1) + 1):
            STOPS.append(f"photonCount_shtuka fails at p={q}, k={k}")
        n_checks += 1
for P in range(-12, 13):
    for Q in range(-12, 13):
        for n, (u, v) in enumerate(lucas_uv(P, Q, 40)):
            if v * v - (P * P - 4 * Q) * u * u != 4 * Q**n:
                STOPS.append(f"lucas_norm fails at P={P}, Q={Q}, n={n}")
            n_checks += 1
print(f"  {n_checks} checks, stops so far: {len(STOPS)}")
print(f"  photonCount(8, 2) = {photon_count(8, 2)} = R_4(2) * (2^3 + 1) = {ladder(2, 4)} * {2**3 + 1}")


# ---------------------------------------------------------------- A: Goormaghtigh with prime bases, photon counts
def repunit_table(bases, limit):
    """value -> [(x, a)] for a >= 3 and R_a(x) <= limit."""
    tab = {}
    for x in bases:
        a, v = 3, 1 + x + x * x
        while v <= limit:
            tab.setdefault(v, []).append((x, a))
            v = v * x + 1
            a += 1
    return tab


def coincidences(tab):
    """Values reached from at least two distinct bases."""
    out = []
    for v, lst in tab.items():
        if len({x for x, _ in lst}) >= 2:
            out.append((v, sorted(lst)))
    return sorted(out)


print()
print("== A. Photon-ladder coincidences R_a(x) = R_b(y), a, b >= 3, value <= 1e18 ==")
t = time.time()
control = repunit_table(range(2, 10**4 + 1), LIMIT)
ctrl = coincidences(control)
print(f"CONTROL, every integer base 2..1e4: {len(control)} values, {len(ctrl)} coincidences ({time.time() - t:.1f} s)")
for v, lst in ctrl:
    print(f"  {v} = " + " = ".join(f"R_{a}({x})" for x, a in lst))
ctrl_vals = {v for v, _ in ctrl}
if not {31, 8191} <= ctrl_vals:
    STOPS.append("control did not find 31 and 8191")

primes6 = sieve(10**6)
primes4 = [p for p in primes6 if p <= 10**4]
t = time.time()
tab4 = repunit_table(primes4, LIMIT)
co4 = coincidences(tab4)
print(f"PRIMARY, prime bases <= 1e4 ({len(primes4)} primes): {len(tab4)} values, {len(co4)} coincidences "
      f"({time.time() - t:.1f} s)")
for v, lst in co4:
    print(f"  {v} = " + " = ".join(f"R_{a}({x})" for x, a in lst))
t = time.time()
tab6 = repunit_table(primes6, LIMIT)
co6 = coincidences(tab6)
print(f"EXTENSION, prime bases <= 1e6 ({len(primes6)} primes): {len(tab6)} values, {len(co6)} coincidences "
      f"({time.time() - t:.1f} s)")
for v, lst in co6:
    print(f"  {v} = " + " = ".join(f"R_{a}({x})" for x, a in lst))

print()
print("Photon counts photonCount(8k, p), k >= 1, p <= 1e6 prime, value <= 1e18:")
photon = {}
for p in primes6:
    k = 1
    while True:
        v = photon_count(8 * k, p)
        if v > LIMIT:
            break
        if v != ladder(p, 4 * k) * (p ** (4 * k - 1) + 1):
            STOPS.append(f"photonCount_shtuka fails at p={p}, k={k}")
        photon.setdefault(v, []).append((p, k))
        k += 1
n_ph = sum(len(lst) for lst in photon.values())
primes_used = sorted({p for lst in photon.values() for p, _ in lst})
k_max_2 = max(k for lst in photon.values() for p, k in lst if p == 2)
print(f"  {n_ph} photon counts from {len(primes_used)} primes (largest prime {primes_used[-1]}); p = 2 up to k = {k_max_2}")
ph_ph = [(v, lst) for v, lst in photon.items() if len({p for p, _ in lst}) >= 2]
print(f"  (i) photon = photon with different primes: {len(ph_ph)}")
for v, lst in sorted(ph_ph):
    print(f"    {v}: {lst}")
ph_rep = [(v, photon[v], tab6[v]) for v in photon if v in tab6]
print(f"  (ii) photon = R_b(r), r <= 1e6 prime, b >= 3: {len(ph_rep)}")
for v, pl, rl in sorted(ph_rep):
    print(f"    {v}: photon {pl}, repunit {rl}")
print("  smallest photon counts: " + ", ".join(f"{v} (p={lst[0][0]}, k={lst[0][1]})" for v, lst in sorted(photon.items())[:8]))
# outside the proposal (added before the run, reported separately): photon counts against repunits of every integer base
ph_ctrl = [(v, photon[v], control[v]) for v in photon if v in control]
print(f"  (outside the proposal) photon = R_b(x), any integer base 2 <= x <= 1e4, b >= 3: {len(ph_ctrl)}")
for v, pl, rl in sorted(ph_ctrl):
    print(f"    {v}: photon {pl}, repunit {rl}")

a_prime = [v for v, _ in co4] == [31] and [v for v, _ in co6] == [31]
a_photon = not ph_ph and not ph_rep
A_holds = a_prime and a_photon
print(f"A: prime-base solutions only 31: {a_prime}; no photon coincidence: {a_photon}  ->  hypothesis A "
      f"{'holds' if A_holds else 'REFUTED'}")

# ---------------------------------------------------------------- B: Ramanujan-Nagell and relatives
print()
print("== B. |U_n(lambda, q)| = 1 ==")
seq = lucas_uv(1, 2, 10**4)
hits_2 = [n for n, (u, _) in enumerate(seq) if abs(u) == 1]
seq_m = lucas_uv(-1, 2, 10**4)
hits_2m = [n for n, (u, _) in enumerate(seq_m) if abs(u) == 1]
print(f"q = 2, lambda = 1, n <= 1e4: |U_n| = 1 at n = {hits_2}")
print(f"q = 2, lambda = -1, n <= 1e4: |U_n| = 1 at n = {hits_2m}")
for n in hits_2:
    u, v = seq[n]
    print(f"  n = {n:2d}: U_n = {u:3d}, V_n = {v:5d}, V_n^2 + 7 = {v * v + 7} = 2^{(v * v + 7).bit_length() - 1}"
          f" (n + 2 = {n + 2})")
    if v * v + 7 != 2 ** (n + 2):
        STOPS.append(f"nagell_type fails at q=2, lambda=1, n={n}")
want_u = {1: 1, 2: 1, 3: -1, 5: -1, 13: -1}
want_v = {1: 1, 2: -3, 3: -5, 5: 11, 13: -181}
for n in want_u:
    if seq[n] != (want_u[n], want_v[n]):
        STOPS.append(f"nagell_units/nagell_traces fail at n={n}: {seq[n]}")
b1 = hits_2 == [1, 2, 3, 5, 13] and hits_2m == [1, 2, 3, 5, 13]
print(f"(1) set is {{1, 2, 3, 5, 13}} for both signs: {b1}")
# check x^2 + 7 = 2^m directly for m <= 200 (outside the proposal: a direct count, Nagell's theorem cited)
direct = [(math.isqrt(2**m - 7), m) for m in range(3, 201) if math.isqrt(2**m - 7) ** 2 == 2**m - 7]
print(f"  (outside the proposal) x^2 + 7 = 2^m directly, 3 <= m <= 200: (x, m) = {direct}")

t = time.time()
primes100 = [p for p in primes6 if p <= 100]
N_SCAN = 2000
rows = []
b2_ok, b3_ok, b4_ok = True, True, True
for q in primes100:
    L = math.isqrt(4 * q)
    for lam in range(-L, L + 1):
        if lam * lam >= 4 * q:
            continue
        degenerate = lam == 0 or (q, abs(lam)) in {(2, 2), (3, 3)}
        hits = []
        for n, (u, v) in enumerate(lucas_uv(lam, q, N_SCAN)):
            if abs(u) == 1:
                hits.append(n)
                if v * v + (4 * q - lam * lam) != 4 * q**n:
                    b2_ok = False
                    STOPS.append(f"nagell_type fails at q={q}, lambda={lam}, n={n}")
        mx = max(hits)
        if degenerate and hits != [1]:
            b4_ok = False
        if not degenerate and mx > 30:
            b3_ok = False
            STOPS.append(f"non-degenerate hit beyond 30 at q={q}, lambda={lam}: {hits}")
        rows.append((q, lam, degenerate, hits))
print(f"scan: {len(rows)} pairs (q prime <= 100, lambda^2 < 4q), n <= {N_SCAN} ({time.time() - t:.1f} s)")
deg = [r for r in rows if r[2]]
nondeg = [r for r in rows if not r[2]]
print(f"  degenerate pairs: {len(deg)}; hits: " + "; ".join(f"q={q}, lambda={lam}: {h}" for q, lam, _, h in deg[:6])
      + (" ..." if len(deg) > 6 else ""))
print(f"  non-degenerate pairs: {len(nondeg)}; largest hit over all: {max(max(h) for *_, h in nondeg)}")
print("  non-degenerate pairs with a hit at n >= 3 (lambda > 0 shown; U_n(-lambda) = (-1)^(n+1) U_n(lambda)):")
for q, lam, _, h in nondeg:
    if lam > 0 and max(h) >= 3:
        d = 4 * q - lam * lam
        sols = []
        for n in h:
            if n >= 3:
                v = lucas_uv(lam, q, n)[n][1]
                sols.append(f"n={n}: {v * v} + {d} = 4*{q}^{n}")
        print(f"    q = {q:3d}, lambda = {lam:2d}, |D| = {d:3d}: hits {h};  " + "; ".join(sols))
sym_ok = all(
    [r[3] for r in rows if r[0] == q and r[1] == lam] == [r[3] for r in rows if r[0] == q and r[1] == -lam]
    for q, lam, _, _ in rows
)
print(f"  hit sets symmetric under lambda -> -lambda: {sym_ok}")
hist = {}
for *_, h in nondeg:
    hist[max(h)] = hist.get(max(h), 0) + 1
print(f"  largest hit per non-degenerate pair, histogram: {dict(sorted(hist.items()))}")
print(f"(2) every hit has V^2 + |D| = 4 q^n: {b2_ok}; (3) non-degenerate max <= 30: {b3_ok}; "
      f"(4) degenerate hits only at n = 1: {b4_ok}")
B_holds = b1 and b2_ok and b3_ok and b4_ok
print(f"B: hypothesis {'holds' if B_holds else 'REFUTED'} (refutation criterion is (1) alone: {'not met' if b1 else 'MET'})")

print()
print(f"STOPS: {STOPS if STOPS else 'none'}")
verdict = "positive" if (A_holds and b1 and not STOPS) else "negative"
print(f"VERDICT (A and B(1), no stop): {verdict}")
print(f"wall time {time.time() - T0:.1f} s")
