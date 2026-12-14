# hecke_gauge (2026-12-14). Tom: "put it all in the tree".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_hecke_gauge/RUN.md):
#   QUESTION: The Lean module RH.HeckeGauge proves the Kazakov-Migdal determinant on the cycles C_1 and C_2 only, at
#   diagonal torus links. Does det(M - uA_U) = ((1 - r)^2 letter(r, theta_H))^2 with r = u^n hold on every cycle C_n,
#   n = 1..8, for arbitrary (non-diagonal) SU(2) links U_e, theta_H the class angle of the holonomy round the cycle, and
#   is it the extended Ihara determinant det(1 - uW_U) (Matsuura-Ohta (2.11) with n_E = n_V)? Second, the 2D strip gap
#   per plaquette of the Hecke weight, log(3q), against the Wilson weight's -log c_2(beta*(q)) at the class-gauge
#   coupling beta*(q).
#   HYPOTHESIS: on every C_n, n <= 8, at 24 random SU(2) link sets and u in (0, 1) (including u = q^{-1/n},
#   q = 2, 3, 5, 7), both determinants equal ((1 - u^n)^2 letter(u^n, theta_H))^2 to relative error 1e-9. Context, not
#   the claim: the Hecke gap log(3q) is larger than Wilson's at beta*(q) at q = 2, 3, 5, 7, 11, 13.
#   REFUTES: any (n, links, u) with relative error > 1e-9 in either determinant. Stop (a Lean statement contradicted):
#   the C_1 or C_2 torus determinant differs from its closed form beyond 1e-12; the partial-sum identity or the HasSum
#   limit of the character expansion fails beyond 1e-20; a normalised coefficient by quadrature differs from
#   q^{-j}/(2j+1) (even) or 0 (odd) beyond 1e-20, or one with k >= 1 exceeds c_2; the swing endpoints, coth^2 eta,
#   tanh K = 1/q, the rates max(kappa, a^2) = kappa = sech^2 eta, the decay rate (log cosh eta when (q+1)^2 <= 8q,
#   log 2 / 2 otherwise), the Ihara-Bass factorisation, the pole hopping 1/(q+1), the cusp bound or the rank-2 vacuum
#   fail beyond 1e-20.
# Run: sage -python compute/sage/hecke_gauge/hecke_gauge.py > compute/receipts/2026-12-14_hecke_gauge/log.txt
import time

import mpmath as mp
import numpy as np

mp.mp.dps = 40
T0 = time.time()
rng = np.random.default_rng(20261214)
STOPS = []


def stop(msg):
    STOPS.append(msg)
    print("STOP:", msg)


def letter(r, t):
    return 1 - 2 * r * np.cos(2 * t) + r * r


# ---------------------------------------------------------------- 1. Kazakov-Migdal on C_n, general links
def random_su2():
    a = rng.normal(size=4)
    a /= np.linalg.norm(a)
    return np.array([[a[0] + 1j * a[1], a[2] + 1j * a[3]], [-a[2] + 1j * a[3], a[0] - 1j * a[1]]])


def km_det(links, u):
    """det(M - u A) on the cycle C_n, n = len(links), edge e: e -> e+1 mod n, X_e = U_e (x) conj(U_e)."""
    n = len(links)
    K = 4
    X = [np.kron(U, U.conj()) for U in links]
    M = np.zeros((K * n, K * n), complex)
    for v in range(n):
        M[K * v:K * v + K, K * v:K * v + K] += (1 + u * u) * np.eye(K)  # tuning 1 + (deg - 1) u^2, deg = 2
    for e in range(n):
        s, t = e, (e + 1) % n
        M[K * s:K * s + K, K * t:K * t + K] -= u * X[e]  # A(s, t) += X_e
        M[K * t:K * t + K, K * s:K * s + K] -= u * np.linalg.inv(X[e])  # A(t, s) += X_e^{-1}
    return np.linalg.det(M)


def ihara_det(links, u):
    """det(1 - u W) with the non-backtracking edge matrix of Matsuura-Ohta (2.9) on C_n."""
    n = len(links)
    K = 4
    X = [np.kron(U, U.conj()) for U in links]
    # directed edges: (e, +1) runs s -> t with X_e, (e, -1) runs t -> s with X_e^{-1}
    darts = [(e, +1) for e in range(n)] + [(e, -1) for e in range(n)]

    def ends(d):
        e, o = d
        s, t = e, (e + 1) % n
        return (s, t) if o == 1 else (t, s)

    def transport(d):
        e, o = d
        return X[e] if o == 1 else np.linalg.inv(X[e])

    D = len(darts)
    W = np.zeros((K * D, K * D), complex)
    for a, da in enumerate(darts):
        for b, db in enumerate(darts):
            if ends(da)[1] == ends(db)[0] and not (db[0] == da[0] and db[1] == -da[1]):
                W[K * a:K * a + K, K * b:K * b + K] = transport(da)
    return np.linalg.det(np.eye(K * D) - u * W)


def holonomy_angle(links):
    H = np.eye(2, dtype=complex)
    for U in links:
        H = H @ U
    c = np.clip(np.trace(H).real / 2, -1, 1)
    return np.arccos(c)


print("== 1. Kazakov-Migdal on C_n with random SU(2) links: det(M - uA) and det(1 - uW) against ((1-u^n)^2 letter)^2")
worst_km = 0.0
worst_ih = 0.0
rows = 0
for n in range(1, 9):
    us = [q ** (-1.0 / n) for q in (2, 3, 5, 7)] + list(rng.uniform(0.05, 0.95, size=20))
    wkm = 0.0
    wih = 0.0
    for u in us:
        links = [random_su2() for _ in range(n)]
        th = holonomy_angle(links)
        r = u ** n
        target = ((1 - r) ** 2 * letter(r, th)) ** 2
        dk = km_det(links, u)
        di = ihara_det(links, u)
        ek = abs(dk - target) / abs(target)
        ei = abs(di - target) / abs(target)
        wkm = max(wkm, ek)
        wih = max(wih, ei)
        rows += 1
    worst_km = max(worst_km, wkm)
    worst_ih = max(worst_ih, wih)
    print(f"  n = {n}: 24 link sets, max rel error  det(M - uA): {wkm:.2e}   det(1 - uW): {wih:.2e}")
print(f"  all {rows} cases: max rel error KM {worst_km:.2e}, Ihara {worst_ih:.2e}; hypothesis tolerance 1e-9")
HYP_KM = worst_km <= 1e-9 and worst_ih <= 1e-9

print("== 1b. The Lean instances: C_1 torus (r = u), C_2 torus with link angles a, b (r = u^2)")


def torus(t):
    return np.diag([np.exp(1j * t), np.exp(-1j * t)])


w1 = 0.0
for u in (0.5, 1 / 3, 0.2, 0.9):
    for t in (0.0, 0.3, 1.2, np.pi / 2, 2.9):
        w1 = max(w1, abs(km_det([torus(t)], u) - ((1 - u) ** 2 * letter(u, t)) ** 2))
        for a in (0.1, 1.0):
            w1 = max(w1, abs(km_det([torus(a), torus(t)], u) - ((1 - u * u) ** 2 * letter(u * u, a + t)) ** 2))
print(f"  max |det - closed form| over the C_1 and C_2 torus cases: {w1:.2e}")
if w1 > 1e-12:
    stop("C_1 / C_2 torus determinant")

# ---------------------------------------------------------------- 2. the character expansion and coefficients


def chi(k, t):
    return mp.fsum(mp.cos((k - 2 * j) * t) for j in range(k + 1))


def mletter(r, t):
    return 1 - 2 * r * mp.cos(2 * t) + r * r


print("== 2. w = (1 + r)/letter = sum_j r^j chi_{2j}: the partial-sum identity and the limit")
wid = mp.mpf(0)
wlim = mp.mpf(0)
for r in (mp.mpf(1) / 2, mp.mpf(1) / 3, mp.mpf(1) / 7, mp.mpf("-0.6")):
    for t in (mp.mpf(0), mp.mpf("0.3"), mp.pi / 2, mp.mpf("1.1"), mp.mpf("2.5"), mp.pi):
        S = mp.mpf(0)
        for N in range(0, 12):
            S += r ** N * chi(2 * N, t)
            lhs = mletter(r, t) * S
            rhs = 1 + r - r ** (N + 1) * chi(2 * N + 2, t) + r ** (N + 2) * chi(2 * N, t)
            wid = max(wid, abs(lhs - rhs))
        Sfull = mp.fsum(r ** j * chi(2 * j, t) for j in range(600))
        wlim = max(wlim, abs(Sfull - (1 + r) / mletter(r, t)))
print(f"  partial-sum identity, N = 0..11: max error {mp.nstr(wid, 3)}; 600-term sum against (1+r)/letter: max {mp.nstr(wlim, 3)}")
if wid > mp.mpf("1e-20") or wlim > mp.mpf("1e-20"):
    stop("character expansion")


def plancherel(q, t):
    r = mp.mpf(1) / q
    return 2 / mp.pi * mp.sin(t) ** 2 * (1 + r) / mletter(r, t)


print("== 2b. normalised coefficients <chi_k>/(k+1) by quadrature, k = 0..12")
wc = mp.mpf(0)
for q in (2, 3, 5, 7):
    cs = []
    for k in range(13):
        I = mp.quad(lambda t: chi(k, t) * plancherel(q, t), [0, mp.pi / 4, mp.pi / 2, 3 * mp.pi / 4, mp.pi])
        c = I / (k + 1)
        target = (mp.mpf(1) / q) ** (k // 2) / (k + 1) if k % 2 == 0 else mp.mpf(0)
        wc = max(wc, abs(c - target))
        cs.append(c)
    top = max(range(1, 13), key=lambda k: cs[k])
    print(f"  q = {q}: c_2 = {mp.nstr(cs[2], 10)} (1/(3q) = {mp.nstr(mp.mpf(1) / (3 * q), 10)}), argmax_(k>=1) c_k = {top}, "
          f"c_4 = {mp.nstr(cs[4], 8)}, c_6 = {mp.nstr(cs[6], 8)}")
    if top != 2:
        stop(f"top coefficient not at k = 2 for q = {q}")
print(f"  max |c_k - q^(-k/2)/(k+1) or 0| = {mp.nstr(wc, 3)}")
if wc > mp.mpf("1e-20"):
    stop("normalised coefficients")


def r1(b):
    return mp.besseli(2, 2 * b) / mp.besseli(1, 2 * b)


print("== 2c. 2D strip gap per plaquette: Hecke log(3q) against Wilson -log c_2(beta*(q)), c_k = I_{k+1}(2b)/I_1(2b)")
print("   q   beta*(q)        Wilson c_2     Wilson gap/L   Hecke c_2     Hecke gap/L")
for q in (2, 3, 5, 7, 11, 13):
    s = 1 / mp.cosh(mp.log(q) / 2)
    lo, hi = mp.mpf(0), mp.mpf(200)
    for _ in range(200):
        mid = (lo + hi) / 2
        if r1(mid) < s:
            lo = mid
        else:
            hi = mid
    b = (lo + hi) / 2
    w2 = mp.besseli(3, 2 * b) / mp.besseli(1, 2 * b)
    print(f"  {q:2d}  {mp.nstr(b, 10):>12}  {mp.nstr(w2, 8):>12}  {mp.nstr(-mp.log(w2), 8):>12}  "
          f"{mp.nstr(mp.mpf(1) / (3 * q), 8):>12}  {mp.nstr(mp.log(3 * q), 8):>12}")

# ---------------------------------------------------------------- 3. class-route rates
print("== 3. rates: max(kappa, a^2) with a = 1/(3q), kappa = 4q/(q+1)^2; decay = -1/2 log max(rate, 1/2)")
wr = mp.mpf(0)
for q in (2, 3, 5, 7, 11, 13):
    q = mp.mpf(q)
    eta = mp.log(q) / 2
    k = 4 * q / (q + 1) ** 2
    a2 = (1 / (3 * q)) ** 2
    rate = max(k, a2)
    dec = -mp.log(max(rate, mp.mpf(1) / 2)) / 2
    want = mp.log(mp.cosh(eta)) if (q + 1) ** 2 <= 8 * q else mp.log(2) / 2
    wr = max(wr, abs(rate - 1 / mp.cosh(eta) ** 2), abs(dec - want))
    if a2 > k:
        stop("a^2 > kappa")
    print(f"  q = {int(q):2d}: kappa = {mp.nstr(k, 8)}  a^2 = {mp.nstr(a2, 6)}  decay = {mp.nstr(dec, 8)}  "
          f"log cosh eta = {mp.nstr(mp.log(mp.cosh(eta)), 8)}  ({'kappa >= 1/2' if k >= 0.5 else 'floor 1/2 binds'})")
print(f"  max error against sech^2 eta and the decay formula: {mp.nstr(wr, 3)}")
if wr > mp.mpf("1e-20"):
    stop("rates")

# ---------------------------------------------------------------- 4. swing
print("== 4. swing of w = mu_q/Haar over 4001 angles; coth^2 eta; tanh K = 1/q")
ws = mp.mpf(0)
for q in (2, 3, 5, 7, 13):
    q = mp.mpf(q)
    r = 1 / q
    vals = [(1 + r) / mletter(r, mp.pi * i / 4000) for i in range(4001)]
    lo, hi = min(vals), max(vals)
    eta = mp.log(q) / 2
    K = mp.log(1 / mp.tanh(eta)) / 2
    errs = [abs(lo - q / (q + 1)), abs(hi - q * (q + 1) / (q - 1) ** 2), abs(hi / lo - 1 / mp.tanh(eta) ** 2),
            abs(mp.tanh(K) - r), abs(hi / lo - mp.exp(4 * K))]
    ws = max(ws, max(errs))
    print(f"  q = {int(q):2d}: min = {mp.nstr(lo, 10)}  max = {mp.nstr(hi, 10)}  max/min = {mp.nstr(hi / lo, 10)}  "
          f"K = {mp.nstr(K, 10)}  tanh K = {mp.nstr(mp.tanh(K), 10)}")
print(f"  max error: {mp.nstr(ws, 3)}")
if ws > mp.mpf("1e-20"):
    stop("swing")

# ---------------------------------------------------------------- 1c. Ihara-Bass, pole, cusp bound; 5. rank-2 vacuum
print("== 1c. Ihara-Bass in the hopping variable, the pole, the cusp bound; 5. the rank-2 vacuum")
wi = mp.mpf(0)
for _ in range(200):
    q = mp.mpf(rng.uniform(1.01, 20))
    u = mp.mpf(rng.uniform(-2, 2))
    lam = mp.mpf(rng.uniform(-10, 10))
    z = u / (1 + q * u * u)
    wi = max(wi, abs((1 - u * lam + q * u * u) - (1 + q * u * u) * (1 - z * lam)))
    p = 1 / q
    wi = max(wi, abs(p / (1 + q * p * p) - 1 / (q + 1)), abs(1 - p * (q + 1) + q * p * p))
    lr = mp.mpf(rng.uniform(-1, 1)) * 2 * mp.sqrt(q)
    if 1 - p * lr + q * p * p < (mp.sqrt(q) - 1) ** 2 / q - mp.mpf("1e-30"):
        stop("cusp bound")
    eta = mp.log(q) / 2
    wi = max(wi, abs(q ** 2 + q + 1 - q * (1 + 2 * mp.cosh(2 * eta))))
print(f"  200 random (q, u, lambda): max error {mp.nstr(wi, 3)}")
if wi > mp.mpf("1e-20"):
    stop("Ihara-Bass / pole / vacuum")

print()
print(f"HYPOTHESIS (C_n, n <= 8, general links, both determinants): {'holds' if HYP_KM else 'REFUTED'}")
print(f"STOPS: {len(STOPS)} {STOPS}")
print(f"wall time {time.time() - T0:.1f} s")
