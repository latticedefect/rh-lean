# Quick test (scratch, not a receipt): our codes against light, and the speed of light counted in golden rungs.
# Tom 2026-11-22: "okay what about our codes vs. light and the speed of light in a phi base".
# A. Each doubly-even self-dual binary code (Hamming 8, e8+e8 and d16+ at 16, Golay and Hamming^3 at 24, RM(2,5) at 32, the
#    extended QR code at 48) gets Duursma's zeta function Z(T) = P(T) / ((1 - T)(1 - 2T)): the denominator is the photon pair
#    (alpha, beta) = (q, 1) at q = 2; the roots of P are the code's matter. Here: P from the weight enumerator (Duursma's MDS
#    decomposition), the moduli of its roots against 1/sqrt 2 (Duursma's Riemann hypothesis for the code), and the matter values
#    lambda = alpha + conj(alpha), alpha = 1/T, against the Ramanujan edge 2 sqrt 2.
# B. Construction A: the code's lattice (C + 2Z^n)/sqrt 2 has theta series E_{n/2} (the light, the same for every code of that
#    length) plus a cusp form (the matter). Here: theta minus E_{n/2} to q^6, for n = 8, 16, 24.
# C. Golden rungs: rapidity counted in log(phi) (RH.GoldenRungs). The velocity of k rungs, tanh(k log phi), against Fibonacci
#    and Lucas numbers; the photon's rapidity, touch(q) = (1/2) log q, in rungs for q = 2, 4, 5, 9 and at the scale phi^2.
#    The speed of light is 1 in every frame (CodesLight.lean: light_one_step, light_constant_in_rungs); tanh(touch) is the
#    hole's surface gravity times p (tanh_touch_eq_surface_gravity), not a speed.
# Run: python3 <this file>   (numpy)
import math, itertools
from fractions import Fraction as Fr
import numpy as np


def span(gens, n):
    words = np.zeros(1, dtype=np.uint64)
    for g in gens:
        v = np.uint64(int(''.join(map(str, g)), 2))
        words = np.concatenate([words, words ^ v])
    return words


def popcount(a):
    a = a.copy(); c = np.zeros(a.shape, dtype=np.int64)
    tab = np.array([bin(i).count('1') for i in range(256)], dtype=np.int64)
    for _ in range(8):
        c += tab[(a & np.uint64(255)).astype(np.int64)]; a >>= np.uint64(8)
    return c


def enumerator(gens, n):
    w = span(gens, n)
    assert len(np.unique(w)) == len(w), "generators independent"
    cnt = np.bincount(popcount(w), minlength=n + 1)
    return [int(x) for x in cnt]


def hamming8():
    return [[1, 1, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1]]


def direct(*codes):
    n = sum(len(c[0]) for c in codes); out, off = [], 0
    for c in codes:
        for g in c:
            out.append([0] * off + g + [0] * (n - off - len(g)))
        off += len(c[0])
    return out


def d16plus():
    g = [[1 if j in (2 * i, 2 * i + 1, 2 * i + 2, 2 * i + 3) else 0 for j in range(16)] for i in range(7)]
    return g + [[j % 2 for j in range(16)]]


def qr_ext(p):  # extended quadratic-residue code of prime length p (p = -1 mod 8)
    Q = {(x * x) % p for x in range(1, p)}
    base = [1 if (j == 0 or j in Q) else 0 for j in range(p)]
    rows = [[base[(j - s) % p] for j in range(p)] for s in range(p)]
    # row-reduce over GF(2) to a basis, then extend by parity
    M = [r[:] for r in rows]; basis = []; col = 0
    for c in range(p):
        piv = next((i for i in range(len(M)) if M[i][c] == 1 and all(M[i][cc] == 0 for cc in range(c)) ), None)
        piv = next((i for i, r in enumerate(M) if r[c] == 1 and i >= len(basis)), None)
        if piv is None:
            continue
        M[len(basis)], M[piv] = M[piv], M[len(basis)]
        for i in range(len(M)):
            if i != len(basis) and M[i][c] == 1:
                M[i] = [a ^ b for a, b in zip(M[i], M[len(basis)])]
        basis.append(M[len(basis)])
    basis = [r for r in M[:len(basis)]]
    ext = [r + [sum(r) % 2] for r in basis]
    # the extended QR code also contains the all-ones word when p = -1 mod 8
    ones = [1] * (p + 1)
    return ext + [ones] if len(ext) < (p + 1) // 2 else ext


def rm25():  # Reed-Muller RM(2,5): monomials of degree <= 2 in 5 variables on F_2^5
    pts = list(itertools.product([0, 1], repeat=5))
    gens = [[1] * 32]
    gens += [[x[i] for x in pts] for i in range(5)]
    gens += [[x[i] * x[j] for x in pts] for i in range(5) for j in range(i + 1, 5)]
    return gens


def mds(n, d, q=2):  # formal weight distribution of an [n, n - d + 1, d] MDS code over F_q
    A = [Fr(0)] * (n + 1); A[0] = Fr(1)
    for w in range(d, n + 1):
        A[w] = Fr(math.comb(n, w) * (q - 1) * sum((-1) ** j * math.comb(w - 1, j) * q ** (w - d - j) for j in range(w - d + 1)))
    return A


def duursma(A, n, q=2):
    d = next(w for w in range(1, n + 1) if A[w])
    r = n - 2 * d + 2  # self-dual: d_perp = d
    Ms = [mds(n, d + i, q) for i in range(r + 1)]
    # A_w = sum_i p_i M_{n, d+i}(w), w = d .. n; solve on w = d .. d + r, check the rest
    rows = [[Ms[i][w] for i in range(r + 1)] + [Fr(A[w])] for w in range(d, d + r + 1)]
    m = len(rows)
    for c in range(m):
        piv = next(i for i in range(c, m) if rows[i][c] != 0)
        rows[c], rows[piv] = rows[piv], rows[c]
        rows[c] = [x / rows[c][c] for x in rows[c]]
        for i in range(m):
            if i != c and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[c])]
    p = [rows[i][-1] for i in range(m)]
    ok = all(sum(p[i] * Ms[i][w] for i in range(r + 1)) == A[w] for w in range(d, n + 1))
    return d, p, ok


def theta_constA(A, n, N=7):  # theta series of (C + 2Z^n)/sqrt 2 to q^(N-1), from the weight enumerator, in q = e^{2 pi i tau}
    # one coordinate: even part sum_{m even} q^{m^2/4}... with norm (x.x)/2 for x in C + 2Z^n: coordinate in 2Z gives q^{(2a)^2/4}=q^{a^2},
    # coordinate in 1 + 2Z gives q^{(2a+1)^2/4}; use exponents in quarters
    Nq = 4 * N
    e = np.zeros(Nq, dtype=object); o = np.zeros(Nq, dtype=object)
    for a in range(-10, 11):
        if (2 * a) ** 2 < Nq: e[(2 * a) ** 2] += 1
        if (2 * a + 1) ** 2 < Nq: o[(2 * a + 1) ** 2] += 1
    def mul(u, v):
        out = np.zeros(Nq, dtype=object)
        for i in range(Nq):
            if u[i]:
                for j in range(Nq - i):
                    if v[j]: out[i + j] += u[i] * v[j]
        return out
    powe = [np.eye(1, Nq, 0, dtype=object)[0]]; powo = [np.eye(1, Nq, 0, dtype=object)[0]]
    for _ in range(n):
        powe.append(mul(powe[-1], e)); powo.append(mul(powo[-1], o))
    th = np.zeros(Nq, dtype=object)
    for w in range(n + 1):
        if A[w]: th += A[w] * mul(powe[n - w], powo[w])
    assert all(th[i] == 0 for i in range(Nq) if i % 4), "doubly even: integral exponents"
    return [int(th[4 * m]) for m in range(N)]


def eisenstein(k, N=7):
    from fractions import Fraction
    B = {4: Fraction(-1, 30), 8: Fraction(-1, 30), 12: Fraction(691, -2730), 16: Fraction(-3617, 510), 24: Fraction(-236364091, 2730)}[k]
    c = -2 * k / B
    return [Fraction(1)] + [c * sum(dd ** (k - 1) for dd in range(1, m + 1) if m % dd == 0) for m in range(1, N)]


print("A. Duursma's zeta for our codes: photon (1 - T)(1 - 2T) at q = 2, matter = roots of P")
codes = [("Hamming e8", hamming8(), 8), ("e8 + e8", direct(hamming8(), hamming8()), 16), ("d16+", d16plus(), 16),
         ("Golay (QR 23)", qr_ext(23), 24), ("e8^3", direct(hamming8(), hamming8(), hamming8()), 24), ("RM(2,5)", rm25(), 32),
         ("QR 47", qr_ext(47), 48)]
res = {}
for name, gens, n in codes:
    A = enumerator(gens, n)
    assert sum(A) == 2 ** (n // 2), (name, sum(A))
    assert all(A[w] == 0 for w in range(n + 1) if w % 4), (name, "doubly even")
    d, p, ok = duursma(A, n)
    coeffs = [float(x) for x in p]
    roots = np.roots(coeffs[::-1]) if len(p) > 1 else np.array([])
    mods = sorted(abs(roots) * math.sqrt(2)) if len(roots) else []
    alphas = 1 / roots if len(roots) else []
    # pair each alpha = 1/T with its functional-equation partner q/alpha (= conj alpha on the circle): lambda = alpha + 2/alpha
    lams = sorted(set(round(float((a + 2 / a).real), 6) for a in alphas))
    assert all(abs((a + 2 / a).imag) < 1e-6 for a in alphas)
    res[name] = (n, d, A, p, mods, lams)
    print(f"  {name:14s} n={n:2d} d={d:2d} enumerator {[ (w, A[w]) for w in range(n + 1) if A[w] ]}")
    print(f"     P(T) = {' + '.join(str(x) + ('' if i == 0 else ' T^' + str(i)) for i, x in enumerate(p))}  (decomposition exact: {ok})")
    print(f"     |root| * sqrt 2 = {[round(x, 12) for x in mods]}")
    band = [x for x in lams if abs(x) > 2 * math.sqrt(2) + 1e-9]
    print(f"     matter values lambda = alpha + 2/alpha (edge 2 sqrt 2 = {2 * math.sqrt(2):.6f}, photon q + 1 = 3): {lams}")
    print(f"     in the band between the edge and the photon: {band if band else 'none'}")

print("\nB. Construction A: theta = E_{n/2} (light) + cusp (matter), coefficients of q^0..q^6")
for name in ("Hamming e8", "e8 + e8", "d16+", "Golay (QR 23)", "e8^3"):
    n, d, A, *_ = res[name]
    th = theta_constA(A, n)
    E = eisenstein(n // 2)
    diff = [Fr(th[m]) - E[m] for m in range(len(th))]
    print(f"  {name:14s} theta {th}")
    print(f"     theta - E_{n // 2}: {[str(x) for x in diff]}")
    if n == 24:
        tau = [0, 1, -24, 252, -1472, 4830, -6048]
        c = diff[1]
        print(f"     = c * Delta with c = roots - 65520/691 = {th[1]} - 65520/691 = {c} : {all(diff[m] == c * tau[m] for m in range(7))}")

print("\nC. Golden rungs: rapidity in units of log phi")
phi = (1 + 5 ** 0.5) / 2; F = [0, 1]; L = [2, 1]
for _ in range(12): F.append(F[-1] + F[-2]); L.append(L[-1] + L[-2])
for k in range(1, 9):
    v = math.tanh(k * math.log(phi))
    form = 5 ** 0.5 * F[k] / L[k] if k % 2 == 0 else L[k] / (5 ** 0.5 * F[k])
    print(f"  k={k}: tanh(k log phi) = {v:.12f}; {'sqrt5 F_k/L_k' if k % 2 == 0 else 'L_k/(sqrt5 F_k)'} = {form:.12f}; 1 - v = {1 - v:.3e}")
for name, qq in (("codes, q = 2", 2), ("tower probe (2), q = 4", 4), ("ramified sqrt5, q = 5", 5), ("level prime 3, q = 9", 9), ("scale phi^2", phi ** 2)):
    t = 0.5 * math.log(qq)
    print(f"  {name:24s} touch = {t:.6f}, in rungs {t / math.log(phi):.6f}, tanh(touch) = (q-1)/(q+1) = {math.tanh(t):.6f} (the hole's surface gravity times p, not a speed)")
