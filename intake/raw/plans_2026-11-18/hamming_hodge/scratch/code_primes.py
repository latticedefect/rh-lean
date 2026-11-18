"""code_primes (quick test, 2026-11-18; Tom: "Code on prime data"): the extended Hamming code put on the prime data.

The code RM(1,3) lives on the 8 points of AG(3, 2); those are the squarefree divisors d of 30 = 2 * 3 * 5 through
their exponent vectors (the cell {2, 3, 5}); its 14 weight-4 words are the affine planes of that cube. Each d gets an
even window b_d = phi(w - log d) + phi(w + log d) (d > 1), b_1 = sqrt 2 phi, phi a narrow bump (1 - (w/delta)^2)^K
with int phi^2 = 1/2, so ||b_d|| = 1. The level x = 940 holds log 30 + delta inside [-log x / 2, log x / 2].
The Weil form is the record's (Definitions/Def_RH_Thesis_WeilForm.lean):
  W_x(g) = 2 M0(g)^2 + (1/pi) int_0^inf ghat(tau)^2 k(tau) dtau - 2 sum_{n <= x} Lambda(n) n^{-1/2} A_g(log n),
k(tau) = Re psi(1/4 + i tau/2) - log pi, A_g(t) = int g(w) g(w + t) dw, M0(g) = int g(w) e^{-w/2} dw.
Its prime side couples b_d, b_e at lags log d +- log e; by construction the cube's edges d -> p d (p = 2, 3, 5) hit
log p exactly. Question (ym_gap's pole-paid form): is the pole-free part A = arch - 2 prime on the 8-cell a nonnegative
combination of squares of the code's forms (with the 8 unit forms) plus a multiple of M0^2 of either sign?
Measured, relative Frobenius residual of the nonnegative least-squares fit:
  the arithmetic labelling (d <-> its exponent vector) against all 30 inequivalent labellings of the code on the cell;
  controls: random families of 14 four-sets + full set (+ units); arch only (primes removed); primes x 1.01;
  the 120 roots of the code's E8 (Construction A) against random vectors of the same norm.
Floats, a quick test, not a receipt.  Usage (repo root): sage -python .../code_primes.py
"""
import itertools, math, sys
import numpy as np
from scipy.optimize import nnls
from scipy.special import psi

rng = np.random.default_rng(20261118)
DIVS = [1, 2, 3, 5, 6, 10, 15, 30]
EXP = {d: tuple(int(d % p == 0) for p in (2, 3, 5)) for d in DIVS}
X = 940
DELTA = 0.02
K = 8

def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0
LAM = [(n, mangoldt(n)) for n in range(2, X + 1)]
LAM = [(n, l) for n, l in LAM if l > 0]

# the bump, normalised int phi^2 = 1/2
u, wu = np.polynomial.legendre.leggauss(400)
u, wu = u * DELTA, wu * DELTA
phi_raw = (1 - (u / DELTA) ** 2) ** K
norm = math.sqrt(0.5 / np.sum(wu * phi_raw ** 2))
phi = phi_raw * norm
def phi_at(w): return np.where(np.abs(w) < DELTA, norm * (1 - (np.clip(w, -DELTA, DELTA) / DELTA) ** 2) ** K, 0.0)
def Phi(s):                                     # int phi(v) phi(v + s) dv
    s = np.atleast_1d(s)
    return np.array([np.sum(wu * phi * phi_at(u + si)) if abs(si) < 2 * DELTA else 0.0 for si in s])
m0 = float(np.sum(wu * phi * np.cosh(u / 2)))   # int phi e^{-w/2} = int phi cosh(w/2), phi even

t = {d: math.log(d) for d in DIVS}
# each window as a list of (weight, centre)
parts = {d: ([(math.sqrt(2), 0.0)] if d == 1 else [(1.0, t[d]), (1.0, -t[d])]) for d in DIVS}

# pole moments
M0 = np.array([sum(c * math.exp(-s / 2) * m0 for c, s in parts[d]) for d in DIVS])
# arch part: ghat_d(tau) = sum c cos(tau s) phihat(tau)
TMAX, H = 400.0 / DELTA, 0.01
tau = np.arange(H / 2, TMAX, H)
phihat = np.zeros_like(tau)
for j in range(0, len(tau), 20000):
    tt = tau[j:j + 20000]
    phihat[j:j + 20000] = np.cos(np.outer(tt, u)) @ (wu * phi)
kk = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
ghat = np.array([sum(c * np.cos(tau * s) for c, s in parts[d]) * phihat for d in DIVS])
ARCH = (ghat * (kk * H / math.pi)) @ ghat.T
# prime part: sum_n Lambda(n)/sqrt n * (int b_d(w) b_e(w + log n) dw), symmetrised
def cross(d, e, L):                             # int b_d(w) b_e(w + L) dw
    return sum(c1 * c2 * Phi(L - s2 + s1)[0] for c1, s1 in parts[d] for c2, s2 in parts[e])
PRIME = np.zeros((8, 8)); HITS = {}
for i, d in enumerate(DIVS):
    for j, e in enumerate(DIVS):
        tot = 0.0
        for n, l in LAM:
            L = math.log(n)
            if min(abs(L - s2 + s1) for _, s1 in parts[d] for _, s2 in parts[e]) >= 2 * DELTA: continue
            v = cross(d, e, L)
            if v != 0.0:
                tot += l / math.sqrt(n) * v
                HITS.setdefault((min(d, e), max(d, e)), set()).add(n)
        PRIME[i, j] = tot
PRIME = (PRIME + PRIME.T) / 2

iu = np.triu_indices(8)
def vec(M): return M[iu] * np.where(iu[0] == iu[1], 1.0, math.sqrt(2.0))
P0 = np.outer(M0, M0) / (M0 @ M0)
def fit(M, forms):
    A = np.array([vec(np.outer(l, l)) for l in forms] + [vec(P0), -vec(P0)]).T
    a, r = nnls(A, vec(M)); return r / np.linalg.norm(vec(M)), a

def code_axes():                                 # affine planes of F_2^3 as sets of divisor indices
    pts = [EXP[d] for d in DIVS]
    planes = []
    for a in itertools.product((0, 1), repeat=3):
        if a == (0, 0, 0): continue
        for b in (0, 1):
            planes.append([i for i, x in enumerate(pts) if (sum(ai * xi for ai, xi in zip(a, x)) % 2) == b])
    return planes + [list(range(8))]
CODE = code_axes()
assert len(CODE) == 15 and all(len(S) == 4 for S in CODE[:14])
UNITS = [np.eye(8)[i] for i in range(8)]
def ind(S, perm=None):
    l = np.zeros(8)
    for i in S: l[perm[i] if perm else i] = 1.0
    return l
def code_forms(perm=None): return [ind(S, perm) for S in CODE] + UNITS

def e8_roots(perm=None):
    rs = [math.sqrt(2) * UNITS[i] for i in range(8)]
    for S in CODE[:14]:
        for signs in itertools.product((1, -1), repeat=3):
            v = np.zeros(8); v[S[0]] = 1
            for q, s in zip(S[1:], signs): v[q] = s
            rs.append(v / math.sqrt(2))
    if perm: rs = [r[np.argsort(perm)] for r in rs]
    return rs

def main():
    A = ARCH - 2 * PRIME
    W = A + 2 * np.outer(M0, M0)
    print(f"# code_primes quick test: x = {X}, delta = {DELTA}, K = {K}, tau up to {TMAX:.0f} step {H}")
    print("divisors", DIVS, "exponents", [EXP[d] for d in DIVS])
    print("prime hits (pair: prime powers n with a lag within 2 delta):")
    for k in sorted(HITS): print("  ", k, sorted(HITS[k]))
    print("arch diag", np.array2string(np.diag(ARCH), precision=4))
    print("prime matrix\n", np.array2string(PRIME, precision=4, suppress_small=True))
    print("full Weil form W eigenvalues", np.array2string(np.linalg.eigvalsh(W), precision=5))
    Q, _ = np.linalg.qr(np.column_stack([M0 / np.linalg.norm(M0), np.eye(8)]))
    print("photon-free eigenvalues of A", np.array2string(np.linalg.eigvalsh(Q[:, 1:8].T @ A @ Q[:, 1:8]), precision=5))
    r0, a0 = fit(A, code_forms())
    print(f"code (arithmetic labelling) + units: residual {r0:.4e}")
    print("  weights (15 words, 8 units, payment +, -):", np.array2string(a0, precision=3))
    vals = {}
    for perm in itertools.permutations(range(8)):
        r = round(fit(A, code_forms(perm))[0], 10)
        vals[r] = vals.get(r, 0) + 1
    rs = sorted(vals)
    rank = rs.index(round(r0, 10)) + 1
    print(f"  over all 40320 labellings: {len(rs)} values, arithmetic one ranks {rank}; best {rs[0]:.4e}, "
          f"median {rs[len(rs)//2]:.4e}, worst {rs[-1]:.4e}")
    NR = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rr = []
    for _ in range(NR):
        fam = set()
        while len(fam) < 14: fam.add(tuple(sorted(rng.choice(8, 4, replace=False))))
        rr.append(fit(A, [ind(S) for S in fam] + [np.ones(8)] + UNITS)[0])
    rr = np.array(rr)
    print(f"random families + units x {NR}: median {np.median(rr):.4e}, min {rr.min():.4e}, fraction <= code {np.mean(rr <= r0):.3f}")
    ra = fit(ARCH, code_forms())[0]; rp = fit(ARCH - 2.02 * PRIME, code_forms())[0]
    print(f"controls, code + units: arch only {ra:.4e}; primes x 1.01 {rp:.4e}")
    re8 = fit(A, e8_roots())[0]
    rv = []
    for _ in range(NR):
        V = rng.standard_normal((120, 8)); V = V / np.linalg.norm(V, axis=1, keepdims=True) * math.sqrt(2)
        rv.append(fit(A, list(V))[0])
    rv = np.array(rv)
    print(f"E8 roots (120): residual {re8:.4e}; arch only {fit(ARCH, e8_roots())[0]:.4e}; primes x 1.01 "
          f"{fit(ARCH - 2.02 * PRIME, e8_roots())[0]:.4e}; random 120 vectors: median {np.median(rv):.4e}, "
          f"fraction <= roots {np.mean(rv <= re8):.3f}")

if __name__ == "__main__":
    main()
