"""code_decoder (quick test, 2026-11-18; Tom: "Keep pushing the code"): is the Weil form on the divisor cube diagonal in
the code's basis?

RM(1, m) on AG(m, 2): its words as +-1 vectors are the 2^m Walsh-Hadamard characters chi_a(x) = (-1)^{a.x} (up to
sign); the fast Hadamard transform is the decoder of RM(1, m). The 2^m points are the squarefree divisors d of the
product of m primes, through their exponent vectors. Each d gets the even window b_d = phi(w - log d) + phi(w + log d)
(b_1 = sqrt 2 phi), phi = (1 - (w/delta)^2)^K normalised int phi^2 = 1/2, at the level x holding log(prod) + delta.
The record's Weil form (Def_RH_Thesis_WeilForm): W = 2 M0 M0^T + ARCH - 2 PRIME on the cell; A = ARCH - 2 PRIME.
The prime side couples d, p d (difference lag log p) for each p: a sum of one-coordinate flips, which the characters
diagonalise; the evenness of the windows adds the sum lags log(d e) (exact hits {1, p} and p^2, near hits to other prime
powers within 2 delta).
Measured: off-diagonal fraction f(M) = ||offdiag(H M H^T)||_F / ||M||_F in the code basis H (orthonormal characters),
for PRIME, ARCH, A, W; the code-basis diagonal lambda_a = chi_a^T A chi_a / 2^m (a certificate A = sum lambda_a chi_a
chi_a^T + off-diagonal needs lambda >= 0 and the off-diagonal to vanish); controls: the same f under relabellings of
the divisors (all inequivalent ones for m = 3, a sample for m = 4) and under random orthogonal bases.
Floats, a quick test, not a receipt.  Usage (repo root): sage -python .../code_decoder.py
"""
import itertools, math, sys
import numpy as np
from scipy.special import psi

rng = np.random.default_rng(20261118)
K = 8

def prime_powers(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    out = []
    for p in np.nonzero(s)[0]:
        q = int(p)
        while q <= N: out.append((q, math.log(p))); q *= int(p)
    out.sort()
    return np.array([q for q, _ in out]), np.array([l for _, l in out])

def cell(P, delta, NU=64, H=0.02):
    m = len(P)
    D = sorted(math.prod(S) for r in range(m + 1) for S in itertools.combinations(P, r))
    EXPS = [tuple(int(d % p == 0) for p in P) for d in D]
    X = int(math.ceil(math.exp(2 * (math.log(math.prod(P)) + delta)))) + 1
    ns, lam = prime_powers(X); logn = np.log(ns)
    u, wu = np.polynomial.legendre.leggauss(NU); u, wu = u * delta, wu * delta
    nrm = math.sqrt(0.5 / np.sum(wu * (1 - (u / delta) ** 2) ** (2 * K)))
    phi = nrm * (1 - (u / delta) ** 2) ** K
    def phi_at(w): return np.where(np.abs(w) < delta, nrm * (1 - (np.clip(w, -delta, delta) / delta) ** 2) ** K, 0.0)
    def Phi(s): return float(np.sum(wu * phi * phi_at(u + s))) if abs(s) < 2 * delta else 0.0
    m0 = float(np.sum(wu * phi * np.cosh(u / 2)))
    parts = [([(math.sqrt(2), 0.0)] if d == 1 else [(1.0, math.log(d)), (1.0, -math.log(d))]) for d in D]
    n = len(D)
    M0 = np.array([sum(c * math.exp(-s / 2) * m0 for c, s in pr) for pr in parts])
    TMAX = 40.0 / delta
    tau = np.arange(H / 2, TMAX, H)
    phihat = np.zeros_like(tau)
    for j in range(0, len(tau), 50000):
        phihat[j:j + 50000] = np.cos(np.outer(tau[j:j + 50000], u)) @ (wu * phi)
    kk = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    ghat = np.array([sum(c * np.cos(tau * s) for c, s in pr) * phihat for pr in parts])
    ARCH = (ghat * (kk * H / math.pi)) @ ghat.T
    PRIME = np.zeros((n, n)); near = 0
    for i in range(n):
        for j in range(n):
            tot = 0.0
            for c1, s1 in parts[i]:
                for c2, s2 in parts[j]:
                    L0 = s2 - s1                      # int phi(w - s1) phi(w + L - s2): centre L = s2 - s1
                    lo, hi = np.searchsorted(logn, [L0 - 2 * delta, L0 + 2 * delta])
                    for k in range(lo, hi):
                        v = Phi(logn[k] - L0)
                        if v:
                            tot += lam[k] / math.sqrt(ns[k]) * c1 * c2 * v
                            if abs(logn[k] - L0) > 1e-9: near += 1
            PRIME[i, j] = tot
    PRIME = (PRIME + PRIME.T) / 2
    return dict(D=D, EXPS=EXPS, X=X, ARCH=ARCH, PRIME=PRIME, M0=M0, near=near, m=m)

def hadamard(EXPS, perm=None):
    m = len(EXPS[0]); n = len(EXPS)
    pts = [EXPS[perm[i]] for i in range(n)] if perm is not None else EXPS
    Hm = np.array([[(-1) ** (sum(a * x for a, x in zip(av, pt)) % 2) for pt in pts]
                   for av in itertools.product((0, 1), repeat=m)], float) / math.sqrt(n)
    return Hm
def offfrac(M, Hm):
    T = Hm @ M @ Hm.T
    return np.linalg.norm(T - np.diag(np.diag(T))) / np.linalg.norm(M)

def report(P, delta, NPERM):
    C = cell(P, delta)
    A = C["ARCH"] - 2 * C["PRIME"]; W = A + 2 * np.outer(C["M0"], C["M0"])
    Hm = hadamard(C["EXPS"])
    n = len(C["D"])
    print(f"## primes {P}: {n} divisors, x = {C['X']}, delta = {delta}, near hits (lag not exact) {C['near']}")
    print(f"  eigenvalues: W {np.array2string(np.linalg.eigvalsh(W)[:4], precision=4)} ...; A min {np.linalg.eigvalsh(A)[0]:.4f}")
    for name, M in (("PRIME", C["PRIME"]), ("ARCH", C["ARCH"]), ("A", A), ("W", W)):
        f0 = offfrac(M, Hm)
        if n == 8:
            vals = sorted({round(offfrac(M, hadamard(C["EXPS"], p)), 9) for p in itertools.permutations(range(n))})
            ctl = f"labellings: {len(vals)} values, arithmetic ranks {vals.index(round(f0, 9)) + 1}, best {vals[0]:.4f}, median {vals[len(vals)//2]:.4f}"
        else:
            fs = np.array([offfrac(M, hadamard(C["EXPS"], list(rng.permutation(n)))) for _ in range(NPERM)])
            ctl = f"{NPERM} random labellings: fraction <= arithmetic {np.mean(fs <= f0):.4f}, median {np.median(fs):.4f}, min {fs.min():.4f}"
        qs = []
        for _ in range(200):
            Q, _ = np.linalg.qr(rng.standard_normal((n, n))); qs.append(offfrac(M, Q))
        print(f"  {name:5s} off-diagonal fraction in the code basis {f0:.4f}; {ctl}; random bases median {np.median(qs):.4f}")
    lam = np.diag(Hm @ A @ Hm.T)
    print(f"  code-basis diagonal of A (lambda_a, a in F_2^{len(P)} order): {np.array2string(lam, precision=3)}; min {lam.min():.4f}")
    mh = Hm @ C["M0"]
    print(f"  photon M0 in the code basis: share on a = 0 {mh[0]**2 / (mh @ mh):.4f}; {np.array2string(mh / np.linalg.norm(mh), precision=3)}")
    # the certificate A = sum lambda_a chi_a chi_a^T + R: size of R against A's smallest eigenvalue
    T = Hm @ A @ Hm.T; R = T - np.diag(np.diag(T))
    print(f"  ||offdiag||_2 = {np.linalg.norm(R, 2):.4f} against min lambda_a {lam.min():.4f} "
          f"(diagonal dominance in the code basis {'holds' if np.linalg.norm(R, 2) < lam.min() else 'fails'})")
    ea = np.linalg.eigvalsh(A)
    print(f"  negative eigenvalues of A (pole-free): {int(np.sum(ea < 0))}; negative code-basis diagonal entries of A: "
          f"{int(np.sum(lam < 0))} (at a = {[i for i, v in enumerate(lam) if v < 0]})")
    TW = Hm @ W @ Hm.T; lw = np.diag(TW); RW = TW - np.diag(lw)
    print(f"  with the photon's payment, W = A + 2 M0 M0^T: code-basis diagonal min {lw.min():.4f}, ||offdiag||_2 "
          f"{np.linalg.norm(RW, 2):.4f} (diagonal dominance {'holds' if np.linalg.norm(RW, 2) < lw.min() else 'fails'}); "
          f"W min eigenvalue {np.linalg.eigvalsh(W)[0]:.4f}")

if __name__ == "__main__":
    NP = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    if len(sys.argv) > 2 and sys.argv[2] == "five":
        report([2, 3, 5, 7, 11], 0.002, NP)
    else:
        report([2, 3, 5], 0.01, 0)
        report([2, 3, 5, 7], 0.005, NP)
