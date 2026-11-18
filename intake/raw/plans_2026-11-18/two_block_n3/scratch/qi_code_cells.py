"""qi_code_cells (quick test, not registered; Tom: "Test it on Q(i)"): the code-cell certificate of
plans_2026-11-18/hamming_hodge/ (RH.CodeHodge: photon-paid diagonal dominance in the RM(1, m) / Hadamard basis on a divisor
cube cell) on the Q(i) form weilFormK = weilForm + weilFormChi, next to zeta's form on the same cells.

Cells: hamming_hodge's code_decoder.cell windows (read end to end, cell's body re-typed here with the kernel as a parameter):
b_d = phi(w - log d) + phi(w + log d), b_1 = sqrt 2 phi, phi = (1 - (w/delta)^2)^8 with int phi^2 = 1/2, d over the
squarefree divisors of the cube's primes, level X holding log(prod) + delta.
Forms (record conventions, Def_RH_Thesis_WeilForm, Def_U63_DedekindGaussian):
  zeta: W = 2 M0 M0^T + (1/pi) int g^2 k - 2 sum Lambda(n) n^{-1/2} A(log n),  k = Re psi(1/4 + i t/2) - log pi
  Q(i): W_K = W + (1/pi) int g^2 kchi - 2 sum Lambda(n) chi4(n) n^{-1/2} A(log n),  kchi = Re psi(3/4 + i t/2) - log pi + log 4
  (no pole for L(., chi4): the payment is zeta's 2 M0^2 in both).
Measured per (cube, delta), as code_broad.sweep: photon-free margin of W relative to the windows' L2 Gram G, the number of
negative directions of the pole-free part A, the code-basis off-diagonal fraction of W, the certificate (min diagonal of
H W H^T against ||offdiag||_2; holds => W > 0 on the cell), and the negative code-basis diagonal entries of A.
Floats, a quick test, not a receipt.  Usage (repo root): sage -python .../qi_code_cells.py
"""
import itertools, math, os, sys
import numpy as np
from scipy.special import psi
HH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "hamming_hodge", "scratch")
sys.path.insert(0, os.path.abspath(HH))
import code_decoder as cd      # prime_powers, hadamard, offfrac, K (read end to end)
import code_broad as cb        # gram (read end to end)


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def cell(P, delta, field, NU=96, H=0.02):
    m = len(P)
    D = sorted(math.prod(S) for r in range(m + 1) for S in itertools.combinations(P, r))
    EXPS = [tuple(int(d % p == 0) for p in P) for d in D]
    X = int(math.ceil(math.exp(2 * (math.log(math.prod(P)) + delta)))) + 1
    ns, lam = cd.prime_powers(X); logn = np.log(ns)
    if field == "qi":
        lam = lam * (1 + np.array([chi4(int(q)) for q in ns]))
    u, wu = np.polynomial.legendre.leggauss(NU); u, wu = u * delta, wu * delta
    nrm = math.sqrt(0.5 / np.sum(wu * (1 - (u / delta) ** 2) ** (2 * cd.K)))
    phi = nrm * (1 - (u / delta) ** 2) ** cd.K
    def phi_at(w): return np.where(np.abs(w) < delta, nrm * (1 - (np.clip(w, -delta, delta) / delta) ** 2) ** cd.K, 0.0)
    def Phi(s): return float(np.sum(wu * phi * phi_at(u + s))) if abs(s) < 2 * delta else 0.0
    m0 = float(np.sum(wu * phi * np.cosh(u / 2)))
    parts = [([(math.sqrt(2), 0.0)] if d == 1 else [(1.0, math.log(d)), (1.0, -math.log(d))]) for d in D]
    n = len(D)
    M0 = np.array([sum(c * math.exp(-s / 2) * m0 for c, s in pr) for pr in parts])
    tau = np.arange(H / 2, 40.0 / delta, H)
    phihat = np.zeros_like(tau)
    for j in range(0, len(tau), 50000):
        phihat[j:j + 50000] = np.cos(np.outer(tau[j:j + 50000], u)) @ (wu * phi)
    kk = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    if field == "qi":
        kk = kk + psi(0.75 + 0.5j * tau).real - math.log(math.pi) + math.log(4)
    ghat = np.array([sum(c * np.cos(tau * s) for c, s in pr) * phihat for pr in parts])
    ARCH = (ghat * (kk * H / math.pi)) @ ghat.T
    PRIME = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            tot = 0.0
            for c1, s1 in parts[i]:
                for c2, s2 in parts[j]:
                    L0 = s2 - s1
                    lo, hi = np.searchsorted(logn, [L0 - 2 * delta, L0 + 2 * delta])
                    for k in range(lo, hi):
                        if lam[k] == 0: continue
                        v = Phi(logn[k] - L0)
                        if v: tot += lam[k] / math.sqrt(ns[k]) * c1 * c2 * v
            PRIME[i, j] = tot
    PRIME = (PRIME + PRIME.T) / 2
    return dict(D=D, EXPS=EXPS, X=X, ARCH=ARCH, PRIME=PRIME, M0=M0)


def measure(P, delta, field):
    C = cell(P, delta, field, H=min(0.02, delta / 4))
    A = C["ARCH"] - 2 * C["PRIME"]; W = A + 2 * np.outer(C["M0"], C["M0"])
    G = cb.gram(P, delta, NU=96)
    n = len(C["D"])
    Li = np.linalg.cholesky(G); Linv = np.linalg.inv(Li)
    Q, _ = np.linalg.qr(np.column_stack([C["M0"] / np.linalg.norm(C["M0"]), np.eye(n)]))
    Z = Q[:, 1:n]
    Lzi = np.linalg.inv(np.linalg.cholesky(Z.T @ G @ Z))
    margin = np.linalg.eigvalsh(Lzi @ (Z.T @ W @ Z) @ Lzi.T)[0]
    eA = np.linalg.eigvalsh(Linv @ A @ Linv.T); negA = int(np.sum(eA < -1e-9 * np.abs(eA).max()))
    Hm = cd.hadamard(C["EXPS"])
    TW = Hm @ W @ Hm.T; lw = np.diag(TW); rn = np.linalg.norm(TW - np.diag(lw), 2)
    lam = np.diag(Hm @ A @ Hm.T)
    return dict(margin=margin, negA=negA, eA0=eA[0], off=cd.offfrac(W, Hm), dmin=lw.min(), rn=rn,
                holds=rn < lw.min(), negd=[i for i, v in enumerate(lam) if v < 0], X=C["X"])


if __name__ == "__main__":
    cubes = [[2, 3, 5], [2, 5, 13], [2, 3, 5, 7], [2, 5, 13, 17]]
    deltas = [0.01, 0.02, 0.05, 0.1, 0.2, 0.5]
    for P in cubes:
        print(f"## primes {P}")
        print("| delta | field | photon-free margin (rel. G) | neg. dirs of A (eig) | W off-diag frac (code) | paid dominance: min diag vs ||off|| | neg. code-basis diag of A |")
        for delta in deltas:
            if len(P) == 4 and delta < 0.02: continue
            for field in ("zeta", "qi"):
                r = measure(P, delta, field)
                print(f"| {delta} | {field} | {r['margin']:.3e} | {r['negA']} ({r['eA0']:.2f}) | {r['off']:.3f} | "
                      f"{r['dmin']:.3f} vs {r['rn']:.3f} ({'holds' if r['holds'] else 'fails'}) | {r['negd']} |", flush=True)
