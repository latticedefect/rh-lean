"""code_broad (quick test; NU = 96 nodes and a tolerance 1e-9 relative on the signature after a first run at NU = 64 counted rounding at 1e-13 as 3 extra negative directions, 2026-11-18; Tom: "Yes, broad windows"): the code basis as the windows widen.

Same cell as code_decoder.py (windows b_d = phi(w - log d) + phi(w + log d), b_1 = sqrt 2 phi, at the squarefree
divisors d of 2*3*5 and of 2*3*5*7, the record's Weil form W = 2 M0 M0^T + ARCH - 2 PRIME, A = W - 2 M0 M0^T), with the
bump half-width delta swept from narrow (0.01) to broad (0.5: neighbouring windows overlap, low frequencies dominate,
where k(tau) = Re psi(1/4 + i tau/2) - log pi is negative, k(0) = -5.37). The level x holds log(prod) + delta.
Measured at each delta:
  the L2 Gram G of the windows (they overlap when delta is large); the photon-free margin of W relative to G
  (smallest generalized eigenvalue of W on M0-perp, against G); the number of negative directions of A (signature);
  the code-basis (Hadamard characters, the decoder of RM(1, m)) off-diagonal fraction of W against random labellings;
  the photon-paid certificate: min diagonal of H W H^T against ||offdiag||_2 (dominance makes W positive definite on
  the cell); the code-basis diagonal entries of A that are negative.
Floats, a quick test, not a receipt.  Usage (repo root): sage -python .../code_broad.py
"""
import itertools, math, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import code_decoder as cd

rng = np.random.default_rng(20261118)

def gram(P, delta, NU=64):
    D = sorted(math.prod(S) for r in range(len(P) + 1) for S in itertools.combinations(P, r))
    u, wu = np.polynomial.legendre.leggauss(NU); u, wu = u * delta, wu * delta
    nrm = math.sqrt(0.5 / np.sum(wu * (1 - (u / delta) ** 2) ** (2 * cd.K)))
    phi = nrm * (1 - (u / delta) ** 2) ** cd.K
    def phi_at(w): return np.where(np.abs(w) < delta, nrm * (1 - (np.clip(w, -delta, delta) / delta) ** 2) ** cd.K, 0.0)
    def Phi(s): return float(np.sum(wu * phi * phi_at(u + s))) if abs(s) < 2 * delta else 0.0
    parts = [([(math.sqrt(2), 0.0)] if d == 1 else [(1.0, math.log(d)), (1.0, -math.log(d))]) for d in D]
    n = len(D)
    return np.array([[sum(c1 * c2 * Phi(s2 - s1) for c1, s1 in parts[i] for c2, s2 in parts[j]) for j in range(n)]
                     for i in range(n)])

def sweep(P, deltas, NPERM):
    print(f"## primes {P}")
    print("| delta | x | G min eig | photon-free margin of W (rel. G) | neg. dirs of A | W off-diag: code / random lab. median / frac random <= code | W code basis: min diag vs ||offdiag|| | neg. code-basis diag of A |")
    for delta in deltas:
        H = min(0.02, delta / 4)
        C = cd.cell(P, delta, NU=96, H=H)
        A = C["ARCH"] - 2 * C["PRIME"]; W = A + 2 * np.outer(C["M0"], C["M0"])
        G = gram(P, delta, NU=96)
        n = len(C["D"])
        ge = np.linalg.eigvalsh(G)
        Li = np.linalg.cholesky(G); Linv = np.linalg.inv(Li)
        # photon-free subspace in coefficient space: M0-perp (Euclidean), then the generalized problem against G
        Q, _ = np.linalg.qr(np.column_stack([C["M0"] / np.linalg.norm(C["M0"]), np.eye(n)]))
        Z = Q[:, 1:n]
        Wz, Gz = Z.T @ W @ Z, Z.T @ G @ Z
        Lz = np.linalg.cholesky(Gz); Lzi = np.linalg.inv(Lz)
        margin = np.linalg.eigvalsh(Lzi @ Wz @ Lzi.T)[0]
        eA = np.linalg.eigvalsh(Linv @ A @ Linv.T); negA = int(np.sum(eA < -1e-9 * np.abs(eA).max()))
        wmin = np.linalg.eigvalsh(Linv @ W @ Linv.T)[0]
        Hm = cd.hadamard(C["EXPS"])
        f0 = cd.offfrac(W, Hm)
        if n == 8:
            fs = np.array([cd.offfrac(W, cd.hadamard(C["EXPS"], p)) for p in itertools.permutations(range(n))])
        else:
            fs = np.array([cd.offfrac(W, cd.hadamard(C["EXPS"], list(rng.permutation(n)))) for _ in range(NPERM)])
        TW = Hm @ W @ Hm.T; lw = np.diag(TW); rn = np.linalg.norm(TW - np.diag(lw), 2)
        lam = np.diag(Hm @ A @ Hm.T)
        negd = [i for i, v in enumerate(lam) if v < 0]
        print(f"| {delta} | {C['X']} | {ge[0]:.3f} | {margin:.3e} (W min {wmin:.2e}) | {negA} ({eA[0]:.1f}) | {f0:.3f} / {np.median(fs):.3f} / {np.mean(fs <= f0):.3f} | "
              f"{lw.min():.3f} vs {rn:.3f} ({'holds' if rn < lw.min() else 'fails'}) | {negd} |", flush=True)

if __name__ == "__main__":
    NP = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    sweep([2, 3, 5], [0.01, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5], NP)
    sweep([2, 3, 5, 7], [0.005, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5], NP)
