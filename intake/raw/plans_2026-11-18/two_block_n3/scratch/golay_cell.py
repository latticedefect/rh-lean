"""golay_cell (quick test; Tom: "Build the Golay cell"): the 24-point analogue of hamming_hodge's divisor-cube cell.
Points: block k (base beta_k = 1, 7, 11) times the 8 divisors d of 2*3*5; window b = phi(w - log(beta d)) + phi(w + log(beta d))
(b_1 = sqrt 2 phi), hamming_hodge's phi and normalisation (code_decoder.K = 8, int phi^2 = 1/2).  Inside a block the prime side
couples d, pd (p = 2, 3, 5: the Hamming cube); between blocks, 7 couples block 0 to block 1 and 11 couples block 0 to block 2.
Bases compared (orthonormal):
  golay   - 24 +-1 Golay codewords (golay_basis.json: Paley H24 carried onto Turyn coordinates, Turyn(H, H') = Golay [24,12,8]);
  hamming - the three blocks' Hadamard characters (RM(1,3) on each block), block diagonal;
  random  - the golay basis under 300 random relabellings of the 24 points.
Forms: zeta (record weilForm) and Q(i) (weilFormK), as qi_code_cells.cell with the window positions as data.
Measured per (form, delta): photon-free margin (rel. the L2 Gram), negative directions of the pole-free part, off-diagonal
fraction of W in each basis, photon-paid dominance (min diagonal vs ||offdiag||_2) in each basis.
Floats, a quick test, not a receipt.  Usage (repo root): sage -python .../golay_cell.py"""
import itertools, json, math, os, sys
import numpy as np
from scipy.special import psi
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "hamming_hodge", "scratch")))
import code_decoder as cd

rng = np.random.default_rng(20261118)
BASES = (1, 7, 11)
DIV = [1, 2, 3, 5, 6, 10, 15, 30]


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def cell(positions, delta, field, NU=96):
    H = min(0.02, delta / 4)
    n = len(positions)
    X = int(math.ceil(math.exp(2 * (max(positions) + delta)))) + 1
    ns, lam = cd.prime_powers(X); logn = np.log(ns)
    if field == "qi":
        lam = lam * (1 + np.array([chi4(int(q)) for q in ns]))
    u, wu = np.polynomial.legendre.leggauss(NU); u, wu = u * delta, wu * delta
    nrm = math.sqrt(0.5 / np.sum(wu * (1 - (u / delta) ** 2) ** (2 * cd.K)))
    phi = nrm * (1 - (u / delta) ** 2) ** cd.K
    def phi_at(w): return np.where(np.abs(w) < delta, nrm * (1 - (np.clip(w, -delta, delta) / delta) ** 2) ** cd.K, 0.0)
    def Phi(s): return float(np.sum(wu * phi * phi_at(u + s))) if abs(s) < 2 * delta else 0.0
    m0 = float(np.sum(wu * phi * np.cosh(u / 2)))
    parts = [([(math.sqrt(2), 0.0)] if s == 0 else [(1.0, s), (1.0, -s)]) for s in positions]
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
    # L2 Gram of the windows
    G = np.array([[sum(c1 * c2 * Phi(s2 - s1) for c1, s1 in parts[i] for c2, s2 in parts[j]) for j in range(n)]
                  for i in range(n)])
    return ARCH, PRIME, M0, G, X


def certificate(W, B):
    T = B @ W @ B.T; d = np.diag(T); R = T - np.diag(d)
    return float(d.min()), float(np.linalg.norm(R, 2)), float(np.linalg.norm(R) / np.linalg.norm(W))


if __name__ == "__main__":
    gb = json.load(open(os.path.join(HERE, "golay_basis.json")))
    pts = gb["points"]
    order = {(0, 0, 0): 1, (1, 0, 0): 2, (0, 1, 0): 3, (0, 0, 1): 5, (1, 1, 0): 6, (1, 0, 1): 10, (0, 1, 1): 15, (1, 1, 1): 30}
    positions = [math.log(BASES[k] * order[tuple(p)]) for k, p in pts]
    Bg = np.array(gb["basis_pm1"], float) / math.sqrt(24)
    assert np.allclose(Bg @ Bg.T, np.eye(24))
    Hb = cd.hadamard([tuple(p) for k, p in pts[:8]])          # 8 x 8, points in block order
    Bh = np.zeros((24, 24))
    for k in range(3): Bh[8 * k:8 * k + 8, 8 * k:8 * k + 8] = Hb
    perms = [rng.permutation(24) for _ in range(300)]
    print("| form | delta | photon-free margin (rel. G) | neg. dirs of A | off-diag: golay / hamming / random median, frac random <= golay | paid dominance: golay | hamming |")
    for field in ("zeta", "qi"):
        for delta in (0.005, 0.01, 0.02, 0.05, 0.1, 0.2):
            ARCH, PRIME, M0, G, X = cell(positions, delta, field)
            A = ARCH - 2 * PRIME; W = A + 2 * np.outer(M0, M0)
            Linv = np.linalg.inv(np.linalg.cholesky(G))
            Q, _ = np.linalg.qr(np.column_stack([M0 / np.linalg.norm(M0), np.eye(24)])); Z = Q[:, 1:24]
            Lzi = np.linalg.inv(np.linalg.cholesky(Z.T @ G @ Z))
            margin = np.linalg.eigvalsh(Lzi @ (Z.T @ W @ Z) @ Lzi.T)[0]
            eA = np.linalg.eigvalsh(Linv @ A @ Linv.T); negA = int(np.sum(eA < -1e-9 * np.abs(eA).max()))
            dg, rg, fg = certificate(W, Bg); dh, rh, fh = certificate(W, Bh)
            fr = np.array([certificate(W, Bg[:, p])[2] for p in perms])
            print(f"| {field} | {delta} | {margin:.3e} | {negA} | {fg:.3f} / {fh:.3f} / {np.median(fr):.3f}, {np.mean(fr <= fg):.3f} | "
                  f"{dg:.3f} vs {rg:.3f} ({'holds' if rg < dg else 'fails'}) | {dh:.3f} vs {rh:.3f} ({'holds' if rh < dh else 'fails'}) |", flush=True)
