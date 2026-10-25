"""
28_prolate_selfadjoint_fold_redo.sage   -- DATA ONLY
Corrected redo of script 18 (the prolate / Hilbert-Polya spectral test), fixing the
two operator errors:

  (1) 18 used the RAW Brandt B (NON-symmetric) -> not a self-adjoint operator.
      Hilbert-Polya is an operator statement; it needs the self-adjoint operator, not
      a matrix that merely has real eigenvalues. Here:
        S = D^{1/2} B D^{-1/2},  D = diag(pi),  pi ∝ 1/|Aut| (Deuring mass = stationary
        measure of the stochastic P = B/(q+1)).
      S is symmetric; its spectrum equals B's (B, S similar), which is WHY 18's
      eigenvalue-only test could not see that its operator was wrong.

  (2) 18 used bare eigenvalues with NO Elser-Sloane fold. Here the golden fold
      u -> u/phi (paper 4.2; the Wick rotation, paper 5.2) is applied as a labeled
      test of the spectral resonance.

Cross-reference: the operator whose spectrum IS zeta's zeros is the CCM prolate
W_lambda = -S^2 + lambda^2 N (script 22) via the E-map (script 23, reproduces gamma_n
to 1e-14) -- the EISENSTEIN/theta sector. This script tests whether the self-adjoint
CUSPIDAL Brandt prolate, folded, sees zeta, or remains the cuspidal twin.

  §1  symmetrize B->S (correct direction); verify symmetric, (8,7) Krein signature,
      spectrum = B's.
  §2  perfect-square prolate H^2 = (3I - S)^2 on the self-adjoint S (range; finite).
  §3  resonance test (the 18 test) on S's cuspidal tower: Phi at the zeta zeros vs a
      density/spacing-matched phase-shift control -- now a self-adjoint operator.
  §4  the SAME test with the golden fold u -> u/phi: does folding the variable change
      the verdict (or move into the zero-free interior, Theorem 3.1)?

Data only. Read the data, not the pass/fail bit.
"""
from sage.all import *
import numpy as np
import json
from mpmath import mp, zetazero
from scipy.stats import ks_2samp

mp.dps = 30
q = 2
logq = float(np.log(q))
period = 2.0 * np.pi / logq
phi = float((1 + np.sqrt(5)) / 2)

print("=" * 74)
print(" REDO 18: SELF-ADJOINT BRANDT PROLATE + GOLDEN FOLD  vs  ZETA ZEROS")
print("=" * 74)


# ── §1  symmetrize B -> S (correct direction) ─────────────────────────────────
p = 167
BM = BrandtModule(p)
Bm = BM.hecke_matrix(2)
Hd = Bm.nrows()
B = matrix(QQ, Hd, Hd, lambda i, j: Bm[i, j])

# stationary measure pi (mass per curve) of P = B/(q+1):  pi P = pi
P = B / (q + 1)
pi = vector(QQ, (P.transpose() - identity_matrix(QQ, Hd)).right_kernel().basis()[0])
pi = pi / sum(pi)

Bnp = np.array([[float(B[i, j]) for j in range(Hd)] for i in range(Hd)])
pinp = np.array([float(x) for x in pi])
Dh = np.diag(np.sqrt(pinp))            # D^{1/2}
Dhi = np.diag(1.0 / np.sqrt(pinp))     # D^{-1/2}
S = Dh @ Bnp @ Dhi                     # S = D^{1/2} B D^{-1/2}  (symmetric)

sym_err = float(np.max(np.abs(S - S.T)))
eB = sorted([float(e) for e in B.eigenvalues()])
eS = sorted(np.linalg.eigvals(S).real.tolist())
spec_err = float(np.max(np.abs(np.array(eB) - np.array(eS))))
npos = int(np.sum(np.array(eS) > 1e-9))
nneg = int(np.sum(np.array(eS) < -1e-9))

print("\n§1  SYMMETRIZE  S = D^{1/2} B D^{-1/2},  D = diag(pi),  pi ∝ 1/|Aut|")
print("-" * 70)
print("  B symmetric: %s   (raw Brandt is NOT self-adjoint)" % (B == B.transpose()))
print("  pi (mass) distinct values: %s" % sorted(set(str(x) for x in pi)))
print("  S symmetric: max|S - S^T| = %.2e  -> %s" % (sym_err, sym_err < 1e-10))
print("  spectrum unchanged: max|eig(B) - eig(S)| = %.2e" % spec_err)
print("  Krein signature (n_+, n_-) = (%d, %d)   [expect (8,7) = (rank E8, b)]" % (npos, nneg))


# ── §2  the perfect-square prolate on the self-adjoint S ───────────────────────
H2 = np.array([(3.0 - x) ** 2 for x in eS])
NG = 100
gam = np.array([float(zetazero(n).imag) for n in range(1, NG + 1)])
ccm = 0.25 + gam ** 2
print("\n§2  PERFECT-SQUARE PROLATE  H^2 = (3I - S)^2")
print("-" * 70)
print("  eigenvalues range: [%.4f, %.4f]  (finite, %d modes)" % (H2.min(), H2.max(), Hd))
print("  Hilbert-Polya target 1/4 + gamma^2: first = %.3f -> infinity" % ccm[0])
print("  one self-adjoint level is bounded; cannot BE zeta (same as 18 §1, now self-adjoint).")


# ── §3  resonance test on the self-adjoint cuspidal tower (the 18 test) ────────
recs = []
for line in open("_out/09_spectra.jsonl"):
    d = json.loads(line)
    recs.append(np.array(sorted(d["evs"], reverse=True)[1:]))   # cuspidal (drop Eisenstein)
print("\n§3  RESONANCE TEST (self-adjoint): Phi at zeta zeros vs phase-shift control")
print("-" * 70)
print("  loaded %d primes' cuspidal spectra (eigenvalues = self-adjoint S's)" % len(recs))


def phi_pool(heights, fold=1.0):
    """pooled mean log|1 - lam*u + q*u^2| over all levels/heights; u folded by 1/fold."""
    t = np.asarray(heights, dtype=float)
    u = (q ** (-0.5)) * np.exp(-1j * t * logq) / fold       # fold: u -> u/phi
    out = []
    for ev in recs:
        Pf = 1.0 - ev[:, None] * u[None, :] + q * (u * u)[None, :]
        out.append(np.mean(np.log(np.abs(Pf) + 1e-300), axis=0))
    return np.concatenate(out)


deltas = np.linspace(0.0, period, 9)
means = {D: phi_pool(gam + D).mean() for D in deltas}
phi_true = phi_pool(gam)
phi_half = phi_pool(gam + period / 2.0)
ks_half = ks_2samp(phi_true, phi_half)
mean_true = phi_true.mean()
mean_other = np.mean([means[D] for D in deltas if D != 0.0])
is_min = (mean_true == min(means.values()))
print("  mean Phi at TRUE zeros (Delta=0)        : %+.5f" % mean_true)
print("  mean Phi over shifted (Delta>0) average : %+.5f" % mean_other)
print("  Delta=0 is the MINIMUM over the sweep   : %s" % bool(is_min))
print("  KS(true vs half-period shift)           : %.4f (p=%.3g)" % (ks_half.statistic, ks_half.pvalue))
print("  drop at true zeros vs shifted average   : %+.5f" % (mean_true - mean_other))


# ── §4  the SAME test, golden-folded variable u -> u/phi ──────────────────────
print("\n§4  GOLDEN-FOLDED resonance test  (u -> u/phi, Wick / Elser-Sloane fold)")
print("-" * 70)
phi_true_f = phi_pool(gam, fold=phi)
phi_half_f = phi_pool(gam + period / 2.0, fold=phi)
means_f = {D: phi_pool(gam + D, fold=phi).mean() for D in deltas}
ks_half_f = ks_2samp(phi_true_f, phi_half_f)
mean_true_f = phi_true_f.mean()
mean_other_f = np.mean([means_f[D] for D in deltas if D != 0.0])
is_min_f = (mean_true_f == min(means_f.values()))
print("  folded radius |u| = 1/(phi*sqrt q) = %.6f  (< r_c = %.6f; Theorem 3.1: zero-free)"
      % (1.0 / (phi * q ** 0.5), 1.0 / q ** 0.5))
print("  mean Phi_fold at TRUE zeros             : %+.5f" % mean_true_f)
print("  mean Phi_fold over shifted average      : %+.5f" % mean_other_f)
print("  Delta=0 is the MINIMUM (folded)         : %s" % bool(is_min_f))
print("  KS(true vs half, folded)                : %.4f" % ks_half_f.statistic)
print("  min Phi_fold over all heights (>0 => no zeros at folded radius): %+.5f"
      % min(phi_true_f.min(), phi_half_f.min()))

res = {
    "sym_err": sym_err, "spec_err": spec_err, "signature": [npos, nneg],
    "H2_range": [float(H2.min()), float(H2.max())], "first_HP": float(ccm[0]),
    "unfolded": {"mean_true": float(mean_true), "mean_shift": float(mean_other),
                 "delta0_is_min": bool(is_min), "ks_half": float(ks_half.statistic)},
    "folded": {"mean_true": float(mean_true_f), "mean_shift": float(mean_other_f),
               "delta0_is_min": bool(is_min_f), "ks_half": float(ks_half_f.statistic),
               "min_phi_fold": float(min(phi_true_f.min(), phi_half_f.min()))},
}
with open("_out/28_prolate_selfadjoint_fold_redo.json", "w") as f:
    json.dump(res, f, indent=2)
print("\n  saved _out/28_prolate_selfadjoint_fold_redo.json")
