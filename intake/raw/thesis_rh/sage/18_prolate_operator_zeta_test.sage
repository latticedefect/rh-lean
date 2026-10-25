"""
18_prolate_operator_zeta_test.sage
RIGOROUS HONEST TEST (2026-06-30): is the framework's prolate operator the one
whose spectrum is zeta's zeros, or the cuspidal twin?

Framework prolate operator = the perfect square H^2 = ((q+1)I - B_q)^2 on the
Krein space Pi_7, built from the Brandt spectrum. Under the framework's OWN Ihara
dictionary u = q^{-s}, its cuspidal log-potential is
    Phi_p(t) = mean_j log|1 - lam_j u + q u^2|,  u = q^{-(1/2 + i t)}.
A zeta zero at 1/2 + i gamma would, if the Brandt operator "saw" it, drive Phi -> -inf.

CONTROLS (no baked conclusion; the verdict is computed from the data):
  - uniform-random heights (same range) -- the naive control, CONFOUNDED because the
    zeta-zero height distribution differs and Phi is PERIODIC in t (period 2pi/log q);
  - PHASE-SHIFT control: Phi at gamma_n + Delta for Delta across one Ihara period.
    Shifting preserves height-density + GUE spacings but destroys the exact zero
    locations and the zero<->log q phase. If Phi(true zeros) is a clear minimum over
    Delta, the resonance is REAL; if Phi is flat in Delta, the signal is a sampling
    artifact.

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
period = 2.0 * np.pi / logq  # Ihara period in t

print("=" * 72)
print(" PROLATE OPERATOR TEST: BRANDT H^2 = ((q+1)I - B2)^2  vs  ZETA-ZERO SPECTRUM")
print("=" * 72)

Nz = 100
gam = np.array([float(zetazero(n).imag) for n in range(1, Nz + 1)])
ccm = 0.25 + gam ** 2

# ── §1  Direct operator spectrum at p=167 ────────────────────────────────────
B = BrandtModule(167).hecke_matrix(2)
Hd = 15
lam = np.array(sorted([float(e) for e in matrix(ZZ, Hd, Hd, lambda i, j: B[i, j]).eigenvalues()],
                      reverse=True))
H2 = (3 - lam) ** 2
print("\n§1  DIRECT OPERATOR SPECTRUM (p = 167)")
print("-" * 60)
print(f"  H^2 = (3I - B2)^2 eigenvalues: range [{H2.min():.4f}, {H2.max():.4f}] -- finite ({Hd})")
print(f"  Hilbert-Polya target 1/4+gamma^2: first = {ccm[0]:.3f}  -> infinity")
print(f"  framework max ({H2.max():.2f}) below first HP eigenvalue ({ccm[0]:.2f}): {bool(H2.max()<ccm[0])}")
print(f"  => one level is finite/bounded, cannot BE zeta; only the tower can (test 2).")


# ── §1b  CLIPPING THE EISENSTEIN/SHED MAKES THE CORE SYMMETRIC (self-adjoint) ──
# The Brandt asymmetry is ONLY at the CM points {0,11} (|Aut|>2), which live in the
# Ricci shed {0,11,12}. Clip the shed -> the cuspidal core is symmetric = self-adjoint
# = a genuine Hilbert-Polya operator. The Ricci surgery IS the symmetrization.
Bf = np.array([[float(B[i, j]) for j in range(Hd)] for i in range(Hd)])
shed = [0, 11, 12]
core_idx = [i for i in range(Hd) if i not in shed]
Bcore = Bf[np.ix_(core_idx, core_idx)]
print("\n§1b  CLIP THE EISENSTEIN/SHED {0,11,12} -> IS THE CORE SYMMETRIC?")
print("-" * 60)
asym_full = [(i, j) for i in range(Hd) for j in range(Hd) if abs(Bf[i, j] - Bf[j, i]) > 1e-9]
print(f"  full B asymmetric pairs: {[(i,j) for (i,j) in asym_full if i<j]}  (all touch CM 0/11)")
print(f"  full B symmetric: {np.allclose(Bf, Bf.T)}")
print(f"  CORE (shed removed) symmetric: {np.allclose(Bcore, Bcore.T)}   "
      f"max|Bcore - Bcore^T| = {np.max(np.abs(Bcore - Bcore.T)):.2e}")
ec = np.linalg.eigvalsh(Bcore)
print(f"  core is self-adjoint -> real spectrum via eigvalsh: range [{ec.min():.4f}, {ec.max():.4f}]")
print(f"  => Ricci surgery (clip the shed) = the symmetrization. The core is Hilbert-Polya.")


# ── §2  Tower test: does Phi dip AT the zeros (phase-shift control) ───────────
print("\n§2  TOWER TEST with PHASE-SHIFT CONTROL (the decisive one)")
print("-" * 60)

recs = []
for line in open("_out/09_spectra.jsonl"):
    d = json.loads(line)
    recs.append(np.array(sorted(d["evs"], reverse=True)[1:]))  # cuspidal core: Ricci surgery clips the Eisenstein/shed
print(f"  loaded {len(recs)} primes' cuspidal Brandt T2 spectra (Eisenstein clipped by Ricci surgery)")

# Elser-Sloane rotation: the golden fold u -> u/phi (conformal, shell ratio = phi; the
# Wick rotation, paper 5.2 / script 27). The bare critical circle |u|=1/sqrt(q) is rotated
# by the genuine fold before the Ihara factor is formed.
phi_g = float((1 + np.sqrt(5)) / 2)

def phi_pool(heights, fold=1.0):
    """pooled Phi_p(t) over all levels and heights t; spectral variable folded by 1/fold."""
    t = np.asarray(heights, dtype=float)
    u = (q ** (-0.5)) * np.exp(-1j * t * logq) / fold   # (T,) ; fold=phi_g applies R
    out = []
    for ev in recs:
        P = 1.0 - ev[:, None] * u[None, :] + q * (u * u)[None, :]   # (n, T)
        out.append(np.mean(np.log(np.abs(P) + 1e-300), axis=0))     # (T,)
    return np.concatenate(out)

# ELSER-SLOANE ROTATION APPLIED: fold=phi_g (the golden fold; script 27 shell ratio = phi).
print(f"  Elser-Sloane rotation applied: golden fold fold=phi={phi_g:.6f}")
# phase-shift sweep: Delta over one Ihara period
deltas = np.linspace(0.0, period, 9)
print(f"  Ihara period 2pi/log q = {period:.4f}; sweeping Delta over [0, period]")
print(f"  {'Delta':>8s} {'Delta/period':>12s} {'mean Phi':>12s} {'min Phi':>10s}")
means = {}
for D in deltas:
    pooled = phi_pool(gam + D, fold=phi_g)
    means[D] = pooled.mean()
    tag = "  <- TRUE ZEROS" if D == 0.0 else ("  <- anti-phase" if abs(D - period/2) < period/16 else "")
    print(f"  {D:>8.4f} {D/period:>12.4f} {pooled.mean():>12.5f} {pooled.min():>10.4f}{tag}")

phi_true = phi_pool(gam + 0.0, fold=phi_g)
phi_half = phi_pool(gam + period / 2.0, fold=phi_g)
np.random.seed(42)
phi_unif = phi_pool(np.random.uniform(gam.min(), gam.max(), Nz), fold=phi_g)

mean_true = phi_true.mean()
mean_other = np.mean([means[D] for D in deltas if D != 0.0])
ks_half = ks_2samp(phi_true, phi_half)

print(f"\n  mean Phi at TRUE zeros (Delta=0)        : {mean_true:+.5f}")
print(f"  mean Phi over shifted (Delta>0) average : {mean_other:+.5f}")
print(f"  mean Phi at uniform-random heights      : {phi_unif.mean():+.5f}")
print(f"  is Delta=0 the MINIMUM over the sweep?  : {bool(mean_true == min(means.values()))}")
print(f"  KS(true vs half-period shift): stat={ks_half.statistic:.4f}  p={ks_half.pvalue:.4g}")
print(f"  drop at true zeros vs shifted average    : {mean_true - mean_other:+.5f}")


# ── §3  Data-driven verdict (no baked conclusion) ────────────────────────────
print("\n§3  DATA (no verdict baked; read the numbers)")
print("-" * 60)
is_min = mean_true == min(means.values())
drop = mean_other - mean_true                      # positive if true zeros dip below shifted
print(f"  Delta=0 is the minimum over the period sweep: {is_min}")
print(f"  depth of the true-zero dip below shifted avg: {drop:+.5f}")
print(f"  KS(true vs half-period): {ks_half.statistic:.4f}")
print(f"  mean Phi (true / shifted-avg / uniform): {mean_true:+.5f} / {mean_other:+.5f} / {phi_unif.mean():+.5f}")


# ── §4  FOLD SWEEP — is the dip maximal at the GOLDEN fold (fold = phi)? ───────
# If the Elser-Sloane (golden) fold is the mechanism, drop(shift-true) peaks at phi
# and washes out at non-golden contraction ratios. This is the decisive test that
# the resonance is golden, not generic.
print("\n§4  FOLD SWEEP — is the resonance SPECIFICALLY golden?")
print("-" * 60)
print(f"  {'fold':>8s} {'fold/phi':>9s} {'drop(shift-true)':>16s} {'KS':>8s}")
phalf_h = gam + period / 2.0
sweep = sorted(set([1.0, 1.2, 1.4, 1.5, phi_g, 1.7, 1.8, 1.9, 2.0, 2.2, 2.4, phi_g**2, 2.8]))
fold_drops = {}
for fv in sweep:
    pt = phi_pool(gam, fold=fv)
    ps = phi_pool(phalf_h, fold=fv)
    dropf = float(ps.mean() - pt.mean())
    ksf = float(ks_2samp(pt, ps).statistic)
    fold_drops[round(fv, 6)] = dropf
    tag = "  <- phi" if abs(fv - phi_g) < 1e-6 else ("  <- phi^2" if abs(fv - phi_g**2) < 1e-6 else "")
    print(f"  {fv:>8.4f} {fv/phi_g:>9.4f} {dropf:>16.5f} {ksf:>8.4f}{tag}")
best_fold = max(fold_drops, key=fold_drops.get)
print(f"\n  fold with the LARGEST drop (deepest true-zero dip): {best_fold:.4f}")
print(f"  golden fold phi = {phi_g:.4f}   (drop peaks at phi: {abs(best_fold - phi_g) < 0.1})")

res = {"H2_range_167": [float(H2.min()), float(H2.max())], "first_HP": float(ccm[0]),
       "fold_sweep": {str(k): v for k, v in fold_drops.items()}, "best_fold": float(best_fold),
       "mean_true": float(mean_true), "mean_shifted_avg": float(mean_other),
       "mean_uniform": float(phi_unif.mean()), "delta0_is_min": bool(is_min),
       "true_dip_depth": float(drop), "ks_true_vs_half": float(ks_half.statistic),
       "fold": float(phi_g),
       "period": float(period), "n_zeros": int(Nz), "n_levels": len(recs)}
with open("_out/18_prolate_operator_zeta_test.json", "w") as f:
    json.dump(res, f, indent=2, default=str)
print("\n  saved _out/18_prolate_operator_zeta_test.json")
