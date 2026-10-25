"""
56_convergence_reattack.sage  -- DATA ONLY (no conclusions baked)
Reattack the spheroid-prolate connect via CONVERGENCE, not a single level.

The correction (Tom, 2026-07-01): the finite cuspidal core is blind to zeta AT level 167,
but the mechanism is the Ricci-flow CONVERGENCE (B_2 -> continuum xp), which symmetrizes
(D = stationary measure) AND carries the finite scaffold to zeta. So the honest test is:
does the resonance with zeta's zeros STRENGTHEN as the level p climbs toward the continuum?

Data: _out/09_spectra.jsonl (1221 primes, p = 23..9973, Hecke freq q=2, cuspidal spectra).
Eigenvalues are symmetrization-invariant, so we use evs directly (S = D^{1/2}BD^{-1/2} has B's spectrum).

Metric (same as 28): Phi(t) = mean over cuspidal eigenvalues of log|1 - lam*u + q*u^2|,
  u = q^{-1/2} e^{-i t log q}.  Resonance = drop of Phi at the true gamma_n vs phase-shifted controls.
Test: bin the 1221 primes by level; is the drop / KS-significance MONOTONE-STRENGTHENING with level?
  strengthening -> convergence to zeta (the transfer is real);  flat -> cuspidal stays blind.
DATE: 2026-07-01
"""
import json
import numpy as np
from mpmath import mp, zetazero
from scipy.stats import ks_2samp

mp.dps = 30
q = 2.0
logq = np.log(q)
period = 2.0 * np.pi / logq
NG = 100
gam = np.array([float(zetazero(n).imag) for n in range(1, NG + 1)])

# ---- load spectra, drop the Eisenstein photon (max ev = q+1), keep cuspidal ----
recs = []
for line in open("_out/09_spectra.jsonl"):
    d = json.loads(line)
    ev = np.array(sorted(d["evs"], reverse=True), dtype=float)
    if ev.size >= 2:
        recs.append((int(d["p"]), ev[1:]))          # cuspidal = drop Eisenstein
recs.sort(key=lambda t: t[0])
levels = np.array([p for p, _ in recs])
print("loaded %d primes, level %d..%d, q=2" % (len(recs), levels.min(), levels.max()))


def phi_stack(bin_evs, heights):
    """per-(prime,height) mean log|1 - lam u + q u^2|; returns flat array over the bin."""
    u = (q ** -0.5) * np.exp(-1j * np.asarray(heights, float) * logq)
    out = []
    for ev in bin_evs:
        Pf = 1.0 - ev[:, None] * u[None, :] + q * (u * u)[None, :]
        out.append(np.mean(np.log(np.abs(Pf) + 1e-300), axis=0))
    return np.concatenate(out)


# ---- bin by level (equal-count bins) and measure the resonance per bin ----
NB = 6
edges = np.quantile(levels, np.linspace(0, 1, NB + 1))
deltas = np.linspace(0.0, period, 9)[1:]        # phase-shifted controls (Delta>0)

print("\n bin   level range      n_primes  n_evs   drop(true-shift)   KS(true|half)   KS p-value")
print("-" * 92)
rows = []
for b in range(NB):
    lo, hi = edges[b], edges[b + 1]
    sel = [ev for p, ev in recs if (lo <= p <= hi if b == NB - 1 else lo <= p < hi)]
    if not sel:
        continue
    nev = int(sum(len(ev) for ev in sel))
    phi_true = phi_stack(sel, gam)
    phi_shifts = [phi_stack(sel, gam + D) for D in deltas]
    phi_half = phi_stack(sel, gam + period / 2.0)
    drop = float(phi_true.mean() - np.mean([ps.mean() for ps in phi_shifts]))
    ks = ks_2samp(phi_true, phi_half)
    rows.append({"bin": b, "lo": float(lo), "hi": float(hi), "n_primes": len(sel),
                 "n_evs": nev, "drop": drop, "ks": float(ks.statistic), "ks_p": float(ks.pvalue),
                 "med_level": float(np.median([p for p, ev in recs if (lo <= p <= hi)]))})
    print("  %d   [%5d, %5d]   %6d   %6d    %+.6f       %.5f      %.2e"
          % (b, lo, hi, len(sel), nev, drop, ks.statistic, ks.pvalue))

# ---- the convergence verdict: trend of |drop| and KS with level ----
med = np.array([r["med_level"] for r in rows])
drp = np.array([abs(r["drop"]) for r in rows])
kss = np.array([r["ks"] for r in rows])
# correlation of the signal with log(level) -> positive = strengthening = convergence
c_drop = float(np.corrcoef(np.log(med), drp)[0, 1])
c_ks = float(np.corrcoef(np.log(med), kss)[0, 1])
print("\nCONVERGENCE TREND (does the signal strengthen with level?):")
print("  corr( |drop| , log level ) = %+.3f   (positive => strengthening => convergence)" % c_drop)
print("  corr(  KS    , log level ) = %+.3f" % c_ks)
print("  |drop| first bin -> last bin: %.6f -> %.6f" % (drp[0], drp[-1]))
print("  KS     first bin -> last bin: %.5f -> %.5f" % (kss[0], kss[-1]))

out = {"levels": [int(levels.min()), int(levels.max())], "bins": rows,
       "corr_drop_vs_loglevel": c_drop, "corr_ks_vs_loglevel": c_ks}
with open("_out/56_convergence_reattack.json", "w") as f:
    json.dump(out, f, indent=2)
print("\nsaved _out/56_convergence_reattack.json")
