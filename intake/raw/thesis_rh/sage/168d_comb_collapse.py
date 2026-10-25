"""
168d_comb_collapse.py
Bench 168d (registration in proof.md 2026-07-04, BEFORE this run;
expectation sharpened by the ZonalPolynomial24 reading): the comb
COLLAPSES into the arch side's cos-sectors via Wiener-Khinchin (= the
multiplicative addition theorem integrated):
  (i)  A_g(log n) = (1/pi) * int ghat(tau)^2 cos(tau log n) dtau
       per prime power, machine precision;
  (ii) 2*comb = (2/pi) * int ghat^2 * D_x  with
       D_x(tau) = sum_{n<=x} Lambda(n) n^{-1/2} cos(tau log n);
  (iii) socket-6 normalization: W from 165's pieces = 2*M0^2 +
       (1/pi) int ghat^2 * (k - 2 D_x)  (the diagonal-plus-pole form).
Windows: the 167 modes at x = 5, 12. All residuals raw. 2026-07-04.
"""
import numpy as np
import mpmath as mp
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
mp.mp.dps = 30
TAU0 = 6.289835988836902
NW = 8001
TAU_MAX = 400.0
NTAU = 20000


def digamma_c(z):
    return complex(mp.digamma(z))


def arch_k(tau):
    return (digamma_c(0.25 + 0.5j * tau)).real - float(mp.log(mp.pi))


def smooth_transition(t):
    t = np.clip(t, 0.0, 1.0)
    a = np.exp(-1.0 / np.maximum(t, 1e-300))
    b = np.exp(-1.0 / np.maximum(1.0 - t, 1e-300))
    return a / (a + b)


def contdiff_bump(L, w):
    delta = min(L / 4.0, 0.25)
    aw = np.abs(w)
    inner = L / 2.0 - delta
    t = (L / 2.0 - aw) / delta
    out = np.where(aw <= inner, 1.0, smooth_transition(t))
    return np.where(aw >= L / 2.0, 0.0, out)


def primes_upto(N):
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    return np.nonzero(sieve)[0]


def make_modes(L):
    modes = [lambda w, L=L: np.cosh(w / 2.0) * contdiff_bump(L, w)]
    for j in range(1, 6):
        modes.append(lambda w, j=j, L=L: np.cos(2.0 * j * w) * contdiff_bump(L, w))
    return modes


data = {"levels": {}}
checks = {}
for x_level in [5.0, 12.0]:
    L = float(np.log(x_level))
    ws = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = ws[1] - ws[0]
    taus = np.linspace(1e-8, TAU_MAX, NTAU)
    kvals = np.array([arch_k(t) for t in taus])
    # prime powers up to x
    pps = []
    for p in primes_upto(int(x_level) + 1):
        pk = p
        while pk <= x_level:
            pps.append((pk, float(np.log(p))))
            pk *= p
    lvl = {"L": L, "x": x_level, "prime_powers": [pp[0] for pp in pps], "modes": []}
    for mi, m in enumerate(make_modes(L)):
        gv = m(ws)
        ghat = np.array([float(np.trapz(gv * np.cos(t * ws), dx=dw)) for t in taus])
        pole = float(np.trapz(gv * np.exp(-ws / 2.0), dx=dw))
        # (i) per prime power: autocorrelation vs spectral rep
        rows = []
        comb_direct = 0.0
        Dx = np.zeros_like(taus)
        for (pk, lam) in pps:
            ln = float(np.log(pk))
            mask = (ws + ln >= -L / 2.0) & (ws + ln <= L / 2.0)
            A_direct = float(np.trapz(gv[mask] * m(ws[mask] + ln), dx=dw)) if mask.any() else 0.0
            A_spectral = float((1.0 / np.pi) * np.trapz(ghat ** 2 * np.cos(taus * ln), taus))
            rows.append({"pk": pk, "A_direct": A_direct, "A_spectral": A_spectral,
                         "residual": A_direct - A_spectral})
            comb_direct += lam / np.sqrt(float(pk)) * A_direct
            Dx += lam / np.sqrt(float(pk)) * np.cos(taus * ln)
        # (ii) the collapsed comb
        comb_collapsed = float((1.0 / np.pi) * np.trapz(ghat ** 2 * Dx, taus))
        # (iii) W both ways
        near = float((1.0 / np.pi) * np.trapz(
            (ghat ** 2 * kvals)[taus <= TAU0], taus[taus <= TAU0]))
        far = float((1.0 / np.pi) * np.trapz(
            (ghat ** 2 * kvals)[taus > TAU0], taus[taus > TAU0]))
        W_pieces = 2.0 * pole ** 2 + near + far - 2.0 * comb_direct
        W_diag = 2.0 * pole ** 2 + float((1.0 / np.pi) * np.trapz(
            ghat ** 2 * (kvals - 2.0 * Dx), taus))
        lvl["modes"].append({
            "mode": mi, "pole": pole,
            "autocorr_max_abs_residual": max(abs(r["residual"]) for r in rows),
            "autocorr_rows": rows,
            "comb_direct": comb_direct, "comb_collapsed": comb_collapsed,
            "comb_residual": comb_direct - comb_collapsed,
            "W_pieces": W_pieces, "W_diag": W_diag,
            "W_residual": W_pieces - W_diag})
        print("  x=%g mode %d: autocorr max res %.2e | comb res %.2e | W res %.2e"
              % (x_level, mi, lvl["modes"][-1]["autocorr_max_abs_residual"],
                 lvl["modes"][-1]["comb_residual"], lvl["modes"][-1]["W_residual"]),
              flush=True)
    data["levels"]["%g" % x_level] = lvl

worst_auto = max(m["autocorr_max_abs_residual"]
                 for lv in data["levels"].values() for m in lv["modes"])
worst_comb = max(abs(m["comb_residual"])
                 for lv in data["levels"].values() for m in lv["modes"])
worst_W = max(abs(m["W_residual"])
              for lv in data["levels"].values() for m in lv["modes"])
checks["P-168d-i autocorr identity (max res <= 1e-6)"] = bool(worst_auto <= 1e-6)
checks["P-168d-ii comb collapse (max res <= 1e-6)"] = bool(worst_comb <= 1e-6)
checks["P-168d-iii W diagonal-plus-pole (max res <= 1e-6)"] = bool(worst_W <= 1e-6)
data["runtime_seconds"] = float(time.time() - T0)

print("=" * 70)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  worst: auto %.2e comb %.2e W %.2e  (%.0fs)"
      % (len(checks) - nfail, len(checks), worst_auto, worst_comb, worst_W,
         data["runtime_seconds"]))
os.makedirs(OUTDIR, exist_ok=True)
with open(os.path.join(OUTDIR, "168d_comb_collapse.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/168d_comb_collapse.json")
