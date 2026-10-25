"""
181_full_stability_test.py
The full stability test: W(x,g) = 2*M0(g)^2 + (1/pi)*int_(0,inf) ghat(tau)^2*k(tau)
dtau - 2*comb(x,g) >= 0, exactly as RiemannHypothesis.WeilForm.weilForm /
Payment.mirrorMode / ArchKernel define it (line-for-line match to 165's proven
transcription -- same tau0 split, same digamma kernel, same ContDiffBump taper).

Tests SIX window shapes (not just the mirror mode) across L = 4..20, step 2:
  mirror:    cosh(w/2) * beta(w)               -- the proven carrier
  farwin:    cos(30*w) * beta(w)                -- 165's falsification witness
  wide1:     cos(2*w) * beta(w)
  wide2:     cos(6*w) * beta(w)
  poly:      w^2 * beta(w)
  flat:      beta(w)                            -- the constant/DC mode
beta(w) = ContDiffBump taper (Mathlib smoothTransition), delta = min(L/4, 1/4).

This is the decisive test of Stability itself (StabilityHypothesis: W(x,g) >= 0
for every window g, every level x), not a proxy or a sub-component. Numbers
only. Uses an efficient numpy sieve (not per-n scans) and saves incrementally
per (L, shape) cell to _out/181_cells/, resumable.
Run: sage 181_full_stability_test.py  (.py: the preparser object-poisons
numpy/matrix mixes, per 163's own convention). Date 2026-07-07.
"""

import json, os, time
import numpy as np
from sage.all import RealField, CC, pi, psi, parallel, log

R = RealField(100)
PI = R(pi)
LNPI = R(log(pi))


def k_arch(tau):
    s = CC(0.25, 0.5 * tau)
    return float(R(psi(s).real()) - LNPI)


def smooth_transition(t):
    t = np.clip(np.asarray(t, dtype=float), 0.0, 1.0)
    out = np.zeros_like(t)
    inner = (t > 0) & (t < 1)
    ti = t[inner]
    a = np.exp(-1.0 / ti)
    b = np.exp(-1.0 / (1.0 - ti))
    out[inner] = a / (a + b)
    out[t >= 1] = 1.0
    return out


def beta_arr(w, L):
    delta = min(L / 4.0, 0.25)
    r_in, r_out = L / 2.0 - delta, L / 2.0
    aw = np.abs(w)
    return np.where(aw >= r_out, 0.0, smooth_transition((r_out - aw) / (r_out - r_in)))


SHAPES = {
    "mirror": lambda w, L: np.cosh(w / 2.0) * beta_arr(w, L),
    "farwin": lambda w, L: np.cos(30.0 * w) * beta_arr(w, L),
    "wide1": lambda w, L: np.cos(2.0 * w) * beta_arr(w, L),
    "wide2": lambda w, L: np.cos(6.0 * w) * beta_arr(w, L),
    "poly": lambda w, L: (w ** 2) * beta_arr(w, L),
    "flat": lambda w, L: beta_arr(w, L),
}

TAU0 = 6.289835988836902


def sieve_prime_powers(N):
    N = int(N)
    lam = np.zeros(N + 1)
    is_comp = np.zeros(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if not is_comp[p]:
            lp = float(np.log(p))
            pk = p
            while pk <= N:
                lam[pk] = lp
                pk *= p
            is_comp[p * p::p] = True
    ns = np.nonzero(lam)[0]
    return [(int(n), float(lam[n])) for n in ns]


def weil_pieces(L, shape_name):
    NW = 8001
    w = np.linspace(-L / 2.0, L / 2.0, NW)
    dw = w[1] - w[0]
    g = SHAPES[shape_name](w, L)
    M0 = float(np.trapezoid(g * np.exp(-w / 2.0), dx=dw))
    pole = 2.0 * M0 ** 2

    t_near = np.linspace(1e-6, TAU0, 1601)
    t_far1 = np.linspace(TAU0, 80.0, 3200)
    t_far2 = np.geomspace(80.0, 4000.0, 1800)

    def band(ts):
        gh = np.array([np.trapezoid(g * np.cos(t * w), dx=dw) for t in ts])
        kv = np.array([k_arch(t) for t in ts])
        return float(np.trapezoid(gh * gh * kv, ts))

    near = (1.0 / float(pi)) * band(t_near)
    far = (1.0 / float(pi)) * (band(t_far1) + band(t_far2))

    x = float(np.exp(L))
    pps = sieve_prime_powers(x)
    comb = 0.0
    for (n, lam) in pps:
        t = float(np.log(n))
        if t >= L:
            continue
        wg = np.linspace(-L / 2.0, L / 2.0 - t, 2001)
        gwg = SHAPES[shape_name](wg, L)
        gwg_sh = SHAPES[shape_name](wg + t, L)
        A = float(np.trapezoid(gwg * gwg_sh, dx=(wg[1] - wg[0])))
        comb += lam / np.sqrt(float(n)) * A

    W = pole + near + far - 2.0 * comb
    return dict(L=L, shape=shape_name, M0=M0, pole=pole, near=near, far=far,
                comb=comb, W=W, teeth=len(pps))


BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out", "181_cells")
os.makedirs(OUTDIR, exist_ok=True)


@parallel(ncpus=7)
def stability_cell(L, shape_name):
    cell_path = os.path.join(OUTDIR, f"L{L:04.1f}_{shape_name}.json")
    if os.path.exists(cell_path):
        with open(cell_path) as f:
            return json.load(f)
    row = weil_pieces(L, shape_name)
    tmp_path = cell_path + ".tmp"
    with open(tmp_path, "w") as f:
        json.dump(row, f, indent=1)
    os.replace(tmp_path, cell_path)
    return row


T0 = time.time()
# Confirmed against 165b's exact numbers at the small (mirror-only, 3-level)
# scale first (2026-07-07) -- now extending to the full shape x L-range sweep.
Ls = [4.0 + 2.0 * i for i in range(9)]  # 4.0 .. 20.0, step 2.0
cells = [(L, s) for L in Ls for s in SHAPES]

print(f"dispatching {len(cells)} cells ({len(Ls)} levels x {len(SHAPES)} shapes) "
      f"across 7 workers...", flush=True)
results = []
for ((args, kwargs), row) in stability_cell(cells):
    results.append(row)
    print(f"CELL DONE  L={row['L']:6.1f} shape={row['shape']:>7} pole={row['pole']:12.4f} "
          f"near={row['near']:10.4f} far={row['far']:8.4f} comb={row['comb']:14.4f} "
          f"W={row['W']:+.4e} teeth={row['teeth']}  ({time.time()-T0:.0f}s elapsed)",
          flush=True)

results.sort(key=lambda r: (r["shape"], r["L"]))

report = {}
for shape_name in SHAPES:
    rows_s = [r for r in results if r["shape"] == shape_name]
    if not rows_s:
        continue
    rows_s.sort(key=lambda r: r["L"])
    neg_Ls = [r["L"] for r in rows_s if r["W"] < 0]
    report[shape_name] = dict(negative_Ls=neg_Ls,
                               W_first=rows_s[0]["W"], W_last=rows_s[-1]["W"],
                               all_nonneg=bool(len(neg_Ls) == 0))
    status = "ALL W>=0" if not neg_Ls else f"W<0 at L={neg_Ls}"
    print(f"\nshape={shape_name}: {status}  (W: {rows_s[0]['W']:+.4e} -> {rows_s[-1]['W']:+.4e})",
          flush=True)

with open(os.path.join(BASE, "_out", "181_full_stability_test.json"), "w") as f:
    json.dump(dict(script="181_full_stability_test", rows=results, report=report,
                    runtime_seconds=time.time() - T0), f, indent=1)
print(f"\nALL DONE saved -> _out/181_full_stability_test.json  ({time.time()-T0:.0f}s total)",
      flush=True)
