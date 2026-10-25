"""
180b_tapered_margin_sage.sage
SageMath cross-check of 180's comprehensive tapered mirror-mode margin test
(PaymentRegimes.mirrorMargin_large's actual target -- the smooth cos^2-taper
carrier, NOT the sharp-carrier reduction 175/177 test). Uses Sage's own
digamma (psi, PARI-backed) and numerical_integral (QUADPACK, with reported
error bounds) instead of mpmath/numpy, per Tom's request for the more
reliable native tooling.

margin(L) = 2*M0^2 + (1/pi)*int_{(0,inf)} ghat(tau)^2*k(tau) dtau - 2*comb(L)
g(w) = cosh(w/2)*beta(w), beta = cos^2 edge taper, delta = min(L/4, dmax).
k(tau) = Re(psi(1/4 + i*tau/2)) - ln(pi).

L range: 2.0 .. 12.0, step 2.0 (matching 170/171's proven-feasible range;
NOT the earlier 2..24 attempt, which used a naive O(n) prime-power scan and
never finished at large L -- fixed here via a numpy sieve). Saves ONE file
per cell, incrementally, resumable (skip cells whose file already exists) --
per the standing rule against baking a summary into an expensive run and
discarding the per-cell raw. Data only. Date 2026-07-07.
"""

import json, os, time
import numpy as np

R = RealField(100)
PI = R(pi)
LNPI = R(log(pi))


def beta(w, L, delta):
    rIn = L / 2 - delta
    rOut = L / 2
    a = abs(w)
    if a <= rIn:
        return R(1)
    if a >= rOut:
        return R(0)
    return cos(PI / 2 * (a - rIn) / delta) ** 2


def g_of(w, L, delta):
    return cosh(w / 2) * beta(w, L, delta)


def k_arch(tau):
    s = CC(0.25, 0.5 * tau)
    return R(psi(s).real()) - LNPI


def M0_integral(L, delta):
    val, err = numerical_integral(lambda w: g_of(R(w), L, delta) * exp(-R(w) / 2),
                                    -float(L) / 2, float(L) / 2)
    return R(val), R(err)


def autocorr(u, L, delta):
    lo = max(-float(L) / 2, -float(L) / 2 - float(u))
    hi = min(float(L) / 2, float(L) / 2 - float(u))
    if hi <= lo:
        return R(0), R(0)
    val, err = numerical_integral(
        lambda w: g_of(R(w), L, delta) * g_of(R(w) + u, L, delta), lo, hi)
    return R(val), R(err)


def sieve_prime_powers(N):
    """Efficient (numpy sieve) prime-power detection up to N -- replaces the
    earlier O(N) per-n is_prime_power() scan, which never finished for
    N = e^24 =~ 2.6e10. Returns list of (n, log(p)) for n = p^k <= N."""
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


def ghat_integral(tau, L, delta):
    val, err = numerical_integral(
        lambda w: g_of(R(w), L, delta) * cos(R(tau) * R(w)), -float(L) / 2, float(L) / 2)
    return R(val), R(err)


def arch_integral(L, delta):
    # two-part tau grid matching 170/171's proven-accurate density: dense near
    # 0 (where k(tau) and ghat(tau)^2 vary fastest), sparser in the tail.
    # An earlier single-part, 400-point grid to tau=300 under-resolved this and
    # produced a ~5% error in `arch`, propagating into a wrong-signed margin --
    # caught by direct comparison against 170's saved output (this session).
    taus = ([1e-4 + (20.0 - 1e-4) * i / 3999 for i in range(4000)]
            + [20.0 + (300.0 - 20.0) * i / 2999 for i in range(1, 3000)])
    vals = []
    for t in taus:
        gh, _ = ghat_integral(t, L, delta)
        kv = k_arch(t)
        vals.append(float(gh) ** 2 * float(kv))
    total = 0.0
    for i in range(len(taus) - 1):
        total += 0.5 * (vals[i] + vals[i + 1]) * (taus[i + 1] - taus[i])
    return R(total) / PI


def margin_at(L, delta):
    M0, m0err = M0_integral(L, delta)
    pole = 2 * M0 ** 2
    arch = arch_integral(L, delta)
    pps = sieve_prime_powers(exp(float(L)))
    comb = R(0)
    for (n, lam) in pps:
        u = float(np.log(n))
        if u >= float(L):
            continue
        A, _ = autocorr(R(u), L, delta)
        comb += R(lam) / R(n).sqrt() * A
    margin = pole + arch - 2 * comb
    paid = pole + arch
    rho = 2 * comb / paid if paid != 0 else None
    return dict(L=float(L), delta=float(delta), M0=float(M0), pole=float(pole),
                arch=float(arch), comb=float(comb), margin=float(margin),
                paid=float(paid), rho=(float(rho) if rho is not None else None))


BASE = os.path.dirname(os.path.abspath(__file__)) if '__file__' in globals() else os.getcwd()
OUTDIR = os.path.join(BASE, "_out", "180b_cells")
os.makedirs(OUTDIR, exist_ok=True)


@parallel(ncpus=7)
def margin_cell(L, tname, delta):
    cell_path = os.path.join(OUTDIR, f"L{L:04.1f}_{tname.replace('/', '-')}.json")
    if os.path.exists(cell_path):
        with open(cell_path) as f:
            return json.load(f)
    row = margin_at(L, delta)
    row["taper"] = tname
    tmp_path = cell_path + ".tmp"
    with open(tmp_path, "w") as f:
        json.dump(row, f, indent=1)
    os.replace(tmp_path, cell_path)
    return row


T0 = time.time()
Ls = [2.0 + 2.0 * i for i in range(6)]  # 2.0 .. 12.0, step 2.0
cells = [(L, "3/20", min(L / 4, 0.15)) for L in Ls] + [(L, "1/L", 1.0 / L) for L in Ls]

print(f"dispatching {len(cells)} cells across 7 workers (each cell saves to "
      f"_out/180b_cells/ as it completes)...", flush=True)
results = []
for ((args, kwargs), row) in margin_cell(cells):
    results.append(row)
    print(f"CELL DONE  L={row['L']:6.1f} taper={row['taper']:>6} pole={row['pole']:12.4f} "
          f"arch={row['arch']:10.4f} comb={row['comb']:12.4f} margin={row['margin']:12.4f} "
          f"rho={row['rho']:10.5f}  ({time.time()-T0:.0f}s elapsed)", flush=True)

results.sort(key=lambda r: (r["taper"], r["L"]))

report = {}
for tname in ["3/20", "1/L"]:
    rows_t = [r for r in results if r["taper"] == tname]
    rows_t.sort(key=lambda r: r["L"])
    neg_Ls = [r["L"] for r in rows_t if r["margin"] < 0]
    L0 = None
    for i in range(len(rows_t)):
        if all(rows_t[j]["margin"] >= 0 for j in range(i, len(rows_t))):
            L0 = rows_t[i]["L"]
            break
    report[tname] = dict(negative_Ls=neg_Ls, eventual_L0_on_grid=L0,
                          rho_first=rows_t[0]["rho"], rho_last=rows_t[-1]["rho"],
                          margin_first=rows_t[0]["margin"], margin_last=rows_t[-1]["margin"])
    print(f"\ntaper={tname}: negative at L={neg_Ls}, eventual L0 (on this grid) = {L0}, "
          f"rho {rows_t[0]['rho']:.5f} -> {rows_t[-1]['rho']:.5f}", flush=True)

with open(os.path.join(BASE, "_out", "180b_tapered_margin_sage.json"), "w") as f:
    json.dump(dict(script="180b_tapered_margin_sage", rows=results, eventual_report=report,
                    runtime_seconds=time.time() - T0), f, indent=1)
print(f"\nALL DONE saved -> _out/180b_tapered_margin_sage.json  ({time.time()-T0:.0f}s total)",
      flush=True)
