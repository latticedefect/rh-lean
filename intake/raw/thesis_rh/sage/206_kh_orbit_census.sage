"""
206_kh_orbit_census.sage — 2026-07-11

The Kronecker-Hurwitz orbit census across levels n <= N_MAX.
(a) per tooth (n, t), t^2 <= 4n: discriminant N = 4n - t^2, weight
    H(N) (PARI qfbhclassno; H(0) = -1/12), eccentricity e = |t|/(2 sqrt n),
    angle theta = arccos(t / (2 sqrt n)), conic type;
(b) the H-weighted theta histogram vs the semicircle density
    (2/pi) sin^2(theta) and vs Kesten-McKay at q = 2, at growing level
    cutoffs (L1 and max bin deviations);
(c) parabolic boundary mass (perfect-square teeth, weight -1/12 each)
    vs elliptic mass, per level and cumulative;
(d) hyperbolic side lambda(n) = sum_{d|n} min(d, n/d) vs elliptic
    totals; per-n KH gate 2 sigma_1(n) = sum H + lambda over the range.
Output: _out/206_kh_orbit_census.json
"""
import json, os, math

OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUTDIR, exist_ok=True)

N_MAX = 300
NBINS = 40
CUTS = [50, 100, 200, 300]


def hurwitz(N):
    if N == 0:
        return QQ(-1) / 12
    if N % 4 in (1, 2):
        return QQ(0)
    return QQ(pari(N).qfbhclassno())


def lam(n):
    return sum(min(d, n // d) for d in divisors(n))


# (a) the census
teeth = []          # elliptic teeth only (t^2 < 4n, H > 0 possible)
parab = []          # parabolic teeth (t^2 = 4n)
kh_gate_fail = []
per_n = {}
for n in range(1, N_MAX + 1):
    tmax = int(math.isqrt(4 * n))
    Hsum = QQ(0)
    ell_mass = QQ(0)
    par_mass = QQ(0)
    for t in range(-tmax, tmax + 1):
        N_disc = 4 * n - t * t
        H = hurwitz(N_disc)
        Hsum += H
        if N_disc == 0:
            par_mass += H
            parab.append({"n": int(n), "t": int(t)})
        elif H != 0:
            e = abs(t) / (2.0 * math.sqrt(n))
            theta = math.acos(max(-1.0, min(1.0, t / (2.0 * math.sqrt(n)))))
            ell_mass += H
            teeth.append({"n": int(n), "t": int(t), "N": int(N_disc),
                          "H": float(H), "e": float("%.8f" % e),
                          "theta": float("%.8f" % theta)})
    L = lam(n)
    gate = (2 * sigma(n, 1) == Hsum + L)
    if not gate:
        kh_gate_fail.append(int(n))
    per_n[n] = {"ell_mass": float(ell_mass), "par_mass": float(par_mass),
                "lambda": int(L), "sigma1": int(sigma(n, 1)),
                "gate": bool(gate)}

# (b) weighted theta histograms vs references, at growing cutoffs
PIf = float(pi)


def km_density_norm(theta, q):
    # f_q(theta) = (q+1) sin^2 / (pi ((q+1)^2/(4q) - cos^2)) * (1/normalizer)
    c = math.cos(theta)
    denom = (q + 1) ** 2 / (4.0 * q) - c * c
    if denom <= 0:
        return 0.0
    return (q + 1) * (math.sin(theta) ** 2) / (PIf * denom)


def bin_masses(density, nbins, npts=2000):
    # numeric bin integrals of a density on [0, pi]
    masses = [0.0] * nbins
    h = PIf / npts
    for i in range(npts):
        th = (i + 0.5) * h
        b = min(nbins - 1, int(th / (PIf / nbins)))
        masses[b] += density(th) * h
    tot = sum(masses)
    return [m / tot for m in masses]


semi_bins = bin_masses(lambda th: (2.0 / PIf) * math.sin(th) ** 2, NBINS)
km2_bins = bin_masses(lambda th: km_density_norm(th, 2.0), NBINS)

hist_results = {}
for cut in CUTS:
    w = [0.0] * NBINS
    for tooth in teeth:
        if tooth["n"] <= cut:
            b = min(NBINS - 1, int(tooth["theta"] / (PIf / NBINS)))
            w[b] += tooth["H"]
    tot = sum(w)
    wn = [x / tot for x in w]
    l1_semi = sum(abs(a - b) for a, b in zip(wn, semi_bins))
    l1_km2 = sum(abs(a - b) for a, b in zip(wn, km2_bins))
    max_semi = max(abs(a - b) for a, b in zip(wn, semi_bins))
    hist_results[str(cut)] = {
        "total_elliptic_mass": float("%.4f" % tot),
        "L1_vs_semicircle": float("%.6f" % l1_semi),
        "L1_vs_KM_q2": float("%.6f" % l1_km2),
        "max_vs_semicircle": float("%.6f" % max_semi)}

# (c) paid-mode (parabolic) fraction, cumulative
cum = {}
ell_c = 0.0
par_c = 0.0
lam_c = 0
sig_c = 0
for n in range(1, N_MAX + 1):
    ell_c += per_n[n]["ell_mass"]
    par_c += per_n[n]["par_mass"]
    lam_c += per_n[n]["lambda"]
    sig_c += per_n[n]["sigma1"]
    if n in CUTS:
        cum[str(n)] = {"elliptic": float("%.4f" % ell_c),
                       "parabolic": float("%.6f" % par_c),
                       "lambda_hyperbolic": int(lam_c),
                       "two_sigma1": int(2 * sig_c),
                       "parabolic_over_elliptic":
                           float("%.8f" % (par_c / ell_c)),
                       "hyperbolic_over_elliptic":
                           float("%.6f" % (lam_c / ell_c))}

out = {"N_MAX": int(N_MAX), "n_teeth_elliptic": int(len(teeth)),
       "n_parabolic": int(len(parab)),
       "kh_gate_failures": kh_gate_fail,
       "histograms": hist_results, "cumulative": cum}
print(json.dumps(out, indent=1))
out["teeth_sample_n_le_12"] = [t for t in teeth if t["n"] <= 12]
with open(os.path.join(OUTDIR, "206_kh_orbit_census.json"), "w") as fh:
    json.dump(out, fh, indent=1)
print("saved")
