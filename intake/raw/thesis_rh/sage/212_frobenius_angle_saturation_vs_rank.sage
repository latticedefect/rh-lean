"""
212_frobenius_angle_saturation_vs_rank.sage  (2026-08-23)

Frobenius angles theta_p = arccos(a_p / 2 sqrt p) and Hasse-extremality
s_p = -a_p / (2 sqrt p) for the 303 leaderboard curves (+ 6 reference
curves) at good primes p <= P.  Per curve: a_q at framework primes,
running mean of s_p, saturation depth, angle histograms (small / large p),
Nagao-type sum.  Aggregated by rank band; rank correlations.
Raw a_p lists saved per curve.
"""
import json, os, time
from math import sqrt, acos, pi, log, floor

P = int(2000)
FRAMEWORK_Q = [int(q) for q in (2, 3, 5, 7, 11, 13)]
CUTS = [int(c) for c in (10, 30, 100, 300, 1000, 2000)]
NBINS = int(6)
IN = "../../05_brandt_hamiltonian/sage/_in/elliptic_rank_leaderboard_2026-08-23.json"
OUT_JSON = "_out/212_frobenius_angle_saturation_vs_rank.json"
OUT_TXT = "_out/212_frobenius_angle_saturation_vs_rank.txt"
os.makedirs("_out", exist_ok=True)

raw = json.load(open(IN))
rows = []
for r in raw["curves"] if "curves" in raw else list(raw.values())[0]:
    rows.append({"id": str(r["id"]), "rank": int(r["rank_lower_bound"]),
                 "ainvs": [QQ(a) for a in r["ainvs"]],
                 "bad": [ZZ(p) for p in r["bad_primes"]]})
for lab, rk in [("11a1", 0), ("37a1", 1), ("389a1", 2), ("5077a1", 3), ("197a1", 1), ("32a2", 0)]:
    E = EllipticCurve(lab)
    rows.append({"id": lab, "rank": rk, "ainvs": list(E.a_invariants()),
                 "bad": [p for p, _ in factor(E.conductor())]})

PRIMES = list(primes(P + 1))

@parallel(ncpus=7)
def work(idx):
    r = rows[idx]
    E = EllipticCurve(QQ, r["ainvs"])
    apl = E.aplist(P)
    bad = set(int(p) for p in r["bad"])
    good = [(int(p), int(a)) for p, a in zip(PRIMES, apl) if int(p) not in bad]
    s = [(-a / (2.0 * sqrt(p))) for p, a in good]
    th = [acos(max(-1.0, min(1.0, a / (2.0 * sqrt(p))))) for p, a in good]
    # framework primes
    fw = {}
    for q in FRAMEWORK_Q:
        if q in bad:
            fw[str(q)] = {"ap": None, "bad": True}
        else:
            a = int(apl[PRIMES.index(q)])
            hmin = -int(floor(2 * sqrt(q)))
            fw[str(q)] = {"ap": a, "bad": False, "hasse_min": hmin, "at_min": bool(a == hmin),
                          "points": int(q + 1 - a)}
    # running means at cuts
    run = {}
    for X in CUTS:
        vals = [sv for (p, a), sv in zip(good, s) if p <= X]
        run[str(X)] = (sum(vals) / len(vals)) if vals else None
    # saturation depth: largest prime X with running mean s (p<=X) >= 1/2
    acc = 0.0; n = 0; depth = 0; depth_idx = 0
    for (p, a), sv in zip(good, s):
        acc += sv; n += 1
        if acc / n >= 0.5:
            depth = p; depth_idx = n
    # angle histograms
    def hist(lo, hi):
        h = [0] * NBINS
        for (p, a), t in zip(good, th):
            if lo < p <= hi:
                b = min(NBINS - 1, int(t / pi * NBINS)); h[b] += 1
        return h
    h_small = hist(0, 100); h_mid = hist(100, 300); h_large = hist(300, P)
    # Nagao-type sum
    nagao = sum((-a) * log(p) / p for p, a in good)
    return {"id": r["id"], "rank": r["rank"], "n_good": len(good),
            "framework": fw, "running_mean_s": run,
            "sat_depth_prime": int(depth), "sat_depth_count": int(depth_idx),
            "hist_small": h_small, "hist_mid": h_mid, "hist_large": h_large,
            "nagao_2000": float(nagao),
            "ap_raw": [[p, a] for p, a in good]}

t0 = time.time()
results = {}
for (args, kw), res in work(list(range(len(rows)))):
    results[res["id"]] = res
elapsed = time.time() - t0

# Sato-Tate reference histogram (2/pi) sin^2 over NBINS bins
import numpy as np
edges = [k * pi / NBINS for k in range(NBINS + 1)]
st = []
for k in range(NBINS):
    lo, hi = edges[k], edges[k + 1]
    st.append((hi - lo) / 2 - (np.sin(2 * hi) - np.sin(2 * lo)) / 4)
st = [float(v / sum(st)) for v in st]

# aggregation by rank band
bands = [(int(a), int(b)) for a, b in ((0, 5), (6, 10), (11, 15), (16, 20), (21, 25), (26, 31))]
def band_of(rk):
    for lo, hi in bands:
        if lo <= rk <= hi: return "%d-%d" % (lo, hi)
    return "?"
agg = {}
for res in results.values():
    b = band_of(res["rank"]); agg.setdefault(b, []).append(res)

def mean(xs):
    xs = [x for x in xs if x is not None]
    return (sum(xs) / len(xs)) if xs else None

summary = {}
for b, lst in agg.items():
    d = {"n": len(lst), "ranks": sorted(set(x["rank"] for x in lst))}
    for X in CUTS:
        d["mean_s_le_%d" % X] = mean([x["running_mean_s"][str(X)] for x in lst])
    d["mean_sat_depth_prime"] = mean([x["sat_depth_prime"] for x in lst])
    d["mean_sat_depth_count"] = mean([x["sat_depth_count"] for x in lst])
    d["mean_nagao_2000"] = mean([x["nagao_2000"] for x in lst])
    for q in FRAMEWORK_Q:
        vals = [x["framework"][str(q)] for x in lst if not x["framework"][str(q)]["bad"]]
        d["q%d_frac_at_hasse_min" % q] = (sum(1 for v in vals if v["at_min"]) / len(vals)) if vals else None
        d["q%d_mean_ap" % q] = mean([v["ap"] for v in vals])
        d["q%d_n_good" % q] = len(vals)
    for key in ["hist_small", "hist_mid", "hist_large"]:
        tot = [0] * NBINS
        for x in lst:
            for k in range(NBINS): tot[k] += x[key][k]
        T = sum(tot)
        d[key + "_frac"] = [float(v / T) if T else None for v in tot]
    summary[b] = d

# rank correlations across all curves (Spearman, manual)
def spearman(xs, ys):
    pairs = [(x, y) for x, y in zip(xs, ys) if x is not None and y is not None]
    if len(pairs) < 3: return None
    def ranks(v):
        order = sorted(range(len(v)), key=lambda i: v[i]); rk = [0] * len(v)
        i = 0
        while i < len(order):
            j = i
            while j + 1 < len(order) and v[order[j + 1]] == v[order[i]]: j += 1
            for k in range(i, j + 1): rk[order[k]] = (i + j) / 2 + 1
            i = j + 1
        return rk
    rx = ranks([p[0] for p in pairs]); ry = ranks([p[1] for p in pairs])
    return float(np.corrcoef(rx, ry)[0, 1])

allres = list(results.values())
rk = [x["rank"] for x in allres]
corr = {}
for X in CUTS:
    corr["s_le_%d" % X] = spearman([x["running_mean_s"][str(X)] for x in allres], rk)
corr["sat_depth_prime"] = spearman([x["sat_depth_prime"] for x in allres], rk)
corr["nagao_2000"] = spearman([x["nagao_2000"] for x in allres], rk)
for q in FRAMEWORK_Q:
    corr["ap_q%d" % q] = spearman([(x["framework"][str(q)]["ap"] if not x["framework"][str(q)]["bad"] else None) for x in allres], rk)

out = {"P": P, "framework_primes": FRAMEWORK_Q, "cuts": CUTS, "nbins": NBINS,
       "sato_tate_bins": st, "elapsed_s": elapsed, "n_curves": len(results),
       "summary_by_band": summary, "spearman_vs_rank": corr, "curves": results}
def _conv(o):
    try:
        return int(o) if o in ZZ else float(o)
    except Exception:
        return float(o)
json.dump(out, open(OUT_JSON, "w"), indent=1, default=_conv)

lines = []
lines.append("212 frobenius angle / hasse saturation vs rank   P=%d  curves=%d  %.1fs" % (P, len(results), elapsed))
lines.append("Sato-Tate bin fractions (%d bins over [0,pi]): %s" % (NBINS, " ".join("%.3f" % v for v in st)))
lines.append("")
lines.append("BAND     n  |  mean s_p<=10  <=30  <=100  <=300  <=1000 <=2000 | sat_depth(prime) | nagao2000")
for b, _ in [("%d-%d" % lo_hi, None) for lo_hi in bands]:
    if b not in summary: continue
    d = summary[b]
    lines.append("%-7s %3d  |  %s | %8.1f | %8.2f" % (b, d["n"],
        " ".join(("%6.3f" % d["mean_s_le_%d" % X]) if d["mean_s_le_%d" % X] is not None else "   nan" for X in CUTS), d["mean_sat_depth_prime"], d["mean_nagao_2000"]))
lines.append("")
lines.append("framework primes: fraction of curves AT the Hasse minimum a_q = -floor(2 sqrt q)  (n good in parens)")
hdr = "BAND    " + " ".join("   q=%-2d      " % q for q in FRAMEWORK_Q)
lines.append(hdr)
for lo_hi in bands:
    b = "%d-%d" % lo_hi
    if b not in summary: continue
    d = summary[b]
    cells = []
    for q in FRAMEWORK_Q:
        f = d["q%d_frac_at_hasse_min" % q]
        cells.append("%5.2f (%3d)  " % (f if f is not None else float('nan'), d["q%d_n_good" % q]))
    lines.append("%-7s " % b + " ".join(cells))
lines.append("")
lines.append("mean a_q by band")
for lo_hi in bands:
    b = "%d-%d" % lo_hi
    if b not in summary: continue
    d = summary[b]
    lines.append("%-7s " % b + " ".join(("q=%d:%6.2f" % (q, d["q%d_mean_ap" % q])) if d["q%d_mean_ap" % q] is not None else ("q=%d:   nan" % q) for q in FRAMEWORK_Q))
lines.append("")
lines.append("angle histogram fractions by band (bins of pi/%d from theta=0 to pi; theta=pi = max points):" % NBINS)
for key in ["hist_small", "hist_mid", "hist_large"]:
    lines.append("  %s" % {"hist_small": "p<=100", "hist_mid": "100<p<=300", "hist_large": "300<p<=2000"}[key])
    lines.append("   ST      : " + " ".join("%.3f" % v for v in st))
    for lo_hi in bands:
        b = "%d-%d" % lo_hi
        if b not in summary: continue
        lines.append("   %-7s : " % b + " ".join("%.3f" % v for v in summary[b][key + "_frac"]))
lines.append("")
lines.append("Spearman rank correlation with rank, all %d curves:" % len(allres))
for k, v in corr.items():
    lines.append("  %-16s %s" % (k, ("%.3f" % v) if v is not None else "None"))
lines.append("")
lines.append("top curves by rank: id rank | a_2 a_3 a_5 a_7 a_11 a_13 | s<=30 s<=300 | sat_depth")
for x in sorted(allres, key=lambda z: -z["rank"])[:14]:
    fw = x["framework"]
    aq = " ".join(("%3d" % fw[str(q)]["ap"]) if not fw[str(q)]["bad"] else "  b" for q in FRAMEWORK_Q)
    lines.append("  %6s %3d | %s | %6.3f %6.3f | %5d" % (x["id"], x["rank"], aq,
        x["running_mean_s"]["30"], x["running_mean_s"]["300"], x["sat_depth_prime"]))
open(OUT_TXT, "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
