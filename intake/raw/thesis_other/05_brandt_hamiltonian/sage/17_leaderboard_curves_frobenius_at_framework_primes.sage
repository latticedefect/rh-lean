"""
17_leaderboard_curves_frobenius_at_framework_primes.sage — 2026-08-23

Frobenius data of the 303 curves on the elliptic-rank.icarm.cloud leaderboard
(snapshot 2026-08-23, _in/elliptic_rank_leaderboard_2026-08-23.json: id,
rank_lower_bound, submitter, ainvs, bad_primes) together with two reference
rows: E_197 = 197a1 (Ch5 §5.4.5, script 04b) and 32a2 (y^2 = x^3 - x).

Per curve: rank lower bound; at each framework prime
P = {2,3,5,7,11,13,17,19,23,29,31,41,47,83,131,167,197,263,349}: conductor
exponent f_p, Kodaira symbol, a_p; at the level primes {167,197,263,349}:
#E(F_p) = p + 1 - a_p with factorization (good reduction only); the good
primes p <= 50 with a_p = -floor(2 sqrt p) (Hasse-saturated) and their count;
Mestre sums S(X) = sum_{p <= X, p good} -a_p log p / p at X = 10^3, 10^4 and
the Nagao estimate S(X)/log X + 1/2.

Tables: per-curve rows sorted by rank; per-prime bad-reduction counts over all
curves and over rank >= 20; Hasse-saturation count and Nagao estimates binned
by rank. Raw per-curve records saved to JSON.

Output: _out/17_leaderboard_curves_frobenius_at_framework_primes.{txt,json}
"""
import json, os, time
from math import log, sqrt, floor

here = os.path.dirname(os.path.abspath(__file__))
outdir = os.path.join(here, "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "17_leaderboard_curves_frobenius_at_framework_primes")

FRAMEWORK_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 83, 131, 167, 197, 263, 349]
LEVEL_PRIMES = [167, 197, 263, 349]
X_LIST = [1000, 10000]
K1, K2, K167 = "1000", "10000", "167"
RANK_HI = 20
PRIMES_1E4 = prime_range(10001)
SMALL_PRIMES = [p for p in PRIMES_1E4 if p <= 50]

with open(os.path.join(here, "_in", "elliptic_rank_leaderboard_2026-08-23.json")) as fh:
    db = json.load(fh)

rows = []
for r in db["curves"]:
    rows.append({"id": int(r["id"]), "rank": int(r["rank_lower_bound"]),
                 "submitter": r.get("submitter"),
                 "ainvs": [QQ(a) for a in r["ainvs"]],
                 "bad_primes_db": [ZZ(p) for p in r["bad_primes"]]})
E197 = EllipticCurve('197a1')
E32 = EllipticCurve('32a2')
rows.append({"id": "197a1", "rank": int(E197.rank()), "submitter": "reference",
             "ainvs": list(E197.a_invariants()), "bad_primes_db": [p for p, _ in factor(E197.conductor())]})
rows.append({"id": "32a2", "rank": int(E32.rank()), "submitter": "reference",
             "ainvs": list(E32.a_invariants()), "bad_primes_db": [p for p, _ in factor(E32.conductor())]})

t0 = time.time()
records = []
for r in rows:
    E = EllipticCurve(QQ, r["ainvs"])
    bad = set(r["bad_primes_db"])
    rec = {"id": r["id"], "rank_lower_bound": r["rank"], "submitter": r["submitter"],
           "n_bad_primes": len(bad), "bad_primes_le_167": int(sum(1 for p in bad if p <= 167)),
           "at_prime": {}, "level_counts": {}}
    for p in FRAMEWORK_PRIMES:
        ld = E.local_data(p)
        f = int(ld.conductor_valuation())
        rec["at_prime"][str(p)] = {"f": f, "kodaira": str(ld.kodaira_symbol()) if f > 0 else "good",
                                   "ap": int(E.ap(p)), "bad_in_db": bool(p in bad)}
    for p in LEVEL_PRIMES:
        if rec["at_prime"][str(p)]["f"] == 0:
            n = p + 1 - rec["at_prime"][str(p)]["ap"]
            rec["level_counts"][str(p)] = {"count": int(n), "factorization": str(factor(n))}
        else:
            rec["level_counts"][str(p)] = {"count": None, "factorization": rec["at_prime"][str(p)]["kodaira"]}
    apl = E.aplist(10000)
    sat = [int(p) for p, a in zip(PRIMES_1E4, apl) if p <= 50 and p not in bad and int(a) == -floor(2 * sqrt(p))]
    rec["hasse_saturated_primes_le_50"] = sat
    rec["n_hasse_saturated_le_50"] = len(sat)
    rec["n_good_primes_le_50"] = int(sum(1 for p in SMALL_PRIMES if p not in bad))
    S = 0.0
    idx = 0
    mestre = {}
    for p, a in zip(PRIMES_1E4, apl):
        if p not in bad:
            S += -int(a) * log(p) / p
        if p == 997 or p == 9973:
            X = 1000 if p == 997 else 10000
            mestre[str(X)] = {"S": round(S, 4), "nagao_estimate": round(S / log(X) + 0.5, 3)}
    rec["mestre"] = mestre
    records.append(rec)
elapsed = time.time() - t0
with open(base + ".json", "w") as fh:
    json.dump({"snapshot": "2026-08-23", "framework_primes": FRAMEWORK_PRIMES, "level_primes": LEVEL_PRIMES,
               "elapsed_s": round(elapsed, 1), "records": records}, fh, indent=1, default=str)

records.sort(key=lambda z: (-z["rank_lower_bound"], str(z["id"])))

lines = []
lines.append("17_leaderboard_curves_frobenius_at_framework_primes — snapshot 2026-08-23")
lines.append(f"curves: {len(records)} ({len(db['curves'])} leaderboard + 2 reference)   elapsed {elapsed:.1f}s")
lines.append("")
lines.append("TABLE 1 — per curve: id, rank>=, #bad, #bad<=167, f_167/Kodaira, a_167, Hasse-sat count (p<=50, good), "
             "S(1e3), Nagao(1e3), S(1e4), Nagao(1e4), #E at 167/197/263/349")
hdr = "%6s %3s %4s %5s %7s %5s %8s %8s %6s %8s %6s  %8s %8s %8s %8s" % tuple(
    ["id", "r>=", "#bad", "<=" + K167, "@" + K167, "a" + K167, "sat/good", "S1e3", "N1e3", "S1e4", "N1e4"]
    + ["#E(" + str(q) + ")" for q in LEVEL_PRIMES])
lines.append(hdr)
for z in records:
    a167 = z["at_prime"][K167]
    at167 = a167["kodaira"] if a167["f"] > 0 else "good"
    lc = z["level_counts"]
    def cnt(p):
        c = lc[str(p)]["count"]
        return str(c) if c is not None else lc[str(p)]["factorization"]
    lines.append(f"{str(z['id']):>6} {z['rank_lower_bound']:>3} {z['n_bad_primes']:>4} {z['bad_primes_le_167']:>5} {at167:>7} {a167['ap']:>5} "
                 f"{z['n_hasse_saturated_le_50']:>3}/{z['n_good_primes_le_50']:<4} "
                 f"{z['mestre'][K1]['S']:>8.3f} {z['mestre'][K1]['nagao_estimate']:>6.2f} "
                 f"{z['mestre'][K2]['S']:>8.3f} {z['mestre'][K2]['nagao_estimate']:>6.2f}  "
                 f"{cnt(167):>8} {cnt(197):>8} {cnt(263):>8} {cnt(349):>8}")
lines.append("")
lines.append("TABLE 2 — level-prime point counts with factorization, rank >= 20 and reference rows")
for z in records:
    if z["rank_lower_bound"] >= 20 or z["submitter"] == "reference":
        parts = [f"{p}: {z['level_counts'][str(p)]['count']} = {z['level_counts'][str(p)]['factorization']}"
                 if z['level_counts'][str(p)]['count'] is not None else f"{p}: bad {z['level_counts'][str(p)]['factorization']}"
                 for p in LEVEL_PRIMES]
        lines.append(f"  #{str(z['id']):>5} r>={z['rank_lower_bound']:>2}  " + " | ".join(parts))
lines.append("")
lines.append("TABLE 3 — bad reduction counts per framework prime (leaderboard curves only)")
lb = [z for z in records if z["submitter"] != "reference"]
hi = [z for z in lb if z["rank_lower_bound"] >= RANK_HI]
lines.append("%5s %9s %6s %10s  %-40s" % ("p", "bad/all", "%", "bad/r>=" + str(RANK_HI), "Kodaira types (all)"))
kod_counts = {}
for p in FRAMEWORK_PRIMES:
    nb = sum(1 for z in lb if z["at_prime"][str(p)]["f"] > 0)
    nh = sum(1 for z in hi if z["at_prime"][str(p)]["f"] > 0)
    ks = {}
    for z in lb:
        k = z["at_prime"][str(p)]["kodaira"]
        if k != "good":
            ks[k] = ks.get(k, 0) + 1
    kod_counts[str(p)] = ks
    ktxt = ", ".join(f"{k}:{v}" for k, v in sorted(ks.items(), key=lambda kv: -kv[1]))
    lines.append(f"{p:>5} {nb:>4}/{len(lb):<4} {100.0*nb/len(lb):>6.1f} {nh:>4}/{len(hi):<5}  {ktxt}")
mismatch = [(z["id"], p) for z in lb for p in FRAMEWORK_PRIMES
            if (z["at_prime"][str(p)]["f"] > 0) != z["at_prime"][str(p)]["bad_in_db"]]
lines.append(f"local_data vs leaderboard bad_primes mismatches at framework primes: {len(mismatch)} {mismatch[:10]}")
lines.append("")
lines.append("TABLE 4 — binned by rank lower bound (leaderboard curves): n, mean Hasse-sat count, mean good primes<=50, "
             "mean Nagao(1e3), mean Nagao(1e4), mean |Nagao(1e4) - rank|")
bins = [(0, 4), (5, 9), (10, 14), (15, 19), (20, 24), (25, 31)]
binned = {}
for lo, hi_ in bins:
    grp = [z for z in lb if lo <= z["rank_lower_bound"] <= hi_]
    if not grp:
        continue
    n = len(grp)
    ms = sum(z["n_hasse_saturated_le_50"] for z in grp) / n
    mg = sum(z["n_good_primes_le_50"] for z in grp) / n
    n3 = sum(z["mestre"][K1]["nagao_estimate"] for z in grp) / n
    n4 = sum(z["mestre"][K2]["nagao_estimate"] for z in grp) / n
    dev = sum(abs(z["mestre"][K2]["nagao_estimate"] - z["rank_lower_bound"]) for z in grp) / n
    binned[f"{lo}-{hi_}"] = {"n": n, "mean_hasse_sat": round(ms, 2), "mean_good_le_50": round(mg, 2),
                             "mean_nagao_1e3": round(n3, 2), "mean_nagao_1e4": round(n4, 2), "mean_abs_dev_1e4": round(dev, 2)}
    lines.append(f"  rank {lo:>2}-{hi_:<2}: n={n:>3}  sat={ms:>5.2f}  good<=50={mg:>5.2f}  Nagao1e3={n3:>6.2f}  Nagao1e4={n4:>6.2f}  |dev|={dev:>5.2f}")
lines.append("")
lines.append("TABLE 5 — a_167 for curves with good reduction at 167 and rank >= 20 (Hasse bound |a| <= 25)")
for z in records:
    if z["rank_lower_bound"] >= 20 and z["at_prime"][K167]["f"] == 0:
        lines.append(f"  #{str(z['id']):>5} r>={z['rank_lower_bound']:>2}  a_167 = {z['at_prime'][K167]['ap']:>4}   #E(F_167) = {168 - z['at_prime'][K167]['ap']}")

txt = "\n".join(lines)
with open(base + ".txt", "w") as fh:
    fh.write(txt + "\n")
with open(base + ".json", "w") as fh:
    json.dump({"snapshot": "2026-08-23", "framework_primes": FRAMEWORK_PRIMES, "level_primes": LEVEL_PRIMES,
               "elapsed_s": round(elapsed, 1), "records": records, "kodaira_counts": kod_counts, "binned": binned},
              fh, indent=1, default=str)
print(txt)
