# ga_survey_fit.sage -- test the derived identities on the survey: for n0 <= n, with m_k = 108 n - p k,
#   D(n)              = 2 * sum_{k>=1, m_k>0} rK(k) * rK(m_k)       (candidate; k = 1 term alone first)
#   S(n) - 6 a_eta(n) = 2 * sum_{k>=1, m_k>0} rK(k) * a_eta(m_k)    (candidate)
# rK(m) = #{ideals of Z[omega] of norm m} = sum_{d|m} chi_{-3}(d); a_eta = coefficients of zeta_{Q(cbrt2)}/zeta.
import json, glob
recs = []
for f in sorted(glob.glob("survey_*.jsonl")):
    for line in open(f): recs.append(json.loads(line))
recs.sort(key=lambda r: r["p"])
MM = 108 * 40
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(MM)
aeta = [0] * (MM + 1)
for dd in range(1, MM + 1):
    mu = moebius(dd)
    if mu == 0: continue
    for m in range(1, MM // dd + 1): aeta[dd * m] += mu * zl[m - 1]
def rK(m): return sum(kronecker(-3, d) for d in divisors(m)) if m > 0 else 0
K3 = CyclotomicField(3)
tot = {"k1_D": [0, 0], "k1_S": [0, 0], "all_D": [0, 0], "all_S": [0, 0], "n0_D": [0, 0], "n0_S": [0, 0]}
fails = []
for r in recs:
    p = r["p"]; n0 = r["n0"]
    for i, n in enumerate(range(1, len(r["S"]) + 1)):
        Sn = K3(r["S"][i]); Dn = K3(r["D"][i])
        # Sage stores D with the phase of the W-image labelling; compare |D| up to the unit c (c = W phase): use D * conj(D) and D itself
        if n < n0:
            assert Dn == 0 and Sn == 6 * aeta[n], (p, n, Sn, Dn)
            continue
        ks = [k for k in range(1, 200) if 108 * n - p * k > 0]
        D1 = 2 * rK(108 * n - p); S1 = 2 * aeta[108 * n - p]
        Dall = 2 * sum(rK(k) * rK(108 * n - p * k) for k in ks)
        Sall = 2 * sum(rK(k) * aeta[108 * n - p * k] for k in ks)
        only1 = (len(ks) == 1)
        dabs = Dn.abs() if Dn in QQ or True else None
        okD1 = (Dn * Dn.conjugate() == D1 ** 2); okS1 = (Sn - 6 * aeta[n] == S1)
        okDa = (Dn * Dn.conjugate() == Dall ** 2); okSa = (Sn - 6 * aeta[n] == Sall)
        if only1:
            tot["k1_D"][0] += okD1; tot["k1_D"][1] += 1; tot["k1_S"][0] += okS1; tot["k1_S"][1] += 1
            if not (okD1 and okS1): fails.append((p, n, "k=1 domain", str(Sn), str(Dn), 6 * aeta[n], S1, D1))
        tot["all_D"][0] += okDa; tot["all_D"][1] += 1; tot["all_S"][0] += okSa; tot["all_S"][1] += 1
        if n == n0:
            tot["n0_D"][0] += okD1; tot["n0_D"][1] += 1; tot["n0_S"][0] += okS1; tot["n0_S"][1] += 1
        if not (okDa and okSa) and len(fails) < 40: fails.append((p, n, "all-k candidate, #k=%d" % len(ks), str(Sn), str(Dn), 6 * aeta[n], Sall, Dall))
print("primes:", len(recs), recs[0]["p"], "...", recs[-1]["p"])
print("W fixes exactly one CM cell at every prime:", all(r["W_fixed"] == 1 for r in recs))
print("D phase: D(n0) real at", sum(1 for r in recs if K3(r["D"][r["n0"] - 1]) in QQ), "of", len(recs))
for k, v in tot.items(): print(k, "%d / %d" % tuple(v))
print("first failures:")
for f in fails[:40]: print("  ", f)
dist = {}
for r in recs:
    m = r["m"]; dist.setdefault((rK(m), aeta[m]), []).append((r["p"], m, r["S"][r["n0"] - 1], r["D"][r["n0"] - 1]))
print("by (rK(m), a_eta(m)) at n0:")
for k in sorted(dist): print("  ", k, len(dist[k]), dist[k][:4])
