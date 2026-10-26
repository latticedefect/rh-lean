# sl_c11_survey.sage lo hi step : c11 / sqrt(p/108) exactly (via sl_build's lattice split, JM = 1) for primes p = 2 mod 3 in [lo, hi)
import sys, json, subprocess
lo, hi, st = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
ps = [p for p in prime_range(lo, hi) if p % 3 == 2][::st]
for p in ps:
    subprocess.run(["sage", "sl_build.sage", str(p), "4"], stdout=open("survey_logs/sl_build_%d.log" % p, "w"), stderr=subprocess.STDOUT)
    J = json.load(open("sl_%d.json" % p))
    row = {"p": int(p), "checks": J["checks"]}
    for r in J["coef_over_sqrt_p108"]:
        if (r["j"], r["m"]) in [(1, 1), (1, 4), (4, 1)]: row["c%d%d" % (r["j"], r["m"])] = r["re"]; row["e%d%d" % (r["j"], r["m"])] = r["exact"]
    print(json.dumps(row), flush=True)
