# 111_kz_large_D.sage  (2026-09-05)
# Kohnen-Zagier at large discriminant, as an independent check of receipt 110's Kohnen form g_6: for every fundamental
# Heegner D with 200 < |D| < 500 whose twisted central values have landed (111a_kz_large_D_parallel.sage, rows in
# _out/111a_kz_large_D.rows.jsonl, 20 digits), the ratio  sigma(c(|D|))^2 / (sqrt|D| L(f^sigma x chi_D, 1))  at each real place must equal
# the constants of receipt 110 (0.090575449085 at y = -1/phi, 0.238905307703 at y = phi).  Rows are logged incrementally
# with RowLog (resumable); rerun any time to pick up new D files.  Data only.
import os, glob, json
load("_rows.py")
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
K.<y> = NumberField(x^2 - x - 1); R = RealField(70)
raw5 = open(os.path.join(OUT, "110g_gp_raw.txt")).read()
def vec5(tag):
    s = raw5.split(tag, 1)[1].split("\n", 1)[0].strip().strip("[]"); return [QQ(t) for t in s.split(",")]
A5 = vec5("COEFFS_A"); B5 = vec5("COEFFS_B"); c = [A5[i] + y*B5[i] for i in range(len(A5))]
e_m, e_p = K.embeddings(R)            # y -> -1/phi (place 1 of 104/109: a_2 = -phi), y -> phi (place 2: a_2 = 1/phi)
kz = json.load(open(os.path.join(OUT, "110_kohnen_coefficients_are_the_heegner_multipliers.json")))["KZ"]   # receipt 110's constants at full precision
C1 = R([v["constant"] for k, v in kz.items() if k.startswith("-")][0]); C2 = R([v["constant"] for k, v in kz.items() if not k.startswith("-")][0])
print("receipt-110 KZ constants:", C1, C2)
log = RowLog(os.path.join(OUT, "111_kz_large_D.rows.jsonl"))
src = RowLog(os.path.join(OUT, "111a_kz_large_D.rows.jsonl"), echo=False).rows      # the raw rows from 111a
for k, parts in sorted(src.items(), key=lambda kv: json.loads(kv[0])):
    D = int(parts["D"]); d = -D
    if log.done(d): continue
    h = int(parts["h"]); L1 = R(parts["L1"].replace(" ", "")); L2 = R(parts["L2"].replace(" ", "")); f1, f2 = parts["feq"]
    cd = c[d]
    row = {"D": D, "h": h, "L1": str(L1), "L2": str(L2), "feq": [f1, f2], "c": str(cd), "norm_c": int(cd.norm())}
    if cd == 0 or min(abs(L1), abs(L2)) < R(1e-15):
        row["status"] = "torsion" if cd == 0 and min(abs(L1), abs(L2)) < R(1e-15) else ("MISMATCH: c=0 but L!=0" if cd == 0 else "MISMATCH: L=0 but c!=0")
    else:
        r1 = e_m(cd)^2/(sqrt(R(d))*L1); r2 = e_p(cd)^2/(sqrt(R(d))*L2)
        row.update({"KZ1": str(r1), "KZ2": str(r2), "dev1": float(abs(r1/C1 - 1)), "dev2": float(abs(r2/C2 - 1))})
        row["status"] = "ok" if max(row["dev1"], row["dev2"]) < 1e-9 else "DEVIATES"      # 20-digit L-values
    log.add(d, row)
rows = log.finish(os.path.join(OUT, "111_kz_large_D.json"))
st = [json.loads(k) for k in rows]
print("\nD processed:", len(rows), "; statuses:", {s_: sum(1 for v in rows.values() if v["status"] == s_) for s_ in set(v["status"] for v in rows.values())})
devs = [max(v["dev1"], v["dev2"]) for v in rows.values() if v["status"] in ("ok", "DEVIATES")]
if devs: print("max KZ deviation over the non-torsion D:", max(devs))
