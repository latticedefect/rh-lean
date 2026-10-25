"""95 -- merge receipts 93 (static invariants + weights 2,4,6) and 94/94b (Ricci-flow shed
classification) into one table over all prime levels 5 <= p < 400. Run with python3. 2026-09-04."""
import json, csv
r93 = {r["p"]: r for r in json.load(open("_out/93_prime_scan_seam_table.json"))}
r94 = {t["p"]: t for t in json.load(open("_out/94b_shed_classification.json"))["table"]}
cols = ["p","mod12","nu2","nu3","g","H","h_minus_p","trU","Nminus","Ogg","golden","cm3","cm4","cm7","cm8",
        "in_s5","in_z3","in_i","in_z5","dimS2","w-_2","quad_discs_2","dimS4","w+_4","w-_4","quad_discs_4",
        "dimS6","w+_6","w-_6","quad_discs_6","core","shed","shed_kinds","shed_Uinv"]
rows = []
for p in sorted(r93):
    a = r93[p]; b = r94.get(p, {})
    row = {c: a.get(c, "") for c in cols}
    row["core"] = b.get("core", ""); row["shed"] = b.get("shed", ""); row["shed_kinds"] = " ".join(b.get("kinds", [])); row["shed_Uinv"] = b.get("Uinv", "")
    rows.append(row)
with open("_out/95_merged_seam_table.csv", "w") as f:
    w = csv.DictWriter(f, fieldnames=cols); w.writeheader(); [w.writerow(r) for r in rows]
with open("_out/95_merged_seam_table.md", "w") as f:
    f.write("| " + " | ".join(cols) + " |\n|" + "---|"*len(cols) + "\n")
    for r in rows: f.write("| " + " | ".join(str(r[c]) for c in cols) + " |\n")
# compact table for the thesis: framework levels + genus-14 companions + a few controls
keep = [23, 47, 59, 67, 107, 127, 167, 173, 181, 191, 193, 197, 251, 263, 349, 383]
short = ["p","mod12","g","H","trU","Nminus","golden","in_s5","in_z5","dimS4","w+_4","w-_4","dimS6","w+_6","w-_6","core","shed","shed_kinds"]
with open("_out/95_compact_table.md", "w") as f:
    f.write("| " + " | ".join(short) + " |\n|" + "---|"*len(short) + "\n")
    for r in rows:
        if r["p"] in keep: f.write("| " + " | ".join(str(r[c]) for c in short) + " |\n")
print("rows:", len(rows)); print(open("_out/95_compact_table.md").read())
