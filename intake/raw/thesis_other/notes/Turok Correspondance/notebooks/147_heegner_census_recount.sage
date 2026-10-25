# Turok notebook 147 (2026-09-07) — audit recount, no new mathematics.
r"""
147_heegner_census_recount.sage   (2026-09-07)

Recount of the complete Heegner multiplier census below |D| = 200 at level 167,
read directly from the independent receipt it stands on:

    11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census.sage
        -> _out/141_independent_twisted_gas_census.json   (key "multipliers")

Purpose: the sentences "27 of the 30 non-torsion points are unit multiples" and
"one is 2 times it (D = -163)" appear in 07_mass_spectrum/chapter.md, in
THE_PICTURE_2026-09-06.md and in notes/Turok Correspondance/4_writeup_for_turok.md.
This script counts the classes in receipt 141's own output. Data only.

Extends / stands on: 11_qm_brandt_arithmetic/sage/141 (the census), 110 (the Kohnen
coefficients the census is compared against), 109 (the first, incomplete run).
"""
import json, os, collections

HERE = os.path.dirname(os.path.abspath(__file__))
OUT  = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
SRC  = os.path.join(HERE, "..", "..", "..",
                    "11_qm_brandt_arithmetic", "sage", "_out",
                    "141_independent_twisted_gas_census.json")

LINES = []
def P(s=""):
    print(s, flush=True)
    LINES.append(str(s))

d = json.load(open(os.path.normpath(SRC)))
mult = d["multipliers"]

P("source: 11_qm_brandt_arithmetic/sage/_out/141_independent_twisted_gas_census.json, key 'multipliers'")
P("entries: %d" % len(mult))
P("")

buckets = collections.OrderedDict()
for k, v in mult.items():
    label = v if isinstance(v, str) else json.dumps(v)
    buckets.setdefault(label, []).append(int(k) if str(k).lstrip("-").isdigit() else k)

for label in buckets:
    P("  class %-16s count %2d   D = %s" % (label, len(buckets[label]), sorted(buckets[label])))

P("")
tot = len(mult)
P("total discriminants          : %d" % tot)
for label in buckets:
    P("  %-16s : %d" % (label, len(buckets[label])))

REC = {"source": os.path.normpath(SRC),
       "total": int(tot),
       "classes": {k: sorted(v) for k, v in buckets.items()},
       "class_counts": {k: int(len(v)) for k, v in buckets.items()}}

with open(os.path.join(OUT, "147_heegner_census_recount.txt"), "w") as f:
    f.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "147_heegner_census_recount.json"), "w") as f:
    json.dump(REC, f, indent=1)

# ---------------------------------------------------------------------------
# Block (2): height ratios versus multiplier ratios at the rung-+-1 / -1 points.
# The note (4_writeup_for_turok.md, section 2) prints the two place-heights at
# D = -15 beside those at D = -20 and calls their ratios "1/phi and phi";
# receipt 141's own heights give phi^{-2} and phi^{+2} for the heights and
# phi^{-1}, phi^{+1} for their square roots (the multiplier c).
# ---------------------------------------------------------------------------
LINES.append("")
P("")
P("(2) height ratios vs multiplier ratios, from the same receipt (key 'heights')")
hh = d["heights"]
phi = (1 + 5**0.5) / 2
base = [float(x) for x in hh["-20"]]
ratio_rows = {}
for D in ["-15", "-20", "-23", "-35", "-39", "-40", "-43"]:
    if D not in hh:
        continue
    a = [float(x) for x in hh[D]]
    hr = (a[0] / base[0], a[1] / base[1])
    mr = (hr[0] ** 0.5, hr[1] ** 0.5)
    ratio_rows[D] = {"h": a, "height_ratio": list(hr), "multiplier_ratio": list(mr)}
    P("  D = %5s  h = (%.12f, %.12f)  height ratio = (%.12f, %.12f)  sqrt = (%.12f, %.12f)"
      % (D, a[0], a[1], hr[0], hr[1], mr[0], mr[1]))
P("  1/phi = %.12f   phi = %.12f   1/phi^2 = %.12f   phi^2 = %.12f"
  % (1/phi, phi, 1/phi**2, phi**2))

REC["height_vs_multiplier_ratios"] = ratio_rows
REC["phi_reference"] = {"1/phi": 1/phi, "phi": phi, "1/phi^2": 1/phi**2, "phi^2": phi**2}

with open(os.path.join(OUT, "147_heegner_census_recount.txt"), "w") as f:
    f.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "147_heegner_census_recount.json"), "w") as f:
    json.dump(REC, f, indent=1)
