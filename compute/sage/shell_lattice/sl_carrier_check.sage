# sl_carrier_check.sage [DIR] -- NEW AT PACKAGING (2026-10-26), not the agent's. Which pair (a, b) of the 9 Hom lattices carries the (1,1) shell, and is it the Frobenius-fixed (W-fixed) cell?
# For each of the 13 levels: the pairs whose J-plane form (the agent's Gminus times 108/p) and whose dual CM-plane form (27 Gplus^-1) both represent 1 (the (1,1) shell needs j = 1 and m = 1), read from
# DIR/sl_<p>.json (default compute/receipts/2026-10-26_shell_lattice/data; run from the repository root); and that pair's cell index against the W-fixed cell:
#   167, 1013: sl_wfixed.sage's output (data/wfixed.log: the index of the CM cell that B(p) fixes);  5003, 20021, 50021: FIXCELL in compute/sage/front_law/fl_common.py (0, 2, 2);
#   the other eight: the "fix" of compute/receipts/2026-10-26_front_law/data/fix_<p>.json (the front_law run's dual cell by A-independence of the split Mellin integral).
# Both orderings of the three CM cells are the ascending Brandt class index (sl_build.sage and build_level.sage).
import sys, os, json, re
DIR = sys.argv[1] if len(sys.argv) > 1 else os.path.join("compute", "receipts", "2026-10-26_shell_lattice", "data")
FLD = os.path.join("compute", "receipts", "2026-10-26_front_law", "data")
LEV = [167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019]
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
wf = {}
for line in open(os.path.join(DIR, "wfixed.log")):
    m = re.match(r"(\d+) cells .* fixed index: \[(\d+)\]", line)
    if m: wf[int(m.group(1))] = int(m.group(2))
allok = True
for p in LEV:
    J = json.load(open(os.path.join(DIR, "sl_%d.json" % p)))
    car = []
    for P in J["pairs"]:
        Gp = matrix(QQ, [[QQ(x) for x in r] for r in P["Gplus"]]); Gm = matrix(QQ, [[QQ(x) for x in r] for r in P["Gminus"]]) * 108 / p
        Gd = 27 * Gp.inverse()
        one = lambda G: BinaryQF([G[0, 0], 2 * G[0, 1], G[1, 1]]).solve_integer(1) is not None
        if one(Gm) and one(Gd): car.append((int(P["ia"]), int(P["ib"])))
    if p in wf: fx, src = wf[p], "wfixed.log (B(p))"
    elif p in FIXCELL: fx, src = FIXCELL[p], "fl_common.FIXCELL"
    else: fx, src = json.load(open(os.path.join(FLD, "fix_%d.json" % p)))["fix"], "front_law fix_%d.json" % p
    ok = (len(car) == 1 and car[0] == (fx, fx))
    allok = allok and ok
    print("%6d  pairs with principal J plane and principal dual CM plane: %s ; fixed cell %d (%s) ; carrier is the diagonal pair of the fixed cell: %s" % (p, car, fx, src, ok))
print("CARRIER = FIXED CELL at all 13 levels: %s" % allok)
