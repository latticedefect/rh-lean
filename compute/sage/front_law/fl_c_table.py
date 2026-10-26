# fl_c_table.py DIR [p ...] -- NEW AT PACKAGING (2026-10-26), not the agent's. The C(p) table: reads DIR/fl_driver_<p>.json (written by compute/sage/front_law.py) for the given levels
# (default: the six levels of the pre-registered test, 29033 29303 29147 29201 29123 29231, plus 10007) and prints, for each, p mod 27, C = g(1) e^{2X}, |C|/sqrt(p/108), the value
# pre-registered for p mod 27 (c_prediction.md: 8 -> 1.58432, 14 -> 1.14721, 17 -> 2.38863, 11 -> 3.5745) and the relative difference; pass line 1e-3 (registered), fail line 1e-2.
# The agent's own table is `c_test.log` (data/c_test.log); the script that wrote it was an inline command that was not saved.
import sys, json, math, os
sys.dont_write_bytecode = True
D = sys.argv[1]
lv = [int(x) for x in sys.argv[2:]] or [29033, 29303, 29147, 29201, 29123, 29231, 10007]
PRED = {8: 1.58432, 14: 1.14721, 17: 2.38863, 11: 3.5745}
print("%7s %7s %12s %12s %10s %9s" % ("p", "mod 27", "C", "|C|/sqrt(Nr)", "registered", "rel diff"))
worst = 0.0
for p in lv:
    r = json.load(open(os.path.join(D, "fl_driver_%d.json" % p)))
    c = r["C"]; cn = abs(c) / math.sqrt(p / 108.0); m = p % 27
    if m in PRED:
        rel = abs(cn / PRED[m] - 1); worst = max(worst, rel)
        print("%7d %7d %12.5f %12.5f %10.5f %9.1e" % (p, m, c, cn, PRED[m], rel))
    else:
        print("%7d %7d %12.5f %12.5f %10s %9s" % (p, m, c, cn, "-", "-"))
print("largest relative difference: %.1e ; pass line 1e-3: %s" % (worst, "pass" if worst <= 1e-3 else "FAIL"))
