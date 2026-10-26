# fl_fix.py p -- choose the Frobenius-fixed cell f (and check KAPPA = +1) at a new level by A-independence of the split
# Mellin integral (fz_common.lam_mp, mpmath dps 30, A = 1 vs 1.3), as rows_afe.sage does.  -> fix_<p>.json, fix_<p>.log
import sys, json, math, numpy as np
sys.dont_write_bytecode = True
import fl_common as F, fz_common as fz
p = int(sys.argv[1]); out = {}; log = open("fix_%d.log" % p, "w")
best = None
for f in range(3):
    d = F.load(p, fix=f)
    for sgn in (1, -1):
        dd = dict(d); dd["D"] = sgn * d["D"]; dd["row"] = "eta"
        errs = []
        for s in (0.8 + 3.0j, 1.3 + 7.0j):
            a = fz.lam_mp(dd, s, A=1.0, dps=30); b = fz.lam_mp(dd, s, A=1.3, dps=30)
            errs.append(abs(a / b - 1))
        e = max(errs); out["f%d_sgn%+d" % (f, sgn)] = e
        msg = "p=%d f=%d D-sign %+d: A-independence rel. error %.2e" % (p, f, sgn, e); print(msg); log.write(msg + "\n")
        if best is None or e < best[0]: best = (e, f, sgn)
d = F.load(p, fix=best[1])
msg = "chosen f = %d, D-sign %+d (error %.1e); D(n) = 0 for n < %d, window N = %d" % (best[1], best[2], best[0], d["n0"], d["N"])
print(msg); log.write(msg + "\n")
assert best[2] == 1
json.dump(dict(fix=best[1], err=best[0], all=out), open("fix_%d.json" % p, "w"), indent=1)
