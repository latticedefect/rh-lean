"""
144_ap_atkin_lehner_dictionary.sage
The sign dictionary at the ramified prime, classical side only (no
Brandt): for weight-2 newforms at prime level p, compare the U_p
Hecke eigenvalue a_p against the Atkin-Lehner eigenvalue eps_p
(Atkin-Lehner 1970 Thm 3 predicts a_p = -eps_p at p || N). Levels:
{23, 67, 107, 167, 191}. Records a_p, eps_p, product per newform
orbit; also |a_p| = 1 (the involution at q = p). Data only.
Date 2026-07-03.
"""
from sage.all import Newforms, Integer
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {'levels': {}}
LEVELS = [23, 67, 107, 167, 191]

all_neg = True
all_unit = True
for p in LEVELS:
    rows = []
    for i, f in enumerate(Newforms(p, 2, names='a')):
        ap = f.coefficient(p)
        eps = f.atkin_lehner_eigenvalue(p)
        ap_r = Integer(ap) if ap in (1, -1) else None
        rows.append({'orbit': i, 'a_p': str(ap), 'eps_p': int(eps),
                     'a_p_rational_unit': ap_r is not None,
                     'product': str(ap * eps)})
        if ap_r is None or ap_r * eps != -1:
            all_neg = False
        if ap_r is None:
            all_unit = False
        print("  p=%d orbit=%d  a_p=%s  eps=%d  a_p*eps=%s (%.0fs)"
              % (p, i, ap, eps, ap * eps, time.time() - T0), flush=True)
    data['levels'][str(p)] = rows

checks['P-144a a_p in {+1,-1} at every orbit (the involution at q = p)'] = bool(all_unit)
checks['P-144b a_p = -eps_p at every orbit, every level (Atkin-Lehner Thm 3)'] = bool(all_neg)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "144_ap_atkin_lehner_dictionary.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2, default=str)
print("saved -> _out/144_ap_atkin_lehner_dictionary.json")
