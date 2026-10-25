"""
139_golden_curve_lvalues.sage
The curve side of the golden sign switch. Per golden prime p <= 499:
locate the golden newform f in Newforms(Gamma0(p), 2, names='a') by
a_2 satisfying a^2 + a - 1 = 0; record its Atkin-Lehner eigenvalue at p
(cross-check vs receipt 138's block parity); compute L(f, 1) for each
Galois-conjugate embedding (Dokchitser via lseries at s = 1) and the
vanishing verdict (|L| < 1e-8 threshold, values recorded raw).
Atomic per-prime cells in _out/139_cells/, resumable. Date 2026-07-03.
"""
from sage.all import Newforms, Gamma0, QQ, ZZ
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "139_cells")
os.makedirs(CELLS, exist_ok=True)

GOLDEN = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]
PARITY_138 = {23: 1, 67: 1, 199: 1, 107: -1, 167: -1, 191: -1,
              251: -1, 383: -1, 461: -1, 499: -1}
VANISH_TOL = 1e-8


def cell_path(p):
    return os.path.join(CELLS, "p%d.json" % p)


def save_cell(p, rec):
    tmp = cell_path(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
    os.replace(tmp, cell_path(p))


def analyze(p):
    rec = {'p': int(p), 'parity_138': int(PARITY_138[p])}
    golden_forms = []
    for f in Newforms(Gamma0(p), 2, names='a'):
        a2 = f.coefficients([2])[0]
        try:
            mp = a2.minpoly()
        except AttributeError:
            mp = None
        if mp is not None and str(mp).replace(' ', '') in (
                'x^2+x-1',):
            golden_forms.append(f)
    rec['n_golden_forms'] = len(golden_forms)
    forms_out = []
    for f in golden_forms:
        al = f.atkin_lehner_eigenvalue(p)
        entry = {'atkin_lehner': int(al)}
        lvals = []
        try:
            for emb in f.base_ring().embeddings(
                    f.base_ring().fraction_field().embeddings(
                        __import__('sage.all', fromlist=['RR']).RR)[0]
                    .codomain()) if False else []:
                pass
        except Exception:
            pass
        # L(f,1) per embedding via Dokchitser
        try:
            L = f.lseries(embedding=0)
            v0 = abs(L(1))
            lvals.append(float(v0))
            L1 = f.lseries(embedding=1)
            v1 = abs(L1(1))
            lvals.append(float(v1))
        except Exception as e:
            entry['lseries_error'] = str(e)[:120]
        entry['abs_L1'] = lvals
        entry['vanishes'] = bool(lvals and max(lvals) < VANISH_TOL)
        forms_out.append(entry)
    rec['forms'] = forms_out
    return rec


todo = [p for p in GOLDEN if not os.path.exists(cell_path(p))]
print("cells present: %d/%d ; to compute: %s"
      % (len(GOLDEN) - len(todo), len(GOLDEN), todo), flush=True)
for p in todo:
    rec = analyze(p)
    save_cell(p, rec)
    print("  p=%-4d parity138=%+d nforms=%d AL=%s L1=%s vanish=%s"
          % (p, rec['parity_138'], rec['n_golden_forms'],
             [f_['atkin_lehner'] for f_ in rec['forms']],
             [f_.get('abs_L1') for f_ in rec['forms']],
             [f_.get('vanishes') for f_ in rec['forms']]), flush=True)

cells = [json.load(open(cell_path(p))) for p in GOLDEN
         if os.path.exists(cell_path(p))]
checks = {}
al_match = all(all(f_['atkin_lehner'] == c['parity_138']
                   for f_ in c['forms'])
               for c in cells if c['forms'])
checks['P-139a A-L eigenvalues reproduce the 138 split'] = bool(
    cells and al_match)
plus_side = [c for c in cells if c['parity_138'] == 1]
minus_side = [c for c in cells if c['parity_138'] == -1]
plus_vanish = [f_['vanishes'] for c in plus_side for f_ in c['forms']
               if 'lseries_error' not in f_]
minus_vanish = [f_['vanishes'] for c in minus_side for f_ in c['forms']
                if 'lseries_error' not in f_]
checks['P-139b vanishing exactly one side of the split'] = bool(
    plus_vanish and minus_vanish and
    len(set(plus_vanish)) == 1 and len(set(minus_vanish)) == 1 and
    plus_vanish[0] != minus_vanish[0])
data = {'per_prime': cells,
        'plus_side_vanishing': plus_vanish,
        'minus_side_vanishing': minus_vanish,
        'runtime_seconds': float(time.time() - T0)}
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  vanishing: +side %s ; -side %s" % (plus_vanish, minus_vanish))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "139_golden_curve_lvalues.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data, "params": {"golden": GOLDEN,
                                        "tol": VANISH_TOL}},
              f, indent=2, default=str)
print("saved -> _out/139_golden_curve_lvalues.json")
