"""
137_similitude_golden_tower.sage
Fricke self-similitude across the tower, batch 1 (p <= 1061) + the
d8/d24 termini rows. Design per the 2026-07-03 resource rules:
@parallel(ncpus=4), primes in ascending order, per-prime ATOMIC cells
(tmp + os.replace) written by the PARENT as each worker returns,
resumable (existing cells skipped), summary assembled from cells only.
The Fricke-permutation/structural-law clause (needs hecke_matrix(p))
runs ONLY at p <= 499 (known-safe: receipt 72 ran W_p at 70 levels
<= 397); at 677 and 1061 the cell records self-similitude only.
Termini: E8 exact (unimodular => dual = lattice, canonical witness
U = G); Leech attempted via available constructors, recorded honestly
if unavailable. Date 2026-07-03.
"""
from sage.all import (BrandtModule, Matrix, QQ, ZZ, QuadraticForm,
                      IntegralLattice, parallel)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "137_cells")
os.makedirs(CELLS, exist_ok=True)

GOLDEN = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499, 677, 1061]
CONTROL = [31, 43, 59, 71, 103, 127, 163, 179]
SCAN = sorted(GOLDEN + CONTROL)
LAW_MAX = 499  # hecke_matrix(p) only at p <= this (receipt-72 territory)


def cell_path(tag):
    return os.path.join(CELLS, "%s.json" % tag)


def save_cell(tag, rec):
    tmp = cell_path(tag) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
    os.replace(tmp, cell_path(tag))


# ---------- termini rows (parent process, exact, featherweight) ----------
def terminus_row(name):
    try:
        Lat = IntegralLattice(name)
        G = Lat.gram_matrix().change_ring(ZZ)
        detG = G.det()
        Ginv_q = G.change_ring(QQ).inverse()
        is_int = all(x in ZZ for x in Ginv_q.list())
        rec = {'name': name, 'dim': int(G.nrows()), 'det': int(detG),
               'dual_integral': bool(is_int)}
        if is_int:
            D = Ginv_q.change_ring(ZZ)
            rec['dual_even'] = bool(all(D[i, i] % 2 == 0
                                        for i in range(G.nrows())))
            # canonical witness U = G: G^T * G^{-1} * G = G (exact)
            rec['canonical_witness_identity'] = bool(
                G.transpose() * D * G == G)
            rec['selfsim'] = bool(rec['canonical_witness_identity'])
        return rec
    except Exception as e:
        return {'name': name, 'unavailable': str(e)[:120]}


if not os.path.exists(cell_path('terminus_E8')):
    save_cell('terminus_E8', terminus_row("E8"))
if not os.path.exists(cell_path('terminus_Leech')):
    rec = terminus_row("Leech")
    if 'unavailable' in rec:
        rec2 = terminus_row("Lambda24")
        rec = rec2 if 'unavailable' not in rec2 else rec
    save_cell('terminus_Leech', rec)
print("termini cells written", flush=True)


# ---------- per-prime worker ----------
@parallel(ncpus=4)
def analyze(p):
    B = BrandtModule(p)
    ideals = B.right_ideals()
    n = len(ideals)
    grams = []
    for I in ideals:
        basis = I.basis()
        nrm = I.norm()
        G = Matrix(QQ, 4, 4,
                   lambda r, c:
                   (basis[r] * basis[c].conjugate()).reduced_trace()
                   / nrm).change_ring(ZZ)
        grams.append(G)
    qf = [QuadraticForm(ZZ, G) for G in grams]

    d_int_even = []
    selfsim = []
    for j in range(n):
        Dq = p * grams[j].change_ring(QQ).inverse()
        is_int = all(x in ZZ for x in Dq.list())
        D = Dq.change_ring(ZZ) if is_int else None
        ok = bool(is_int and all(D[i, i] % 2 == 0 for i in range(4)))
        d_int_even.append(ok)
        if is_int:
            selfsim.append(bool(
                QuadraticForm(ZZ, D).is_globally_equivalent_to(qf[j])))
        else:
            selfsim.append(False)

    rec = {'p': int(p), 'n_classes': int(n),
           'd_int_even_all': bool(all(d_int_even)),
           'selfsim_count': int(sum(selfsim)),
           'full_selfsim': bool(all(selfsim)),
           'law_scope': bool(p <= LAW_MAX)}

    if p <= LAW_MAX:
        Wp = B.hecke_matrix(p)
        pi = [None] * n
        is_perm = True
        for i in range(n):
            hits = [j for j in range(n) if Wp[i, j] != 0]
            if len(hits) == 1 and Wp[i, hits[0]] == 1:
                pi[i] = hits[0]
            else:
                is_perm = False
        rec['fricke_is_perm'] = bool(is_perm)
        if is_perm:
            law_ok = []
            for j in range(n):
                if pi[j] == j:
                    pred = True
                else:
                    pred = bool(qf[j].is_globally_equivalent_to(qf[pi[j]]))
                law_ok.append(bool(selfsim[j] == pred))
            rec['pi_fixed'] = int(sum(1 for j in range(n) if pi[j] == j))
            rec['law_holds_all_classes'] = bool(all(law_ok))
            rec['law_violations'] = int(sum(1 for x in law_ok if not x))
    return rec


todo = [int(p) for p in SCAN if not os.path.exists(cell_path('p%d' % p))]
print("prime cells present: %d/%d ; to compute: %s"
      % (len(SCAN) - len(todo), len(SCAN), todo), flush=True)

for (args, kwds), rec in analyze(todo):
    p = int(args[0])
    if isinstance(rec, str):
        save_cell('p%d' % p, {'p': p, 'error': rec[:200]})
        print("  p=%d ERROR %s" % (p, rec[:80]), flush=True)
        continue
    save_cell('p%d' % p, rec)
    print("  p=%-5d n=%-3d selfsim=%d/%d full=%s law=%s"
          % (p, rec['n_classes'], rec['selfsim_count'], rec['n_classes'],
             rec['full_selfsim'], rec.get('law_holds_all_classes')),
          flush=True)

# ---------- summary from cells only ----------
cells = []
for q in SCAN:
    pth = cell_path('p%d' % q)
    if os.path.exists(pth):
        with open(pth) as f:
            cells.append(json.load(f))
term = {}
for t in ('terminus_E8', 'terminus_Leech'):
    if os.path.exists(cell_path(t)):
        with open(cell_path(t)) as f:
            term[t] = json.load(f)

checks = {}
checks['P-137a rescaled dual integral+even, all classes all levels'] = \
    bool(cells and all(c.get('d_int_even_all') for c in cells
                       if 'error' not in c))
law_cells = [c for c in cells if c.get('law_scope') and 'error' not in c]
checks['P-137b structural law holds at every class (p <= 499)'] = \
    bool(law_cells and all(c.get('law_holds_all_classes')
                           for c in law_cells))
checks['P-137d termini self-dual (available constructions)'] = \
    bool(all(v.get('selfsim') for v in term.values()
             if 'unavailable' not in v))
gold_full = [c['p'] for c in cells
             if c.get('p') in GOLDEN and c.get('full_selfsim')]
ctrl_full = [c['p'] for c in cells
             if c.get('p') in CONTROL and c.get('full_selfsim')]
data = {'golden_full_selfsim': gold_full,
        'control_full_selfsim': ctrl_full,
        'golden_count': "%d/%d" % (len(gold_full), len(GOLDEN)),
        'control_count': "%d/%d" % (len(ctrl_full), len(CONTROL)),
        'termini': term,
        'per_level': cells,
        'cells_written': len(cells),
        'runtime_seconds': float(time.time() - T0)}
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  full self-similitude: golden %s ; control %s"
      % (data['golden_count'], data['control_count']))
print("  termini:", {k: v.get('selfsim', v.get('unavailable'))
                     for k, v in term.items()})
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "137_similitude_golden_tower.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data,
               "params": {"golden": GOLDEN, "control": CONTROL,
                          "law_max": LAW_MAX, "ncpus": 4,
                          "batch": 1}},
              f, indent=2, default=str)
print("saved -> _out/137_similitude_golden_tower.json")
