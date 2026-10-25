"""
138_golden_block_fricke_parity.sage
Fricke parity of the golden blocks across the golden tower, p <= 499.
Per golden prime p in {23, 67, 107, 167, 191, 199, 251, 383, 461, 499}:
B2 = hecke_matrix(2); golden block K = ker(B2^2 + B2 - 1) over QQ
(dim = 2 * golden multiplicity); W = hecke_matrix(p) (the Fricke
involution, a permutation at these levels); the restriction W|_K and
its eigenvalue signature (+1/-1 counts, exact over QQ); photon parity
W*1 = 1 recorded as control. Non-golden controls p <= 499 (from the
137 control list): trace(W) recorded, golden block empty (vacuous).
Resource rules: @parallel(ncpus=7), ascending order, atomic per-prime
cells in _out/138_cells/ (tmp + os.replace), resumable; summary
assembled from cells only. Date 2026-07-03.
"""
from sage.all import (BrandtModule, Matrix, QQ, ZZ, identity_matrix,
                      vector, parallel)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "138_cells")
os.makedirs(CELLS, exist_ok=True)

GOLDEN = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]
CONTROL = [31, 43, 59, 71, 103, 127, 163, 179]
SCAN = sorted(GOLDEN + CONTROL)


def cell_path(p):
    return os.path.join(CELLS, "p%d.json" % p)


def save_cell(p, rec):
    tmp = cell_path(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
    os.replace(tmp, cell_path(p))


@parallel(ncpus=7)
def analyze(p):
    B = BrandtModule(p)
    n = B.dimension()
    B2 = B.hecke_matrix(2).change_ring(QQ)
    W = B.hecke_matrix(p).change_ring(QQ)
    I = identity_matrix(QQ, n)
    rec = {'p': int(p), 'n_classes': int(n), 'golden': bool(p in GOLDEN)}

    # controls on W itself
    rec['W_is_involution'] = bool(W * W == I)
    rec['W_trace'] = int(W.trace())
    ones = vector(QQ, [1] * n)
    rec['photon_plus_one'] = bool(W * ones == ones)
    rec['W_commutes_B2'] = bool(W * B2 == B2 * W)

    # golden block: kernel of B2^2 + B2 - I (exact over QQ)
    K = (B2 * B2 + B2 - I).right_kernel()
    dimK = K.dimension()
    rec['golden_block_dim'] = int(dimK)
    if dimK > 0:
        Kb = K.basis_matrix()  # rows span the block
        # W restricted to the block: solve Kb * Wr^T ... use W acting on
        # column vectors: block spanned by columns of Kb^T
        V = Kb.transpose()  # n x dimK, columns = basis
        WV = W * V
        # coordinates of WV in the basis V: solve V * C = WV
        C = V.solve_right(WV)  # dimK x dimK, exact
        rec['restriction_exact'] = bool(V * C == WV)
        cp = C.charpoly()
        rec['restriction_charpoly'] = str(cp)
        eplus = (C - identity_matrix(QQ, dimK)).right_kernel().dimension()
        eminus = (C + identity_matrix(QQ, dimK)).right_kernel().dimension()
        rec['plus_dim'] = int(dimK - (C - identity_matrix(QQ, dimK)
                                      ).right_kernel().dimension() * 0
                              ) if False else int(eplus)
        rec['minus_dim'] = int(eminus)
        rec['all_minus'] = bool(eminus == dimK)
    return rec


todo = [int(p) for p in SCAN if not os.path.exists(cell_path(int(p)))]
print("cells present: %d/%d ; to compute: %s"
      % (len(SCAN) - len(todo), len(SCAN), todo), flush=True)

for (args, kwds), rec in analyze(todo):
    p = int(args[0])
    if isinstance(rec, str):
        save_cell(p, {'p': p, 'error': rec[:200]})
        print("  p=%d ERROR %s" % (p, rec[:80]), flush=True)
        continue
    save_cell(p, rec)
    print("  p=%-4d n=%-3d gdim=%s +dim=%s -dim=%s allminus=%s photon+1=%s"
          % (p, rec['n_classes'], rec.get('golden_block_dim'),
             rec.get('plus_dim'), rec.get('minus_dim'),
             rec.get('all_minus'), rec['photon_plus_one']), flush=True)

cells = []
for q in SCAN:
    pth = cell_path(int(q))
    if os.path.exists(pth):
        with open(pth) as f:
            cells.append(json.load(f))

gold_cells = [c for c in cells if c.get('golden') and 'error' not in c]
ctrl_cells = [c for c in cells if not c.get('golden') and 'error' not in c]
checks = {}
checks['P-138a all golden blocks in Fricke -1 eigenspace'] = bool(
    gold_cells and all(c.get('all_minus') for c in gold_cells))
c251 = next((c for c in gold_cells if c['p'] == 251), None)
checks['P-138b muon 251: both blocks -1 (dim 4, minus_dim 4)'] = bool(
    c251 and c251.get('golden_block_dim') == 4
    and c251.get('minus_dim') == 4)
checks['controls: W involution + photon +1 + commutes, all levels'] = bool(
    cells and all(c.get('W_is_involution') and c.get('photon_plus_one')
                  and c.get('W_commutes_B2')
                  for c in cells if 'error' not in c))
checks['controls: non-golden have empty golden block'] = bool(
    all(c.get('golden_block_dim') == 0 for c in ctrl_cells))

data = {'per_level': cells,
        'control_traces': {str(c['p']): c.get('W_trace')
                           for c in ctrl_cells},
        'runtime_seconds': float(time.time() - T0)}
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "138_golden_block_fricke_parity.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data,
               "params": {"golden": GOLDEN, "control": CONTROL,
                          "ncpus": 7}}, f, indent=2, default=str)
print("saved -> _out/138_golden_block_fricke_parity.json")
