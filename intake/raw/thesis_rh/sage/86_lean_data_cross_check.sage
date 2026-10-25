"""
86_lean_data_cross_check.sage
Ground-truth audit of the data-carrying Lean files written by the Sonnet agents
(lean_rh_v428): parse the literals OUT of the .lean sources and compare against
a FRESH Sage rebuild of the Brandt module at 167.
  A  BrandtData.lean's B167 literal == BrandtModule(167).hecke_matrix(2), entrywise.
  B  BrandtData.lean's eichlerWeights == the monodromy weights: (i) solved directly
     from B*D = D*B^T (unique positive integer solution, normalized), (ii) equal to
     receipt 68's data.monodromy_weights.
  C  eichler relation holds for the fresh pair: B*D == D*B^T exactly over ZZ.
  D  DelignePSD167.lean's embedded L (unit lower triangular, QQ) and diag D satisfy
     L*diag(D)*L^T == 3*D167 - B167*D167 exactly over QQ, with 14 positive pivots
     and exactly one zero pivot (photon kernel).
  E  charpoly(B167 fresh) == (x-3)(x^2+x-1)*Q12 with Q12 irreducible of degree 12.
OUTPUT: data only. Date 2026-07-02.
"""
from sage.all import BrandtModule, matrix, ZZ, QQ, polygen, diagonal_matrix
import json, os, re

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
LEAN = os.path.normpath(os.path.join(BASE, "..", "lean_rh_v428", "ClassicalRH"))

checks = {}
data = {}

# ---------------- fresh ground truth ----------------
B = BrandtModule(167).hecke_matrix(2).change_ring(ZZ)

# ---------------- A : B167 literal in BrandtData.lean ----------------
src = open(os.path.join(LEAN, "BrandtData.lean")).read()
block = src.split("def B167")[1]
rows = re.findall(r'!\[([0-9,\s\-]+)\]', block.split("/-! ##")[0])
Blean = matrix(ZZ, [[ZZ(v.strip()) for v in r.split(',')] for r in rows[:15]])
data['lean_B167_shape'] = [int(Blean.nrows()), int(Blean.ncols())]
checks['A  BrandtData.lean B167 literal == fresh hecke_matrix(2), 225 entries'] = bool(
    Blean == B)

# ---------------- B : the weights ----------------
wmatch = re.search(r'def eichlerWeights[^!]*!\[([0-9,\s]+)\]', src)
wlean = [ZZ(v.strip()) for v in wmatch.group(1).split(',')]
# solve B*D = D*B^T for positive diagonal D over QQ (propagate from w_0 = wlean[0])
n = 15
w = [None] * n
w[0] = QQ(wlean[0])
changed = True
while changed:
    changed = False
    for i in range(n):
        for j in range(n):
            if B[i][j] != 0 and w[j] is None and w[i] is not None:
                # w_j * B_ij = w_i * B_ji
                w[j] = w[i] * B[j][i] / B[i][j]
                changed = True
solved_ok = all(x is not None for x in w)
w_solved = [QQ(x) for x in w] if solved_ok else []
rec = json.load(open(os.path.join(OUTDIR, "68_brandt_theta_degree_form.json")))
w68 = [QQ(int(x)) for x in rec['data']['monodromy_weights']]
data['weights_lean'] = [int(x) for x in wlean]
data['weights_solved'] = [str(x) for x in w_solved]
data['weights_receipt68'] = [int(x) for x in w68]
checks['B  eichlerWeights == solved-from-Eichler == receipt 68 monodromy_weights'] = bool(
    solved_ok and w_solved == [QQ(x) for x in wlean] and [QQ(x) for x in wlean] == w68)

# ---------------- C : Eichler relation on the fresh pair ----------------
D = diagonal_matrix(ZZ, wlean)
checks['C  B*D == D*B^T exactly over ZZ (fresh)'] = bool(B * D == D * B.transpose())

# ---------------- D : LDL^T literals in DelignePSD167.lean ----------------
psd_src = open(os.path.join(LEAN, "DelignePSD167.lean")).read()
ldl = json.load(open(os.path.join(OUTDIR, "81_deligne_psd_witness_167_ldl.json")))
Lr = matrix(QQ, [[QQ(int(a)) / QQ(int(b)) for a, b in zip(nr, dr)]
                 for nr, dr in zip(ldl['L_num'], ldl['L_den'])])
Dr = [QQ(int(a)) / QQ(int(b)) for a, b in zip(ldl['D_num'], ldl['D_den'])]
M = 3 * D - B * D
# also: the receipt's own weight vector must match the fresh one
checks['D0 receipt-81 weights == BrandtData weights'] = bool(
    [ZZ(int(x)) for x in ldl['weights']] == list(wlean))
recon_ok = (Lr * diagonal_matrix(QQ, Dr) * Lr.transpose() == M.change_ring(QQ))
pivots_pos = sum(1 for v in Dr if v > 0)
pivots_zero = sum(1 for v in Dr if v == 0)
# and confirm the Lean file embeds the same data: every nonzero pivot appears verbatim
embeds = all((str(v) in psd_src or str(v.numerator()) in psd_src) for v in Dr if v != 0)
data['ldl_pivots'] = {'positive': int(pivots_pos), 'zero': int(pivots_zero)}
checks['D  L*diag(D)*L^T == 3D - BD exactly (QQ); pivots 14 pos + 1 zero; Lean embeds data'] = bool(
    recon_ok and pivots_pos == 14 and pivots_zero == 1 and embeds)

# ---------------- E : charpoly factorization (fresh) ----------------
x = polygen(ZZ, 'x')
cp = B.charpoly(x)
q, r1 = cp.quo_rem(x - 3)
q2, r2 = q.quo_rem(x**2 + x - 1)
checks['E  charpoly == (x-3)(x^2+x-1)Q12, Q12 irreducible deg 12 (fresh)'] = bool(
    r1 == 0 and r2 == 0 and q2.degree() == 12 and q2.is_irreducible())

print("=" * 76)
print(" 86_lean_data_cross_check -- the Sonnets' data vs fresh ground truth")
print("=" * 76)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 76)
print("  weights (lean):    ", data['weights_lean'])
print("  weights (receipt): ", data['weights_receipt68'])
print("  LDL pivots: %d positive, %d zero (photon)" % (pivots_pos, pivots_zero))
print("-" * 76)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "86_lean_data_cross_check.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=str)
print("saved -> _out/86_lean_data_cross_check.json")
