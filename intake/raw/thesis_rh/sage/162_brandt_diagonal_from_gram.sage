"""
162_brandt_diagonal_from_gram.sage
Brandt matrix diagonal entries recovered from the ideal classes' own Gram
matrices, across a range of primes. For each prime p, each right ideal
class I_i: gram_matrix() gives the quaternary norm-form Gram matrix (scale
32, i.e. raw quadratic-form value = 32 * Brandt norm); representation
count at raw value 32*n, divided by |Aut(I_i)| = 2*w_i (w_i the monodromy
weight, recovered by BFS from B2's support as in script 128), compared
against hecke_matrix(n)[i,i] for n = 2, 3, 5.
Date 2026-07-07.
"""
from sage.all import BrandtModule, QuadraticForm, QQ, primes
import json, os, time, collections

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

SCAN = [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
        101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]
NORMS = [2, 3, 5]
SCALE = 32

checks = {}
data = {'per_prime': {}}
mismatches = []

for p in SCAN:
    B = BrandtModule(p)
    ideals = B.right_ideals()
    n = len(ideals)

    # monodromy weights w_i via BFS on B2's support (as in script 128)
    B2 = B.hecke_matrix(2)
    Dw = [None] * n
    Dw[0] = QQ(1)
    queue = collections.deque([0])
    seen = {0}
    while queue:
        i = queue.popleft()
        for j in range(n):
            if j not in seen and B2[i, j] != 0 and B2[j, i] != 0:
                Dw[j] = Dw[i] * B2[j, i] / B2[i, j]
                seen.add(j)
                queue.append(j)
    if any(w is None for w in Dw):
        data['per_prime'][str(p)] = {'weights_ok': False}
        continue
    mn = min(Dw)
    w = [v / mn for v in Dw]

    row = {'n_classes': int(n), 'weights': [str(x) for x in w]}
    all_ok = True
    for nrm in NORMS:
        Bn = B.hecke_matrix(nrm)
        diag_ok = []
        for i in range(n):
            G = ideals[i].gram_matrix()
            Q = QuadraticForm(
                QQ, 4,
                [G[a, b] if a == b else 2 * G[a, b]
                 for a in range(4) for b in range(a, 4)])
            target = SCALE * nrm
            rep_count = Q.representation_number_list(target + 1)[target]
            aut_size = 2 * w[i]
            predicted = QQ(rep_count) / aut_size
            actual = QQ(Bn[i, i])
            ok = bool(predicted == actual)
            diag_ok.append(ok)
            if not ok:
                mismatches.append(
                    (int(p), int(nrm), int(i), str(predicted), str(actual)))
        row[f'diag_ok_n{nrm}'] = diag_ok
        all_ok = all_ok and all(diag_ok)
    row['all_diagonal_match'] = bool(all_ok)
    data['per_prime'][str(p)] = row
    print("  p=%-4d classes=%-3d n2=%s n3=%s n5=%s all=%s"
          % (p, n, all(row['diag_ok_n2']), all(row['diag_ok_n3']),
             all(row['diag_ok_n5']), all_ok), flush=True)

checks['P-162a all diagonal Brandt entries recovered from Gram matrices, all primes/norms'] = bool(
    not mismatches)
data['mismatches'] = mismatches
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks), data['runtime_seconds']))
with open(os.path.join(OUTDIR, "162_brandt_diagonal_from_gram.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "params": {"scan": SCAN, "norms": NORMS, "scale": SCALE},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=str)
print("saved -> _out/162_brandt_diagonal_from_gram.json")
