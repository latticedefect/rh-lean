"""cand_theta step 1 (registered: compute/receipts/2026-10-30_cand_theta/proposal.md).
Brandt matrices T_n, 1 <= n <= NMAX, at prime level q, and the Eichler metric in which they are self-adjoint.
Usage: sage -python ct_brandt.py <q> <NMAX> <out.json>"""
import sys, json, time
from sage.all import BrandtModule, matrix, QQ, ZZ, diagonal_matrix
q, NMAX, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
t0 = time.time()
Br = BrandtModule(q)
h = Br.dimension()
w = [ZZ(x) for x in Br.monodromy_weights()]   # |O_i^x|/2
T = {n: Br.hecke_matrix(n) for n in range(1, NMAX + 1)}
# self-adjointness test: find diagonal M (from weights) with M T = T^t M, or M^{-1}
cands = {'w': diagonal_matrix(QQ, w), 'winv': diagonal_matrix(QQ, [1 / x for x in w])}
ok = {}
for nm, M in cands.items():
    ok[nm] = all(M * T[n] == T[n].transpose() * M for n in T)
    ok[nm + '_rows'] = all(M * T[n].transpose() == T[n] * M for n in T)
print('q', q, 'h', h, 'weights', w, 'selfadjoint tests', ok, 'secs', round(time.time() - t0, 1), flush=True)
json.dump({'q': q, 'h': int(h), 'weights': [int(x) for x in w], 'tests': ok,
           'T': {str(n): [[int(x) for x in r] for r in T[n].rows()] for n in T}}, open(OUT, 'w'))
