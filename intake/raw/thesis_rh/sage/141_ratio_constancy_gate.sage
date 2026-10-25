"""
141_ratio_constancy_gate.sage
Stage-(D) Test 1: the ratio-constancy gate at p = 167. For n in
{2, 3, 4, 5}: v_n = B_n[0, :]; Eichler weights w by BFS from B_2's
support; mass pairing <u, v>_mu = sum u_c v_c / w_c; cuspidal
projection v_n^cusp = v_n - (<v_n, 1>_mu / <1, 1>_mu) * 1;
r(n) = <v_n^cusp, v_n^cusp>_mu / Lambda(n). All lattice arithmetic
exact over QQ; Lambda values as exact logs. Reports r(n), the relative
spread, and the removed photon fractions. Date 2026-07-03.
"""
from sage.all import BrandtModule, QQ, vector, log as slog, SR
import json, os, time, collections

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}

B = BrandtModule(167)
B2 = B.hecke_matrix(2)
n_cls = 15

# Eichler weights by BFS (the 124/128 recovery)
Dw = [None] * n_cls
Dw[0] = QQ(1)
queue = collections.deque([0])
seen = {0}
while queue:
    i = queue.popleft()
    for j in range(n_cls):
        if j not in seen and B2[i, j] != 0 and B2[j, i] != 0:
            Dw[j] = Dw[i] * B2[j, i] / B2[i, j]
            seen.add(j)
            queue.append(j)
mn = min(Dw)
w = [v / mn for v in Dw]


def pair(u, v):
    return sum(QQ(u[c]) * QQ(v[c]) / QQ(w[c]) for c in range(n_cls))


ones = [QQ(1)] * n_cls
mass = pair(ones, ones)
LAM = {2: slog(SR(2)), 3: slog(SR(3)), 4: slog(SR(2)), 5: slog(SR(5))}

rvals = {}
photon_fracs = {}
cusp_norms = {}
for n in (2, 3, 4, 5):
    Bn = B.hecke_matrix(n)
    vn = [QQ(Bn[0, j]) for j in range(n_cls)]
    coef = pair(vn, ones) / mass
    vc = [vn[c] - coef * QQ(1) for c in range(n_cls)]
    cn = pair(vc, vc)  # exact rational
    cusp_norms[n] = cn
    photon_fracs[n] = coef
    rvals[n] = float(cn / LAM[n].n(50))
    print("  n=%d  cusp_norm=%s  photon_coef=%s  r(n)=%.6f"
          % (n, cn, coef, rvals[n]), flush=True)

rlist = [rvals[n] for n in (2, 3, 4, 5)]
rmean = sum(rlist) / 4
spread = (max(rlist) - min(rlist)) / rmean if rmean != 0 else float('inf')
checks['P-141a r(n) constant across teeth (rel spread < 0.20)'] = bool(
    spread < 0.20)
data['r_values'] = {str(n): rvals[n] for n in rvals}
data['relative_spread'] = float(spread)
data['cusp_norms_exact'] = {str(n): str(cusp_norms[n]) for n in cusp_norms}
data['photon_coefs_exact'] = {str(n): str(photon_fracs[n])
                              for n in photon_fracs}
data['mass'] = str(mass)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  r values:", ["%.5f" % rvals[n] for n in (2, 3, 4, 5)],
      " spread: %.4f" % spread)
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "141_ratio_constancy_gate.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data, "params": {"p": 167,
                                        "teeth": [2, 3, 4, 5]}},
              f, indent=2, default=str)
print("saved -> _out/141_ratio_constancy_gate.json")
