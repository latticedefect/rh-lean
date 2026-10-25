# fv_build.sage -- build BrandtModule(p) once and cache what find_v needs.  Usage: sage fv_build.sage p NCPU
# Saves fv_level_<p>.npz: T2,T3,T5,T7 (Sage hecke_matrix, default = direct algorithm), u (= 2 * monodromy weights = |O_b^x|),
# CM (the three D = -108 CM cells, from ../brandt_rows/data_<p>.json), Mc[n, b, k] = M(n)_{b, x_k} (theta columns at the CM
# cells, n < N = p // 108, as ../pontryagin_index/pencil_level.sage), Wperm (Fricke W = T_p as a permutation of classes).
# W construction: W_p acts on classes as Frobenius j -> j^p (Deuring); j and j^p have isomorphic left orders, distinct
# Frobenius orbits have non-isomorphic left orders, so W pairs the classes whose left-order theta series
# (theta of I_a * conj(I_a), = N(I_a) * O_L(I_a)) agree. Precision is raised until every group has size 1 or 2.
# Checks: W^2 = 1, u o W = u, W T_l = T_l W exactly (l = 2, 3, 5, 7), T_l diag(u) symmetric, rows of T_l sum to l + 1.
import sys, json, time, os
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
log("H =", H)
T = {}
for l in (2, 3, 5, 7):
    T[l] = Br.hecke_matrix(l); log("T_%d done" % l)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
assert sum(QQ(1) / x for x in u) == QQ(p - 1) / 24
D = diagonal_matrix(QQ, u)
chk = {}
for l in (2, 3, 5, 7):
    chk['T_%d diag(u) symmetric' % l] = bool(T[l] * D == (T[l] * D).transpose())
    chk['T_%d rows sum l+1' % l] = bool(all(sum(T[l].row(i)) == l + 1 for i in range(H)))
    chk['T_%d integral' % l] = bool(all(x in ZZ for x in T[l].list()))
chk['T_l commute'] = bool(all(T[a] * T[b] == T[b] * T[a] for a in (2, 3, 5, 7) for b in (2, 3, 5, 7) if a < b))
log(chk)
# ---- W
@parallel(ncpus=NCPU)
def lo_theta(a, prec):
    return tuple(int(t) for t in Lid[a].multiply_by_conjugate(Lid[a]).theta_series_vector(prec + 1))
prec = 40
while True:
    fp = {}
    for (args, kw), val in lo_theta([(a, prec) for a in range(H)]):
        fp[args[0]] = val
    groups = {}
    for a in range(H): groups.setdefault(fp[a], []).append(a)
    sizes = sorted(set(len(g) for g in groups.values()))
    log("left-order theta to prec %d: group sizes %s, #groups %d" % (prec, sizes, len(groups)))
    if max(sizes) <= 2: break
    prec *= 2
W = list(range(H))
for g in groups.values():
    if len(g) == 2: W[g[0]] = g[1]; W[g[1]] = g[0]
Wm = matrix(QQ, H, H)
for a in range(H): Wm[W[a], a] = 1           # W e_a = e_{W a}
chk['W^2 = 1'] = bool(Wm * Wm == 1)
chk['u o W = u'] = bool(all(u[W[a]] == u[a] for a in range(H)))
for l in (2, 3, 5, 7):
    chk['W T_%d = T_%d W' % (l, l)] = bool(Wm * T[l] == T[l] * Wm)
chk['#fixed classes (F_p-rational j)'] = int(sum(1 for a in range(H) if W[a] == a))
chk['left-order theta precision'] = int(prec)
log(chk)
# ---- theta columns at the CM cells (pencil_level F)
d = json.load(open("../brandt_rows/data_%d.json" % p))
xs = d['CM']; Nw = d['window']
assert d['H'] == H and all(int(d['units'][b]) == int(u[b]) for b in range(H))
chk['W on CM cells'] = [int(W[a]) for a in xs]
@parallel(ncpus=NCPU)
def theta_col(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
cols = {}
for (args, kw), val in theta_col([(a, b, Nw) for a in xs for b in range(H)]):
    cols[(args[0], args[1])] = val
Mc = np.zeros((Nw, H, 3))
for k, a in enumerate(xs):
    for b in range(H):
        Mc[:, b, k] = cols[(a, b)][:Nw]
chk['T_q vs theta columns'] = float(max(float(np.max(np.abs(np.array([float(T[q][b, a]) for b in range(H)]) - Mc[q, :, k] / u[a])))
                           for q in (2, 3, 5, 7) for k, a in enumerate(xs)))
log("theta columns done; check", chk['T_q vs theta columns'])
np.savez("fv_level_%d.npz" % p, T2=np.array(T[2].numpy(dtype=float)), T3=np.array(T[3].numpy(dtype=float)),
         T5=np.array(T[5].numpy(dtype=float)), T7=np.array(T[7].numpy(dtype=float)), u=np.array([float(x) for x in u]),
         CM=np.array(xs), Mc=Mc, Wperm=np.array(W), N=Nw)
chk['seconds'] = float(time.time() - t0)
json.dump(chk, open("fv_level_%d.json" % p, "w"), indent=1)
log("saved", chk)
