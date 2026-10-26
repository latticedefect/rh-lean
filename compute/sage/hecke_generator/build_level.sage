# build_level.sage -- Brandt data for exp_hecke_generator.  Usage: sage build_level.sage p NCPU QMAX
# Saves level_<p>.npz: B_q = hecke_matrix(q) for primes q <= QMAX (Sage convention B(n) = M(n) diag(u)^-1), u (= |O^x|),
# CM (D = -108 CM cells, method of brandt_rows/rows_data.sage), Wperm (Fricke W as a class permutation, method of
# find_v/fv_build.sage). Checks as fv_build: rows sum to q+1, B_q diag(u) symmetric, commutation, W^2 = 1, u o W = u, W B_q = B_q W.
import sys, json, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]); QMAX = int(sys.argv[3])
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
log("H =", H)
primes_q = [q for q in prime_range(2, QMAX + 1) if q != p]
T = {}
for q in primes_q:
    T[q] = Br.hecke_matrix(q); log("T_%d done" % q)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
assert sum(QQ(1) / x for x in u) == QQ(p - 1) / 24
D = diagonal_matrix(QQ, u)
chk = {}
chk['rows sum q+1'] = bool(all(all(sum(T[q].row(i)) == q + 1 for i in range(H)) for q in primes_q))
chk['B_q diag(u) symmetric'] = bool(all(T[q] * D == (T[q] * D).transpose() for q in primes_q))
chk['B_q commute (q<=11)'] = bool(all(T[a] * T[b] == T[b] * T[a] for a in primes_q[:5] for b in primes_q[:5] if a < b))
log(chk)
# ---- CM cells (rows_data.sage)
c, Nn, divs = 6, 36, [2, 3]
@parallel(ncpus=NCPU)
def cm_count(i):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(Nn + 1)
    m = 0
    for v in sv[Nn]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -c and not any((x / d) in O for d in divs): m += 1
    return m, len(sv[1])
xs = []; emb = {}
for (args, kw), (m, uu) in cm_count(list(range(H))):
    i = args[0]; emb[i] = (m, uu)
    assert uu == u[i], (i, uu, u[i])
    xs += [i] * (m // max(1, uu))
xs.sort()
log("CM cells (with multiplicity):", xs, " embeddings/units:", [(i, emb[i]) for i in sorted(set(xs))])
chk['CM'] = [int(a) for a in xs]
# ---- W (fv_build.sage)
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
    log("left-order theta prec %d: group sizes %s" % (prec, sizes))
    if max(sizes) <= 2: break
    prec *= 2
W = list(range(H))
for g in groups.values():
    if len(g) == 2: W[g[0]] = g[1]; W[g[1]] = g[0]
Wm = matrix(QQ, H, H)
for a in range(H): Wm[W[a], a] = 1
chk['W^2 = 1'] = bool(Wm * Wm == 1)
chk['u o W = u'] = bool(all(u[W[a]] == u[a] for a in range(H)))
chk['W B_q = B_q W (all q)'] = bool(all(Wm * T[q] == T[q] * Wm for q in primes_q))
chk['#fixed classes'] = int(sum(1 for a in range(H) if W[a] == a))
chk['W on CM cells'] = [int(W[a]) for a in xs]
# W from Sage directly as a check: hecke_matrix(p)
if p < 2000:
    Tp = Br.hecke_matrix(p)
    chk['W == hecke_matrix(p)'] = bool(Tp == Wm)
else:
    chk['W == hecke_matrix(p)'] = 'skipped (hecke_matrix(p) at p = %d is too slow; W from the left-order pairing, checked by W T_q = T_q W)' % p
log(chk)
out = dict(u=np.array([float(x) for x in u]), CM=np.array(xs), Wperm=np.array(W), primes=np.array(primes_q), H=H, p=p)
for q in primes_q: out['B%d' % q] = np.array(T[q].numpy(dtype=float))
out['Bp'] = np.array(Tp.numpy(dtype=float)) if not isinstance(chk['W == hecke_matrix(p)'], str) else np.zeros((H, H))
np.savez("level_%d.npz" % p, **out)
chk['seconds'] = float(time.time() - t0)
json.dump(chk, open("level_%d.json" % p, "w"), indent=1)
log("saved", chk['seconds'])
