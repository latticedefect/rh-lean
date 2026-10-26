# build_level.sage p NCPU NMAX -- new Brandt level for exp_front_law (recipe of new-physics brandt_rows/rows_data.sage +
# rows_identities.sage, read-only there; re-typed here, check columns dropped). Output rows_<p>.npz in this folder.
import sys, json, math, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]); NMAX = int(sys.argv[3])
assert is_prime(p) and p % 3 == 2
Nwin = p // 108
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
c, Nn, divs = 6, 36, [2, 3]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
log("H = %d, window N = %d, NMAX = %d" % (H, Nwin, NMAX))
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
xs = []; units = [0] * H
for (args, kw), (m, u) in cm_count(list(range(H))):
    i = args[0]; units[i] = int(u); xs += [i] * (m // max(1, u))
xs.sort()
mass = sum(QQ(1) / u for u in units)
log("CM cells %s; Eichler mass ok: %s" % (xs, mass == QQ(p - 1) / 24))
assert len(set(xs)) == 3 and len(xs) == 3
cells = xs
pairs = sorted(set((max(a, b), min(a, b)) for a in cells for b in cells))
@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
th = {}
for (args, kw), val in theta_pair([(a, b, NMAX) for (a, b) in pairs]): th[(args[0], args[1])] = val
log("CM pair theta series done")
M = np.array([[[th[(max(a, b), min(a, b))][n] for b in xs] for a in xs] for n in range(NMAX + 1)], dtype=np.int64)
def pair_exact(r, s, perm=(0, 1, 2)):
    cc = np.zeros((NMAX + 1, 3), dtype=np.int64)
    for a in range(3):
        for b in range(3):
            k = (-r * a + s * perm[b]) % 3
            cc[:, k] += M[:, a, b]
    return cc[:, 0] - cc[:, 2], cc[:, 1] - cc[:, 2]
w = complex(-0.5, math.sqrt(3) / 2)
G = {}
for r in range(3):
    X, Y = pair_exact(r, r); assert np.all(Y == 0); G[r] = X.astype(float)
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(NMAX)
aeta = np.zeros(NMAX + 1)
for dd in range(1, NMAX + 1):
    mu = moebius(dd)
    if mu == 0: continue
    for m in range(1, NMAX // dd + 1): aeta[dd * m] += int(mu) * int(zl[m - 1])
ff = next((n for n in range(1, NMAX + 1) if int(G[1][n]) != 6 * int(aeta[n])), None)
log("eta row: G_1(n) = 6 a_eta(n) for 1 <= n < %s (N = %d)" % (ff, Nwin))
sig = np.array([0.0] + [float(sigma(n // p ** valuation(n, p), 1)) for n in range(1, NMAX + 1)])
dn = np.array([0.0] + [float(number_of_divisors(n)) for n in range(1, NMAX + 1)])
duals = {}
for f in range(3):
    o = [i for i in range(3) if i != f]
    perm = [0, 0, 0]; perm[f] = f; perm[o[0]] = o[1]; perm[o[1]] = o[0]
    for r in range(3):
        X, Y = pair_exact(r, r, perm)
        duals["D_f%d_r%d" % (f, r)] = X + Y * w
Gfull = np.zeros((3, 3, NMAX + 1), dtype=complex)
for r in range(3): Gfull[r, r] = G[r]
np.savez_compressed("rows_%d.npz" % p, G=Gfull, aeta=aeta, sig=sig, dn=dn, window=Nwin, NMAX=NMAX, p=p, H=H,
                    units=np.array(units), cells=np.array(xs), **duals)
log("wrote rows_%d.npz" % p)
