# l5_extend_rows.sage -- extend the eta/trivial rows S, P0 and the dual D at p = 5003 beyond the cache's NMAX,
# by the same construction as brandt_rows/rows_data.sage + rows_identities.sage (theta series of I_a * conj(I_b)
# for the three CM cells; P_r = sum_k chi_r(x_k) e_{x_k}; W fixes x_f and swaps the other two, f = FIXCELL).
# Gate: the extended M(n) must equal data_<p>.json's M(n) for every n <= NMAX of the cache, and the rows equal
# rows_<p>.npz exactly. Usage: sage l5_extend_rows.sage p NMAXNEW NCPU
import sys, json, time, numpy as np
p = int(sys.argv[1]); NNEW = int(sys.argv[2]); NCPU = int(sys.argv[3])
BR = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/"
d = json.load(open(BR + "data_%d.json" % p)); xs = d["CM"]; NMAX = d["NMAX"]
t0 = time.time()
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
assert H == d["H"]
units = [len(Lid[i].left_order().unit_group()) if False else None for i in []]
cells = sorted(set(xs))
pairs = sorted(set((max(a, b), min(a, b)) for a in cells for b in cells))
@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
th = {}
for (args, kw), val in theta_pair([(a, b, NNEW) for (a, b) in pairs]): th[(args[0], args[1])] = val
print("theta done to %d in %.1fs" % (NNEW, time.time() - t0), flush=True)
M = np.array([[[th[(max(a, b), min(a, b))][n] for b in xs] for a in xs] for n in range(NNEW + 1)], dtype=np.int64)
Mc = np.array(d["M"], dtype=np.int64)
ok = bool(np.array_equal(M[:NMAX + 1], Mc))
print("gate: extended M equals cached M on n <= %d: %s" % (NMAX, ok), flush=True)
assert ok
def pair_exact(r, s, perm=(0, 1, 2)):
    c = np.zeros((NNEW + 1, 3), dtype=np.int64)
    for a in range(3):
        for b in range(3):
            k = (-r * a + s * perm[b]) % 3
            c[:, k] += M[:, a, b]
    return c[:, 0] - c[:, 2], c[:, 1] - c[:, 2]
w = complex(-0.5, float(sqrt(3)) / 2)
out = {}
for r in range(3):
    X, Y = pair_exact(r, r); out["G%d%d" % (r, r)] = X + Y * w
FIX = {5003: 0, 20021: 2, 50021: 2}[p]
f = FIX; o = [i for i in range(3) if i != f]; perm = [0, 0, 0]; perm[f] = f; perm[o[0]] = o[1]; perm[o[1]] = o[0]
for r in range(3):
    X, Y = pair_exact(r, r, perm); out["D_r%d" % r] = X + Y * w
Z = np.load(BR + "rows_%d.npz" % p)
g1 = bool(np.array_equal(out["G11"][:NMAX + 1], Z["G"][1][1])); g0 = bool(np.array_equal(out["G00"][:NMAX + 1], Z["G"][0][0]))
gd = bool(np.array_equal(out["D_r1"][:NMAX + 1], Z["D_f%d_r1" % f])); gd0 = bool(np.array_equal(out["D_r0"][:NMAX + 1], Z["D_f%d_r0" % f]))
print("gate rows: S(eta) %s, P0 row %s, D(eta) %s, D(P0) %s" % (g1, g0, gd, gd0), flush=True)
assert g1 and g0 and gd and gd0
np.savez_compressed("rows_ext_%d_%d.npz" % (p, NNEW), units=np.array([0]), NMAX=NNEW, **out)
print("wrote rows_ext_%d_%d.npz, total %.1fs" % (p, NNEW, time.time() - t0), flush=True)
