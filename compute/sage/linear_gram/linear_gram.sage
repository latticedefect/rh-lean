# linear_gram.sage -- stage 1 of exp linear_gram (registered 2026-11-14, compute/receipts/2026-11-14_linear_gram/proposal.md).
# Brandt rows at level p for the D = -108 CM cells, by the method of
# intake/raw/research/sage_2026-10-24/brandt_rows/rows_data.sage (read end to end; the CM-cell search and the theta series
# are that script's, the check columns too).
#
# Usage (repository root):  sage compute/sage/linear_gram/linear_gram.sage p NCPU NMAX NCOL OUTDIR
#   p      prime, p = 2 mod 3
#   NMAX   M(k) on the 3 x 3 CM block for k <= NMAX
#   NCOL   0, or: full theta columns M(k)_{a,b}, a a CM cell, b every class, k <= NCOL (the Hecke-relation control C1)
# Writes OUTDIR/rows_<p>.npz:  M (NMAX+1, 3, 3) int64, CM (3,), units (H,), and with NCOL > 0: Mcol (3, NCOL+1, H) int64.
#   M(k)_{ab} = theta coefficient of I_a conj(I_b) (symmetric form of the Brandt matrix: B(k) = M(k) diag(u)^-1, M(1) = diag(u)).
import sys, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]); NMAX = int(sys.argv[3]); NCOL = int(sys.argv[4]); OUT = sys.argv[5]
assert is_prime(p) and p % 3 == 2
t0 = time.time()
def log(*a): print("[rows p=%d %7.1fs]" % (p, time.time() - t0), *a)
c, Nn, divs = 6, 36, [2, 3]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
log("H = %d classes, window N = %d, NMAX = %d, NCOL = %d" % (H, p // 108, NMAX, NCOL))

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

xs = []; units = [0] * H; emb = {}
for (args, kw), (m, u) in cm_count(list(range(H))):
    i = args[0]; units[i] = int(u); emb[i] = m
    xs += [i] * (m // max(1, u))
xs.sort()
mass = sum(QQ(1) / u for u in units)
log("CM cells %s (optimal embeddings, units: %s)" % (xs, [(i, emb[i], units[i]) for i in sorted(set(xs))]))
log("Eichler mass sum 1/u_a = %s, (p-1)/24 = %s, equal: %s" % (mass, QQ(p - 1) / 24, mass == QQ(p - 1) / 24))
assert mass == QQ(p - 1) / 24
assert len(xs) == 3 and len(set(xs)) == 3, "expected three distinct CM cells"

@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]

pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
th = {}
for (args, kw), val in theta_pair([(a, b, NMAX) for (a, b) in pairs]):
    th[(args[0], args[1])] = val
    log("theta series of the pair %s done" % ((args[0], args[1]),))
M = np.zeros((NMAX + 1, 3, 3), dtype=np.int64)
for j, a in enumerate(xs):
    for l, b in enumerate(xs):
        M[:, j, l] = np.array(th[(max(a, b), min(a, b))][:NMAX + 1], dtype=np.int64)
assert all(int(M[1, j, j]) == units[xs[j]] for j in range(3)) and int(M[1, 0, 1]) == 0
out = dict(M=M, CM=np.array(xs, dtype=np.int64), units=np.array(units, dtype=np.int64))
if NCOL > 0:
    jobs = sorted(set((max(a, b), min(a, b), NCOL) for a in xs for b in range(H)))
    cols = {}
    for (args, kw), val in theta_pair(jobs): cols[(args[0], args[1])] = val
    Mcol = np.zeros((3, NCOL + 1, H), dtype=np.int64)
    for j, a in enumerate(xs):
        for b in range(H):
            Mcol[j, :, b] = np.array(cols[(max(a, b), min(a, b))][:NCOL + 1], dtype=np.int64)
    out['Mcol'] = Mcol
    log("check columns done (%d theta series to n = %d)" % (len(jobs), NCOL))
np.savez_compressed("%s/rows_%d.npz" % (OUT, p), **out)
log("wrote %s/rows_%d.npz" % (OUT, p))
