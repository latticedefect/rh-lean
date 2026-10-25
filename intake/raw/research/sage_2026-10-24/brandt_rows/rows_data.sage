# Stage 1: level data for the Brandt row family.  Usage: sage rows_data.sage p NCPU [NMAX]
# Level p (= 2 mod 3, prime), D = -108 (Z[6 omega], conductor 6). Builds:
#   * the Brandt module (Sage BrandtModule(p)), its right ideal classes I_a, unit counts u_a = |O_a^x|;
#     Eichler mass sum_a 1/u_a, checked against (p-1)/24;
#   * the CM cells: classes whose left order holds an optimal embedding of Z[6 omega] (as afe_test.sage);
#   * M(n)_{ab} = theta coefficient of I_a * conj(I_b) (the symmetric "Gram" form of B(n): M(1) = diag(u)),
#     for a, b in the CM cells, n <= NMAX (default max(160 N + 200, N^2 + 50), N = p // 108);
#   * check columns: M(n)_{a,b} for a in the CM cells and b over ALL classes, n <= NCOL (= 60),
#     used to verify the photon vector and the Hecke relation independently of the CM-only data.
# Output: data_<p>.json
import sys, json, time
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
assert is_prime(p) and p % 3 == 2
Nwin = p // 108
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else max(160 * Nwin + 200, Nwin ** 2 + 50)
NCOL = 60
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
c, Nn, divs = 6, 36, [2, 3]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
log("H = %d classes, window N = %d, NMAX = %d" % (H, Nwin, NMAX))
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
log("CM cells %s (optimal embeddings / units: %s); unit counts present %s" % (
    xs, [(i, emb[i], units[i]) for i in sorted(set(xs))], sorted(set(units))))
log("Eichler mass sum 1/u_a = %s, (p-1)/24 = %s, equal: %s" % (mass, QQ(p - 1) / 24, mass == QQ(p - 1) / 24))
cells = sorted(set(xs))
pairs = sorted(set((max(a, b), min(a, b)) for a in cells for b in cells))
@parallel(ncpus=NCPU)
def theta_pair(a, b, prec):
    return [int(t) for t in Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec + 1)]
th = {}
for (args, kw), val in theta_pair([(a, b, NMAX) for (a, b) in pairs]): th[(args[0], args[1])] = val
log("CM pair theta series done (%d pairs to n = %d)" % (len(pairs), NMAX))
cols = {}
jobs = [(max(a, b), min(a, b), NCOL) for a in cells for b in range(H)]
jobs = sorted(set(jobs))
for (args, kw), val in theta_pair(jobs): cols[(args[0], args[1])] = val
log("check columns done (%d theta series to n = %d)" % (len(jobs), NCOL))
Mcm = [[[th[(max(a, b), min(a, b))][n] for b in xs] for a in xs] for n in range(NMAX + 1)]
Mcol = {str(a): [[int(cols[(max(a, b), min(a, b))][n]) for b in range(H)] for n in range(NCOL + 1)] for a in cells}
json.dump(dict(p=int(p), H=int(H), window=int(Nwin), NMAX=int(NMAX), NCOL=int(NCOL), CM=[int(a) for a in xs], units=units,
               mass=str(mass), M=Mcm, Mcol=Mcol), open("data_%d.json" % p, "w"))
log("wrote data_%d.json" % p)
