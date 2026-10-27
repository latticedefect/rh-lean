# pB_rows.sage p NMAX : eta row S and Fricke dual D of the Brandt level p from the CM(-108) Hom-lattice thetas
# (same construction as brandt_rows/rows_data.sage via l5_extend_rows.sage; CM cells as sl_build.sage).
# The fixed cell of W among the three CM cells is chosen by the I5 law D(n) = 2 r_K(108n - p), 108n < 2p, and checked
# by the theta functional equation theta_S(1/u) = u^2 theta_D(u) (full thetas incl. n = 0). Gates: S(n) = 6 a_eta(n), n < N0.
import sys, json, time, math
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NMAX = int(sys.argv[2])
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
cells = []
for i in range(H):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(37)
    for v in sv[36]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -6 and not any((x / d) in O for d in [2, 3]):
            cells.append(i); break
log("H = %d, CM cells %s" % (H, cells))
assert len(cells) == 3
th = {}
for a in range(3):
    for b in range(a, 3):
        t = Lid[cells[a]].multiply_by_conjugate(Lid[cells[b]]).theta_series_vector(NMAX + 1)
        th[(a, b)] = th[(b, a)] = np.array([int(x) for x in t[:NMAX + 1]], dtype=np.int64)
log("thetas to %d" % NMAX)
w = complex(-0.5, math.sqrt(3) / 2)
def row(perm):
    c = np.zeros((NMAX + 1, 3), dtype=np.int64)
    for a in range(3):
        for b in range(3):
            c[:, (-a + perm[b]) % 3] += th[(a, b)]
    return (c[:, 0] - c[:, 2]) + (c[:, 1] - c[:, 2]) * w
S = row([0, 1, 2])
N0 = p // 108 + 1
def rK(m):
    return sum(kronecker_symbol(-3, d) for d in divisors(m)) if m > 0 else 0
# a_eta from zeta_{Q(cbrt2)}/zeta
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(N0 + 5)
aeta = [0] * (N0 + 6)
for d in range(1, N0 + 6):
    if moebius(d) == 0: continue
    for m in range(1, (N0 + 5) // d + 1): aeta[d * m] += moebius(d) * zl[m - 1]
gS = all(abs(complex(S[n]) - 6 * int(aeta[n])) < 1e-9 for n in range(1, N0)); edgeN0 = complex(S[N0]).real - 6 * int(aeta[N0])
best = None; info = {}
for f in range(3):
    o = [i for i in range(3) if i != f]; perm = [0, 0, 0]; perm[f] = f; perm[o[0]] = o[1]; perm[o[1]] = o[0]
    D = row(perm)
    nz = int(np.nonzero(np.abs(D[1:]) > 1e-9)[0][0]) + 1
    i5 = [n for n in range(1, NMAX + 1) if 108 * n < 2 * p and n >= N0]
    mis = sum(1 for n in i5 if abs(complex(D[n]) - 2 * int(rK(108 * n - p))) > 1e-9) + sum(1 for n in range(1, N0) if abs(complex(D[n])) > 1e-9)
    # theta functional equation at u = 1.05, 1.2 (full thetas: S(0), D(0) included)
    X = 2 * math.pi / math.sqrt(p)
    def thv(R, u): 
        n = np.arange(NMAX + 1); return complex(np.sum(R * np.exp(-X * n * u)))
    fe = max(abs(thv(S, 1 / u) - u ** 2 * thv(D, u)) / max(1, abs(thv(S, 1 / u))) for u in (1.05, 1.2, 1.5))
    info[f] = dict(first_nonzero=nz, i5_mismatch=mis, fe_rel=fe, imag_max=float(np.max(np.abs(D.imag))))
    log("fixed cell %d: D first nonzero n = %d (N0 = %d), I5 mismatches %d of %d, theta FE rel %.2e, max|Im D| %.1e" % (f, nz, N0, mis, len(i5), fe, info[f]['imag_max']))
    if mis == 0 and (best is None or fe < info[best]['fe_rel']): best = f; Dbest = D
assert best is not None, info
log("gate S = 6 a_eta on n < N0: %s; S(N0) - 6a_eta(N0) = %g; chosen fixed cell %d" % (gS, edgeN0, best))
assert gS
m0 = 108 * N0 - p
np.savez_compressed("rows_%d.npz" % p, S=S.real, D=Dbest.real, NMAX=NMAX, N0=N0, fix=best, cells=np.array([int(c) for c in cells]), H=int(H))
json.dump(dict(p=p, H=H, N0=N0, m0=m0, p_mod_108=p % 108, cells=cells, fix=best, cand=info, gate_S=bool(gS), edge_N0=edgeN0, NMAX=NMAX, sec=time.time() - t0),
          open("rows_%d.json" % p, "w"), indent=1, default=lambda o: int(o) if hasattr(o, "is_integer") or str(type(o)).find("Integer") >= 0 else float(o))
log("wrote rows_%d.npz (m0 = %d, p mod 108 = %d)" % (p, m0, p % 108))
