# 23_gr_probes_keystone_and_local_failure.sage  (2026-09-03)
# Reproduces the four GR-probe headline numbers standing on thesis receipts
# (thesis_final/11_qm_brandt_arithmetic/sage/):
#   32_ricci_scalar_is_mass_gap.sage        -- post-processes the 281 saved raw
#     cells in _out/raw_hecke/ (NOT recomputed here): Pearson r of mean
#     Ollivier-Ricci curvature <kappa> vs normalised spectral gap
#     g = 1 - lambda_2/(q+1), across the 8 framework primes {23,47,67,107,
#     167,197,263,349}; r=0.90 all cells, 0.96 with q=p + seeds{23,47} dropped,
#     0.99 at p=167 alone.
#   33_ricci_tensor_from_directional_kappa.sage -- fresh live computation on
#     B_2(167): per-vertex Einstein scalar G(v) vs cuspidal matter density
#     T(v), Pearson -0.26 (the registered negative).
#   34_hellmann_feynman_gap_variation.sage -- fresh live computation on
#     B_2(167): Hellmann-Feynman d(gap)/d w_e vs Ollivier kappa(e), Pearson -0.34.
#   35_continuum_tower_convergence.sage -- fresh live computation across the
#     8-prime tower: sigma_{2k}/dim -> Kesten-McKay tree moments {3,15,87}.
# Numbers only.
from sage.all import *
import numpy as np
from scipy.optimize import linprog
import json, os, glob

RAW = "/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/raw_hecke"
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]

# =============================================================================
# (1) <kappa> vs normalised spectral gap, post-processing raw_hecke cells
#     stands on: 32_ricci_scalar_is_mass_gap.sage  (no recompute of raw cells)
# =============================================================================
print("=" * 78)
print("(1) <kappa>_Ollivier vs normalised spectral gap g = 1 - lambda_2/(q+1)")
print("    (post-processing 32_ricci_scalar_is_mass_gap.sage's saved raw cells)")
print("=" * 78)

n_files = sum(len(glob.glob(os.path.join(RAW, "p%d_q*.json" % p))) for p in FRAMEWORK)
print(f"  raw cells found for the 8 framework primes: {n_files} (expected 281)")

def cells_for(p):
    out = {}
    for fn in glob.glob(os.path.join(RAW, "p%d_q*.json" % p)):
        c = json.load(open(fn)); out[c['q']] = c
    return out

rows = []
for p in FRAMEWORK:
    cs = cells_for(p)
    for q in sorted(cs):
        c = cs[q]; n = int(c['dim'])
        ev = sorted(float(x) for x in c['eigenvalues'])[::-1]
        l2 = ev[1] if n > 1 else 0.0
        kap = [float(e[5]) for e in c['edges']]
        mk = (sum(kap) / len(kap)) if kap else 0.0
        ngap = 1.0 - l2 / (q + 1.0)
        rows.append((p, int(q), n, mk, ngap, q == p))

def pearson(xs, ys):
    xs = [float(x) for x in xs]; ys = [float(y) for y in ys]
    m = len(xs)
    if m < 2:
        return float('nan')
    mx = sum(xs) / m; my = sum(ys) / m
    cov = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    sx = sum((a - mx) ** 2 for a in xs) ** 0.5
    sy = sum((b - my) ** 2 for b in ys) ** 0.5
    return cov / (sx * sy) if sx * sy > 0 else float('nan')

def report(label, rs):
    r = pearson([a[3] for a in rs], [a[4] for a in rs])
    return len(rs), r

n_all, r_all = report("all cells", rows)
n_drop_both, r_drop_both = report("drop q=p and seeds{23,47}",
                                   [r for r in rows if not r[5] and r[0] not in (23, 47)])
n_167, r_167 = report("p=167 only", [r for r in rows if r[0] == 167])

print(f"  {'condition':>32} {'n':>5} {'r':>8}")
print(f"  {'all cells':>32} {n_all:>5} {r_all:>+8.4f}")
print(f"  {'drop q=p + seeds{23,47}':>32} {n_drop_both:>5} {r_drop_both:>+8.4f}")
print(f"  {'p=167 only':>32} {n_167:>5} {r_167:>+8.4f}")
print()
def cmp_line(name, got, exp, tol=0.01):
    d = abs(got - exp)
    print(f"  {name}: got {got:+.4f}, expected {exp:+.2f} -- "
          + ("matches" if d <= tol else f"differs by {d:.4f}"))
cmp_line("r (all 281 cells)", r_all, 0.90)
cmp_line("r (q=p + seeds dropped)", r_drop_both, 0.96)
cmp_line("r (p=167 alone)", r_167, 0.99)


# =============================================================================
# (2) Path A: vertex Einstein scalar G(v) vs cuspidal matter density T(v)
#     stands on: 33_ricci_tensor_from_directional_kappa.sage  (fresh, B_2(167))
# =============================================================================
print()
print("=" * 78)
print("(2) EINSTEIN SCALAR G(v) vs CUSPIDAL MATTER DENSITY T(v), B_2(167)")
print("=" * 78)

M = BrandtModule(167)
B33 = M.hecke_matrix(2)
N33 = B33.nrows()
wts = [float(w) for w in M.monodromy_weights()]
Dh = np.diag([w**0.5 for w in wts]); Dhi = np.diag([w**-0.5 for w in wts])
Bm33 = np.array([[float(B33[i, j]) for j in range(N33)] for i in range(N33)])
S33 = Dhi @ Bm33 @ Dh
S33 = 0.5 * (S33 + S33.T)
evals33, evecs33 = np.linalg.eigh(S33)
eis33 = int(np.argmin(np.abs(evals33 - 3.0)))

T33 = np.zeros(N33)
for k in range(N33):
    if k == eis33:
        continue
    T33 += (3.0 - evals33[k]) * evecs33[:, k] ** 2

edges33 = [(i, j) for i in range(N33) for j in range(i + 1, N33)
           if Bm33[i, j] > 0 or Bm33[j, i] > 0]

def bfs33(src):
    d = [-1] * N33; d[src] = 0; qq = [src]; h = 0
    while h < len(qq):
        u = qq[h]; h += 1
        for v in range(N33):
            if Bm33[u, v] > 0 and d[v] == -1:
                d[v] = d[u] + 1; qq.append(v)
    return d

dm33 = [bfs33(s) for s in range(N33)]
Aeq33 = np.zeros((2 * N33, N33 * N33))
for i in range(N33):
    for j in range(N33):
        Aeq33[i, i * N33 + j] = 1.0; Aeq33[N33 + j, i * N33 + j] = 1.0
cost33 = np.array([float(dm33[i][j]) for i in range(N33) for j in range(N33)])

kappa33 = {}
for (u, v) in edges33:
    beq = np.concatenate([Bm33[u] / 3.0, Bm33[v] / 3.0])
    r = linprog(cost33, A_eq=Aeq33, b_eq=beq, bounds=[(0, None)] * (N33 * N33), method='highs')
    kappa33[(u, v)] = 1.0 - r.fun

R33 = np.zeros(N33)
for (u, v) in edges33:
    R33[u] += kappa33[(u, v)]; R33[v] += kappa33[(u, v)]
Rbar33 = R33.mean()
G33 = R33 - 0.5 * Rbar33

def pearson_np(x, y):
    return float(np.corrcoef(np.array(x, float), np.array(y, float))[0, 1])

r_GT = pearson_np(G33, T33)
print(f"  vertices = {N33}, edges = {len(edges33)}")
print(f"  Pearson G(v) vs T(v) = {r_GT:+.4f}")
cmp_line("Pearson G(v) vs T(v)", r_GT, -0.26)


# =============================================================================
# (3) Path B: Hellmann-Feynman gap variation d(gap)/dw_e vs Ollivier kappa(e)
#     stands on: 34_hellmann_feynman_gap_variation.sage  (fresh, B_2(167))
# =============================================================================
print()
print("=" * 78)
print("(3) HELLMANN-FEYNMAN d(gap)/dw_e vs OLLIVIER kappa(e), B_2(167)")
print("=" * 78)

B34 = M.hecke_matrix(2); N34 = N33
Bm34 = Bm33
S34 = S33
evals34, evecs34 = evals33, evecs33
imax = int(np.argmax(evals34)); i2 = int(np.argsort(evals34)[-2])
lam_max, lam_2 = evals34[imax], evals34[i2]
psi_max, psi_2 = evecs34[:, imax], evecs34[:, i2]
print(f"  lambda_max = {lam_max:.4f} (Perron/photon), lambda_2 = {lam_2:.4f}, "
      f"gap = {lam_max - lam_2:.4f}")

edges34 = edges33
dlam2 = {e: 2 * psi_2[e[0]] * psi_2[e[1]] for e in edges34}
dlmax = {e: 2 * psi_max[e[0]] * psi_max[e[1]] for e in edges34}
dgap = {e: dlmax[e] - dlam2[e] for e in edges34}

kappa34 = kappa33  # identical LP definition on the same graph, reuse

def pear_dict(d1, d2):
    x = np.array([d1[e] for e in edges34]); y = np.array([d2[e] for e in edges34])
    return float(np.corrcoef(x, y)[0, 1])

r_gap = pear_dict(dgap, kappa34)
r_lam2 = pear_dict(dlam2, kappa34)
print(f"  edges = {len(edges34)}")
print(f"  Pearson d lambda_2/dw_e vs kappa(e) = {r_lam2:+.4f}")
print(f"  Pearson d(gap)/dw_e     vs kappa(e) = {r_gap:+.4f}")
cmp_line("Pearson d(gap)/dw_e vs kappa(e)", r_gap, -0.34)


# =============================================================================
# (4) Tower convergence to Kesten-McKay tree moments
#     stands on: 35_continuum_tower_convergence.sage  (fresh, 8-prime tower)
# =============================================================================
print()
print("=" * 78)
print("(4) TOWER CONVERGENCE: sigma_{2k}/dim -> KESTEN-McKAY {3,15,87}")
print("=" * 78)

KM = {2: 3, 4: 15, 6: 87}
print(f"  {'p':>4} {'dim':>4} {'s2/d':>8} {'s4/d':>8} {'s6/d':>8} {'KM2':>5} {'KM4':>5} {'KM6':>5}")
last = None
for p in FRAMEWORK:
    Mp = BrandtModule(p); Bp = Mp.hecke_matrix(2); n = Bp.nrows()
    B2 = Bp * Bp; B4 = B2 * B2; B6 = B4 * B2
    s2, s4, s6 = float(B2.trace()), float(B4.trace()), float(B6.trace())
    print(f"  {p:>4} {n:>4} {s2/n:>8.4f} {s4/n:>8.4f} {s6/n:>8.4f} "
          f"{KM[2]:>5} {KM[4]:>5} {KM[6]:>5}")
    last = (s2/n, s4/n, s6/n)
print()
print(f"  largest-p (p={FRAMEWORK[-1]}) ratios to Kesten-McKay limits: "
      f"{last[0]/KM[2]:.4f}, {last[1]/KM[4]:.4f}, {last[2]/KM[6]:.4f}")
print("  expected: KM limits {3, 15, 87} (all tower values remain finite-p, not yet at the limit)")

print()
print("END 23_gr_probes_keystone_and_local_failure.sage")
