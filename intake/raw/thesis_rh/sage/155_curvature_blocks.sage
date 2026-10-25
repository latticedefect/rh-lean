"""
155_curvature_blocks.sage
Exact block decomposition of the window form's sigma-curvature at sigma = 1/2
(x = 5, EVEN6 basis, the certified object of 90/95/100).
  M(sigma) = POLE(sigma) + ARCH(sigma) - COMB(sigma)   [95's build_form]
  M'(1/2) = 0 as a matrix (95 gate A1, symmetry sigma <-> 1-sigma), hence
  qmin''(1/2) = v^T M''(1/2) v / (v^T v),  v the qmin eigenvector (simple).
Blocks at sigma = 1/2, closed form:
  ARCH''[i,j] = -2 int_0^L u^2 K_{1/2}(u) A_sym(i,j,u) / (1 - e^{-2u}) du
               (from d^2K/dsigma^2 = u^2 K; integrand regular at 0)
  COMB''[i,j] = - sum_n Lambda(n) (log n)^2 * 2 n^{-1/2} * A_sym(i,j,log n)
               (signed as it enters M)
  POLE''[i,j] = d^2/dsigma^2 [legA_i legB_j + legB_i legA_j] via mp.diff
Stages: 1 anchor/eigenvector; 2 measured curvature (finite difference, two h,
plus the M(0.49) vs M(0.51) symmetry gate); 3 ARCH''; 4 COMB''; 5 POLE'';
6 identity gate (analytic M'' vs FD M'' entrywise) + Rayleigh totals;
7 receipt-153 c1 convention comparison (data only).
Per-stage receipts in _out/155_cells/. DRYRUN=1 for a fast pass.
mpmath dps 30. OUTPUT: data only. Date 2026-07-03.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()
DRYRUN = os.environ.get("DRYRUN", "0") == "1"

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "155_cells")
os.makedirs(CELLS, exist_ok=True)

checks = {}
data = {}


def save_stage(name, obj):
    p = os.path.join(CELLS, "%s.json" % name)
    with open(p, "w") as f:
        json.dump(obj, f, indent=1, default=float)
        f.flush()
        os.fsync(f.fileno())
    print("  [stage saved] %s (%.0fs)" % (name, time.time() - T0), flush=True)


HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')
EVEN6 = [1, 3, 5, 7, 9, 11]
X = 5

# ---------- 95's machinery, verbatim conventions ----------
L = mp.log(X)


def a_k(k):
    return mp.pi * k / L


def M01(k, c):
    a = a_k(k)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A_sym(i, j, u):
    return (corr(i, j, u) + corr(j, i, u)) / 2


def arch_entry(i, j, sigma):
    A0 = A_sym(i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def f(u):
        K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
        return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
    core = mp.quad(f, [EPS, L])
    patch = f(EPS) * EPS
    tail = -A0 * mp.log(1 - mp.e**(-2 * L))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail


def teeth():
    out = []
    for n in prime_powers(2, X + 1):
        n = int(n)
        if n < 2:
            continue
        ln = mp.log(n)
        if ln >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        out.append((n, ln, lam))
    return out


TEETH = teeth()


def build_form(sigma):
    n_m = len(EVEN6)
    legA = {k: M01(k, sigma - 1) for k in EVEN6}
    legB = {k: M01(k, sigma) for k in EVEN6}
    M = mp.zeros(n_m, n_m)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            M[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, n_m):
                c = A_sym(ki, EVEN6[J], ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I, ki in enumerate(EVEN6):
        for J in range(I, n_m):
            v = arch_entry(ki, EVEN6[J], sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M


def eigsy_sorted(M):
    n = M.rows
    E, V = mp.eigsy(mp.matrix([[M[i, j] for j in range(n)] for i in range(n)]))
    evs = [mp.mpf(E[i]) for i in range(n)]
    order = sorted(range(n), key=lambda i: evs[i])
    return evs, V, order


NM = len(EVEN6)

# ---------------- stage 1 : anchor + eigenvector ----------------
M_half = build_form(HALF)
evs, V, order = eigsy_sorted(M_half)
imin = order[0]
qmin = evs[imin]
v = mp.matrix([[V[r, imin]] for r in range(NM)])
vTv = sum(v[r, 0] * v[r, 0] for r in range(NM))
gap = evs[order[1]] - evs[order[0]]
checks['S1 anchor: qmin(1/2) matches certified 4.8056447842e-13 (rel < 1e-9)'] = bool(
    abs(qmin - mp.mpf('4.8056447842364870533e-13')) / mp.mpf('4.8056e-13') < mp.mpf('1e-9'))
data['qmin_half'] = float(qmin)
data['eig_gap'] = float(gap)
save_stage("stage1_anchor", {"qmin": float(qmin), "gap": float(gap),
                             "eigs": [float(e) for e in evs],
                             "v": [float(v[r, 0]) for r in range(NM)]})

# ---------------- stage 2 : measured curvature + symmetry gate ----------------
H_LIST = ['0.02'] if DRYRUN else ['0.01', '0.02']
meas = {}
sym_dev = None
for hs in H_LIST:
    h = mp.mpf(hs)
    Mp = build_form(HALF + h)
    Mm = build_form(HALF - h)
    if sym_dev is None:
        sym_dev = max(abs(Mp[i, j] - Mm[i, j]) for i in range(NM) for j in range(NM))
    qp = eigsy_sorted(Mp)[0]
    qm = eigsy_sorted(Mm)[0]
    qup = sorted(qp)[0]
    qdn = sorted(qm)[0]
    meas[hs] = {"qmin_plus": float(qup), "qmin_minus": float(qdn),
                "second_diff": float((qup + qdn - 2 * qmin) / (h * h))}
    print("  S2 h=%s d2q=%.6e (%.0fs)" % (hs, meas[hs]["second_diff"],
                                          time.time() - T0), flush=True)
data['measured'] = meas
data['fd_symmetry_dev'] = float(sym_dev)
checks['S2 M(1/2+h) = M(1/2-h) entrywise (dev < 1e-18): M-prime vanishes'] = bool(
    sym_dev < mp.mpf('1e-18'))
if not DRYRUN:
    r_h = meas['0.01']['second_diff'] / meas['0.02']['second_diff']
    data['h_ratio'] = float(r_h)
    d2q_meas = mp.mpf(repr((4 * meas['0.01']['second_diff']
                            - meas['0.02']['second_diff']) / 3))
else:
    d2q_meas = mp.mpf(repr(meas[H_LIST[0]]['second_diff']))
data['d2qmin_measured'] = float(d2q_meas)
save_stage("stage2_measured", {"meas": meas, "sym_dev": float(sym_dev),
                               "d2q_meas": float(d2q_meas)})

# ---------------- stage 3 : ARCH'' closed form ----------------
ARCH2 = mp.zeros(NM, NM)
for I in range(NM):
    for J in range(I, NM):
        ki, kj = EVEN6[I], EVEN6[J]

        def g(u):
            K = (mp.e**(-HALF * u) + mp.e**(-(1 - HALF) * u)) / 2
            return u * u * K * A_sym(ki, kj, u) / (1 - mp.e**(-2 * u))
        val = -2 * mp.quad(g, [EPS, L])
        ARCH2[I, J] = val
        if I != J:
            ARCH2[J, I] = val
A2 = sum(v[r, 0] * sum(ARCH2[r, c] * v[c, 0] for c in range(NM))
         for r in range(NM)) / vTv
data['arch2_rayleigh'] = float(A2)
save_stage("stage3_arch", {"A2": float(A2),
                           "ARCH2": [[float(ARCH2[i, j]) for j in range(NM)]
                                     for i in range(NM)]})

# ---------------- stage 4 : COMB'' closed form (signed as in M) ----------------
COMB2 = mp.zeros(NM, NM)
for (n, ln, lam) in TEETH:
    w2 = lam * (ln * ln) * 2 * mp.mpf(n)**(-HALF)
    for I in range(NM):
        for J in range(I, NM):
            c = A_sym(EVEN6[I], EVEN6[J], ln)
            COMB2[I, J] -= w2 * c
            if I != J:
                COMB2[J, I] -= w2 * c
C2 = sum(v[r, 0] * sum(COMB2[r, c] * v[c, 0] for c in range(NM))
         for r in range(NM)) / vTv
data['comb2_rayleigh'] = float(C2)
save_stage("stage4_comb", {"C2": float(C2),
                           "COMB2": [[float(COMB2[i, j]) for j in range(NM)]
                                     for i in range(NM)]})

# ---------------- stage 5 : POLE'' (mp.diff on the closed-form legs) ----------------
POLE2 = mp.zeros(NM, NM)
for I in range(NM):
    for J in range(I, NM):
        ki, kj = EVEN6[I], EVEN6[J]

        def pole_entry(s):
            return M01(ki, s - 1) * M01(kj, s) + M01(ki, s) * M01(kj, s - 1)
        val = mp.diff(pole_entry, HALF, n=2)
        POLE2[I, J] = val
        if I != J:
            POLE2[J, I] = val
P2 = sum(v[r, 0] * sum(POLE2[r, c] * v[c, 0] for c in range(NM))
         for r in range(NM)) / vTv
data['pole2_rayleigh'] = float(P2)
save_stage("stage5_pole", {"P2": float(P2),
                           "POLE2": [[float(POLE2[i, j]) for j in range(NM)]
                                     for i in range(NM)]})

# ---------------- stage 6 : identity gate + totals ----------------
h6 = mp.mpf('0.005')
M_p = build_form(HALF + h6)
M_m = build_form(HALF - h6)
fd_dev = mp.mpf(0)
for i in range(NM):
    for j in range(NM):
        m2_fd = (M_p[i, j] + M_m[i, j] - 2 * M_half[i, j]) / (h6 * h6)
        m2_an = ARCH2[i, j] + COMB2[i, j] + POLE2[i, j]
        fd_dev = max(fd_dev, abs(m2_fd - m2_an))
data['identity_gate_entrywise_dev'] = float(fd_dev)
checks['S6 identity gate: analytic M-second-deriv = FD M-second-deriv (dev < 1e-3)'] = bool(
    fd_dev < mp.mpf('1e-3'))
total = A2 + C2 + P2
data['d2qmin_predicted'] = float(total)
frac_ac = (A2 + C2) / d2q_meas if d2q_meas != 0 else mp.mpf('nan')
data['arch_plus_comb_fraction_of_measured'] = float(frac_ac)
data['pole_fraction_of_measured'] = float(P2 / d2q_meas) if d2q_meas != 0 else None
checks['P-A arch block negative: v^T ARCH2 v < 0'] = bool(A2 < 0)
checks['P-A comb block negative (signed): v^T COMB2 v < 0'] = bool(C2 < 0)
checks['S6 Rayleigh total matches measured d2qmin (rel < 5%)'] = bool(
    abs(total - d2q_meas) / abs(d2q_meas) < mp.mpf('0.05'))
data['P_C_sign_of_pole_block'] = "positive" if P2 > 0 else "negative"
save_stage("stage6_totals", {"A2": float(A2), "C2": float(C2), "P2": float(P2),
                             "total": float(total), "measured": float(d2q_meas),
                             "identity_dev": float(fd_dev)})

# ---------------- stage 7 : receipt-153 c1 convention (data only) ----------------
c153 = {}
p153 = os.path.join(OUTDIR, "153_fake_zero_knife.json")
if os.path.exists(p153):
    with open(p153) as f:
        r153 = json.load(f)
    tab = r153.get("data", r153).get("table", None)
    c153["table_keys"] = sorted(r153.get("data", r153).keys())
    rows = []

    def walk(obj, path=""):
        if isinstance(obj, dict):
            for k2, v2 in obj.items():
                walk(v2, path + "/" + str(k2))
        elif isinstance(obj, list) and obj and isinstance(obj[0], dict):
            for idx, it in enumerate(obj):
                walk(it, path + "[%d]" % idx)
        else:
            if any(s in path.lower() for s in ["delta_w", "beta", "payment"]):
                rows.append((path, obj))
    walk(r153.get("data", r153))
    c153["raw_rows"] = [(p, float(x) if isinstance(x, (int, float)) else str(x))
                        for p, x in rows[:60]]
data['receipt153_c1_convention'] = c153
save_stage("stage7_c153", c153)

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 155_curvature_blocks -- exact sigma-curvature decomposition at 1/2 (x=5)")
print("=" * 78)
nfail = 0
for k, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", k))
    nfail += 0 if val else 1
print("-" * 78)
print("  ARCH'' = %.6e   COMB'' = %.6e   POLE'' = %.6e" % (
    data['arch2_rayleigh'], data['comb2_rayleigh'], data['pole2_rayleigh']))
print("  total  = %.6e   measured d2qmin = %.6e" % (
    data['d2qmin_predicted'], data['d2qmin_measured']))
print("  (ARCH+COMB)/measured = %.4f   POLE/measured = %s" % (
    data['arch_plus_comb_fraction_of_measured'],
    "%.4f" % data['pole_fraction_of_measured']
    if data['pole_fraction_of_measured'] is not None else "n/a"))
print("  P-C: the pole block's sign = %s" % data['P_C_sign_of_pole_block'])
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "155_curvature_blocks.json"), "w") as f:
    json.dump({"checks": {c: bool(val) for c, val in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/155_curvature_blocks.json")
