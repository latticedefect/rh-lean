# compute/sage/glued_genus_designs/glued_genus_designs.py
# Usage (repository root): sage -python -I compute/sage/glued_genus_designs/glued_genus_designs.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("What is the spherical-design strength of the E8 roots (240), the 120 unit icosians (600-cell) and the Leech "
            "minimal vectors (196560), the objects of the gluing Z2 -> E8 -> Leech "
            "(intake/raw/plans_2026-12-12/glued_genus); and does the binary icosahedral group have its first harmonic "
            "invariant in degree 12 (Klein), as the 600-cell's strength requires?")
HYPOTHESIS = ("(a) exact (Delsarte-Goethals-Seidel: X is a t-design iff S_k = sum_{x,y} C_k^{(n/2-1)}(<x,y>/r^2) = 0 for "
              "1 <= k <= t): strengths 7, 11, 11, with S_8 != 0 for E8 and S_12 != 0 for the other two; "
              "(b) the random-direction moment test of designs.py (another session's script) gives the same three numbers; "
              "(c) the Molien series of the binary icosahedral group on R^4 (left multiplication), times (1 - t^2), "
              "has coefficient 0 in degrees 1..11 and >= 1 in degree 12.")
REFUTES = "any strength other than 7, 11, 11; a harmonic invariant of the binary icosahedral group below degree 12."
NODES = []   # intake only (RH.GluedGenus)
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, itertools, math
from fractions import Fraction
import numpy as np
from sage.all import QuadraticField, QuaternionAlgebra, matrix, PowerSeriesRing, QQ, version

NAME = "glued_genus_designs"
DATE = datetime.date.today().isoformat()
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(OUT, exist_ok=True)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "log.txt"), "w")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()
params = {"kmax": 14, "random_trials": 4, "seed": 1, "leech_rows_checked": 5, "molien_degree": 30}
results = {}
checks = {}

def gegenbauer(lam, k, x):
    """C_k^{(lam)}(x) by the three-term recurrence; exact in whatever ring x lives in."""
    c0, c1 = x * 0 + 1, 2 * lam * x
    if k == 0: return c0
    for j in range(2, k + 1):
        c0, c1 = c1, (2 * x * (j - 1 + lam) * c1 - (j - 2 + 2 * lam) * c0) / j
    return c1

def strength_from_sums(S):
    for k in sorted(S):
        if S[k] != 0: return k - 1
    return max(S)

# ---- the three sets (as in designs.py) ----
E8dbl = [v for v in itertools.product([-2, 0, 2], repeat=8) if sum(x * x for x in v) == 8 and sum(v) % 4 == 0]
E8dbl += [v for v in itertools.product([-1, 1], repeat=8) if sum(v) % 4 == 0]
assert len(E8dbl) == 240
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5) / 2; sig = phi - 1
ic = []
for p in range(4):
    for s in (1, -1):
        c = [K(0)] * 4; c[p] = K(s); ic.append(c)
for sg in itertools.product([1, -1], repeat=4):
    ic.append([K(x) / 2 for x in sg])
even = [p for p in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
for p in even:
    for sg in itertools.product([1, -1], repeat=3):
        vals = [K(0), K(sg[0]), sg[1] * sig, sg[2] * phi]; c = [K(0)] * 4
        for a, b in zip(range(4), p): c[b] = vals[a]
        ic.append([x / 2 for x in c])
assert len(ic) == 120 and len({tuple(v) for v in ic}) == 120
g = [0, 2, 4, 5, 6, 10, 11]; rows = []
for s in range(12):
    w = 0
    for e in g: w |= 1 << (e + s)
    rows.append(w)
code = set()
for c in itertools.product((0, 1), repeat=12):
    w = 0
    for b, r in zip(c, rows):
        if b: w ^= r
    code.add(w | ((bin(w).count("1") % 2) << 23))
L = []
for i in range(24):
    for j in range(i + 1, 24):
        for si in (4, -4):
            for sj in (4, -4):
                v = [0] * 24; v[i] = si; v[j] = sj; L.append(v)
for w in code:
    if bin(w).count("1") == 8:
        pos = [i for i in range(24) if w >> i & 1]
        for sg in itertools.product([1, -1], repeat=8):
            if sg.count(-1) % 2 == 0:
                v = [0] * 24
                for p_, s_ in zip(pos, sg): v[p_] = 2 * s_
                L.append(v)
for w in code:
    for j in range(24):
        v = [(-1 if (w >> i & 1) else 1) for i in range(24)]
        v[j] = 3 if (w >> j & 1) else -3
        L.append(v)
L = np.array(L, dtype=np.int64)
assert L.shape == (196560, 24) and len({tuple(r) for r in L.tolist()}) == 196560
print("sets built: E8 240, icosians 120, Leech", L.shape[0], f"({time.time() - t0:.1f} s)")

# ---- (a) exact Gegenbauer sums ----
kmax = params["kmax"]
# E8: <x,y> = X.Y / 4, r^2 = 2  ->  t = X.Y / 8
dist = {}
for x in E8dbl:
    for y in E8dbl:
        v = Fraction(sum(a * b for a, b in zip(x, y)), 8)
        dist[v] = dist.get(v, 0) + 1
S_E8 = {k: sum(cnt * gegenbauer(Fraction(3), k, v) for v, cnt in dist.items()) for k in range(1, kmax + 1)}
results["E8 inner-product distribution (all 240^2 pairs, <x,y>/2)"] = {str(k): v for k, v in sorted(dist.items())}
results["E8 Gegenbauer sums S_k, k = 1..14"] = [str(S_E8[k]) for k in range(1, kmax + 1)]
results["E8 strength (exact)"] = strength_from_sums(S_E8)
# 600-cell: unit vectors, n = 4, lambda = 1
dist = {}
for x in ic:
    for y in ic:
        v = sum(a * b for a, b in zip(x, y))
        dist[v] = dist.get(v, 0) + 1
S_ic = {k: sum(cnt * gegenbauer(QQ(1), k, v) for v, cnt in dist.items()) for k in range(1, kmax + 1)}
results["600-cell inner-product distribution (all 120^2 pairs)"] = {str(k): v for k, v in dist.items()}
results["600-cell Gegenbauer sums S_k, k = 1..14"] = [str(S_ic[k]) for k in range(1, kmax + 1)]
results["600-cell strength (exact)"] = strength_from_sums(S_ic)
# Leech: |V|^2 = 32, <x,y>/r^2 = V.W / 32; rows checked, then S_k = 196560 * row sum (Co_0 is transitive: cited)
row_dists = []
for idx in np.linspace(0, L.shape[0] - 1, params["leech_rows_checked"]).astype(int):
    ips = L @ L[idx]
    vals, counts = np.unique(ips, return_counts=True)
    row_dists.append({Fraction(int(a), 32): int(b) for a, b in zip(vals, counts)})
checks["Leech rows have one inner-product distribution"] = all(d == row_dists[0] for d in row_dists)
S_L = {k: 196560 * sum(cnt * gegenbauer(Fraction(11), k, v) for v, cnt in row_dists[0].items()) for k in range(1, kmax + 1)}
results["Leech inner-product distribution (one row, <x,y>/4)"] = {str(k): v for k, v in sorted(row_dists[0].items())}
results["Leech Gegenbauer sums S_k, k = 1..14"] = [str(S_L[k]) for k in range(1, kmax + 1)]
results["Leech strength (exact)"] = strength_from_sums(S_L)
print("exact strengths:", results["E8 strength (exact)"], results["600-cell strength (exact)"], results["Leech strength (exact)"],
      f"({time.time() - t0:.1f} s)")

# ---- (b) the random-direction moment test of designs.py ----
rng = np.random.default_rng(params["seed"])
def sphere_moment(n, k):
    num = math.prod(range(k - 1, 0, -2)); den = math.prod(n + 2 * j for j in range(k // 2)); return num / den
def strength_random(X):
    X = np.asarray(X, float); n = X.shape[1]; X = X / np.linalg.norm(X, axis=1, keepdims=True)
    t = 0
    for k in range(2, kmax + 1, 2):
        ok = True
        for _ in range(params["random_trials"]):
            u = rng.normal(size=n); u /= np.linalg.norm(u)
            if abs(np.mean((X @ u) ** k) - sphere_moment(n, k)) > 1e-9: ok = False
        if not ok: return k - 1
        t = k + 1
    return t
icf = [[float(x) for x in v] for v in ic]
results["random-direction strengths (E8, 600-cell, Leech)"] = [strength_random(E8dbl), strength_random(icf), strength_random(L)]

# ---- (c) Molien series of the binary icosahedral group on R^4 = H (left multiplication) ----
Q = QuaternionAlgebra(K, -1, -1, names='i,j,k'); I_, J_, K_ = Q.gens()
basis = [Q(1), I_, J_, K_]
def coords(q): return list(q)
def left_mult_matrix(q): return matrix(K, 4, 4, [coords(q * b) for b in basis]).transpose()
units = [Q(c[0]) + c[1] * I_ + c[2] * J_ + c[3] * K_ for c in ic]
assert all(u.reduced_norm() == 1 for u in units)
deg = params["molien_degree"]
R = PowerSeriesRing(K, 't', default_prec=deg + 1); t = R.gen()
M = R(0)
for u in units:
    A = left_mult_matrix(u)
    p = (matrix.identity(K, 4) - t.polynomial() * A.change_ring(t.polynomial().parent())).det()
    M += 1 / R(p)
M = M / 120
H = (M * (1 - t ** 2)).add_bigoh(deg + 1)
Hc = [H[i] for i in range(deg + 1)]
results["Molien series coefficients (invariants), degrees 0..30"] = [str(M[i]) for i in range(deg + 1)]
results["harmonic invariants (Molien x (1 - t^2)), degrees 0..30"] = [str(c) for c in Hc]

checks["(a) E8 strength 7, S_8 != 0"] = results["E8 strength (exact)"] == 7
checks["(a) 600-cell strength 11, S_12 != 0"] = results["600-cell strength (exact)"] == 11
checks["(a) Leech strength 11, S_12 != 0"] = results["Leech strength (exact)"] == 11
checks["(b) random-direction test gives 7, 11, 11"] = results["random-direction strengths (E8, 600-cell, Leech)"] == [7, 11, 11]
checks["(c) no harmonic invariant in degrees 1..11, one in degree 12"] = all(Hc[i] == 0 for i in range(1, 12)) and Hc[12] >= 1
results["checks"] = checks
for k_, v_ in checks.items():
    print(f"check {k_}: {v_}")
VERDICT = "positive" if all(checks.values()) else "negative"

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python -I {sys.argv[0]}`\n"
            f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
            f"were written before the run and are uncommitted at it)\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time() - t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k_, v_ in results.items():
        if k_ != "checks":
            f.write(f"| {k_} | {v_} |\n")
    f.write("\n| check | holds |\n|---|---|\n")
    for k_, v_ in checks.items():
        f.write(f"| {k_} | {v_} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
