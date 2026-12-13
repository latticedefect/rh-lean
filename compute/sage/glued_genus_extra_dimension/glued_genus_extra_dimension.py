# compute/sage/glued_genus_extra_dimension/glued_genus_extra_dimension.py
# Usage (repository root): sage -python -I compute/sage/glued_genus_extra_dimension/glued_genus_extra_dimension.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("Does a harmonic polynomial of degree d act on the glued lattices as 2d extra dimensions, so that each rung's "
            "harmonic theta series first lands on a cusp form when n + 2d reaches the next level: E8 (n = 8) at d = 8 on "
            "Delta, E8+E8 (n = 16) at d = 4 on Delta, Leech (n = 24, no roots) at d = 12 on Delta^2 "
            "(intake/raw/plans_2026-12-12/glued_genus, NOTES 'The extra dimension', Tom: 'Make it a receipt')?")
HYPOTHESIS = ("Exact rational sums of the zonal harmonic of degree d about a shortest vector v over the shells: "
              "(a) E8, shells 1..5: d = 2, 4, 6 give 0; d = 8 gives a multiple of tau(1..5) = 1, -24, 252, -1472, 4830; "
              "(b) E8+E8, shells 1..3: d = 2 gives 0; d = 4 gives a multiple of tau(1..3) = 1, -24, 252; "
              "(c) Leech, shells 2 and 3 (norms 4, 6): d = 2..10 give 0; d = 12 gives a multiple of the Delta^2 "
              "coefficients 1, -48; the norm-6 shell has 16773120 vectors; "
              "(d) the roots of E8+E8 and of D16+ are exactly 3-designs.")
REFUTES = ("a nonzero sum below the predicted degree; a degree-8 / degree-4 / degree-12 ratio other than tau or the Delta^2 "
           "coefficient; a shell count other than the known one.")
NODES = []   # intake only (RH.GluedGenus)
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, itertools
from fractions import Fraction
import numpy as np
from sage.all import version

NAME = "glued_genus_extra_dimension"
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
params = {"E8_shells": 5, "E8E8_shells": 3, "Leech_shells": [2, 3], "chunk": 2000000}
results = {}
checks = {}

def gegenbauer(lam, k, x):
    c0, c1 = x * 0 + 1, 2 * lam * x
    if k == 0: return c0
    for j in range(2, k + 1):
        c0, c1 = c1, (2 * x * (j - 1 + lam) * c1 - (j - 2 + 2 * lam) * c0) / j
    return c1

def zonal_sum(dist, d, lam, nx2, nv2):
    """sum over a shell of |x|^d |v|^d C_d^lam(<x,v>/(|x||v|)), from the distribution {<x,v>: count}; exact for even d:
    C_d has only even powers t^(2j), and t^2 = <x,v>^2 / (|x|^2 |v|^2)."""
    assert d % 2 == 0
    # coefficients of C_d^lam as a polynomial in t, exactly
    coeffs = {0: Fraction(1)}; prev = {}
    # build by recurrence on coefficient dicts
    c0, c1 = {0: Fraction(1)}, {1: 2 * Fraction(lam)}
    for j in range(2, d + 1):
        new = {}
        for e, c in c1.items(): new[e + 1] = new.get(e + 1, 0) + 2 * (j - 1 + Fraction(lam)) * c / j
        for e, c in c0.items(): new[e] = new.get(e, 0) - (j - 2 + 2 * Fraction(lam)) * c / j
        c0, c1 = c1, new
    poly = c1 if d >= 1 else c0
    N = Fraction(nx2) * Fraction(nv2)          # |x|^2 |v|^2
    total = Fraction(0)
    for ip, cnt in dist.items():
        val = Fraction(0)
        for e, c in poly.items():
            if c == 0: continue
            assert e % 2 == 0
            val += c * Fraction(ip) ** e * N ** ((d - e) // 2)
        total += cnt * val
    return total

def distribution(V, v):
    ips = V @ v
    vals, counts = np.unique(ips, return_counts=True)
    return {int(a): int(b) for a, b in zip(vals, counts)}

# ---- (a) E8, doubled integer coordinates: |x|^2 = (Sum y^2)/4, <x,v> = (y.w)/4 ----
def e8_shells(nmax):
    out = {n: [] for n in range(1, nmax + 1)}
    for parity in (0, 1):
        vals = [a for a in range(-6, 7) if a % 2 == parity]
        def rec(prefix, s):
            if len(prefix) == 8:
                if s > 0 and s % 8 == 0 and sum(prefix) % 4 == 0 and s // 8 <= nmax: out[s // 8].append(prefix)
                return
            for a in vals:
                if s + a * a <= 8 * nmax: rec(prefix + [a], s + a * a)
        rec([], 0)
    return {n: np.array(vs, np.int64) for n, vs in out.items()}
E8 = e8_shells(params["E8_shells"])
sizes = [len(E8[n]) for n in range(1, 6)]
results["E8 shell sizes (1..5)"] = sizes
checks["E8 shell sizes are 240 sigma_3(n)"] = sizes == [240, 2160, 6720, 17520, 30240]
w = E8[1][0]
tau = [1, -24, 252, -1472, 4830]
for d in (2, 4, 6, 8):
    sums = [zonal_sum({Fraction(k, 4): c for k, c in distribution(E8[n], w).items()}, d, 3, 2 * n, 2) for n in range(1, 6)]
    results[f"E8 degree {d} zonal sums, shells 1..5"] = [str(s) for s in sums]
    if d < 8:
        checks[f"E8 degree {d} vanishes on shells 1..5"] = all(s == 0 for s in sums)
    else:
        checks["E8 degree 8 proportional to tau(1..5)"] = sums[0] != 0 and [s / sums[0] for s in sums] == tau
print(f"E8 done ({time.time() - t0:.1f} s)")

# ---- (b) E8 + E8 ----
shells = {0: np.zeros((1, 8), np.int64)}; shells.update({n: E8[n] for n in range(1, 4)})
def e8e8_dist(n, w):
    """distribution of <(a,b),(w,0)> = <a,w> over the vectors (a,b) of norm 2n of E8 + E8 (doubled coordinates)."""
    dist = {}
    for m in range(0, n + 1):
        da = distribution(shells[m], w) if m > 0 else {0: 1}
        nb = len(shells[n - m])
        for k, c in da.items(): dist[k] = dist.get(k, 0) + c * nb
    return dist
EEsizes = [sum(c for c in e8e8_dist(n, w).values()) for n in range(1, 4)]
results["E8+E8 shell sizes (1..3)"] = EEsizes
checks["E8+E8 shell sizes are 480 sigma_7(n)"] = EEsizes == [480, 61920, 1050240]
for d in (2, 4):
    sums = [zonal_sum({Fraction(k, 4): c for k, c in e8e8_dist(n, w).items()}, d, 7, 2 * n, 2) for n in range(1, 4)]
    results[f"E8+E8 degree {d} zonal sums, shells 1..3"] = [str(s) for s in sums]
    if d == 2:
        checks["E8+E8 degree 2 vanishes on shells 1..3"] = all(s == 0 for s in sums)
    else:
        checks["E8+E8 degree 4 proportional to tau(1..3)"] = sums[0] != 0 and [s / sums[0] for s in sums] == tau[:3]

# ---- (d) rank-16 roots: exact design strength (Gegenbauer sums, lambda = 7) ----
def strength(V, r2dbl, lam, kmax=8):
    G = V @ V.T
    vals, counts = np.unique(G, return_counts=True)
    for k in range(1, kmax + 1):
        S = sum(int(c) * gegenbauer(Fraction(lam), k, Fraction(int(v), r2dbl)) for v, c in zip(vals, counts))
        if S != 0: return k - 1, str(S)
    return kmax, "0"
EEroots = np.vstack([np.hstack([E8[1], np.zeros((240, 8), np.int64)]), np.hstack([np.zeros((240, 8), np.int64), E8[1]])])
D16 = []
for i in range(16):
    for j in range(i + 1, 16):
        for si in (2, -2):
            for sj in (2, -2):
                v = [0] * 16; v[i] = si; v[j] = sj; D16.append(v)
D16 = np.array(D16, np.int64)
for name, V in (("E8+E8 roots", EEroots), ("D16+ roots", D16)):
    t, S = strength(V, 8, 7)
    results[f"{name}: design strength, first nonzero Gegenbauer sum"] = [t, S]
    checks[f"{name} are exactly 3-designs"] = t == 3

# ---- (c) Leech, sqrt8-scaled coordinates: |x|^2 = (Sum x^2)/8, <x,v> = (x.y)/8 ----
# Golay code (as in designs.py); membership: all x_i = m (mod 2); m = 0: {i : x_i = 2 (mod 4)} in C; m = 1:
# {i : x_i = 1 (mod 4)} in C; Sum x_i = 4m (mod 8). The shells are generated by shape from this description.
g = [0, 2, 4, 5, 6, 10, 11]; rows = []
for s in range(12):
    ww = 0
    for e in g: ww |= 1 << (e + s)
    rows.append(ww)
code = set()
for c in itertools.product((0, 1), repeat=12):
    ww = 0
    for b, r in zip(c, rows):
        if b: ww ^= r
    code.add(ww | ((bin(ww).count("1") % 2) << 23))
assert len(code) == 4096
codewords = sorted(code)
def bits(ww): return np.array([(ww >> i) & 1 for i in range(24)], np.int64)
CW = np.array([bits(ww) for ww in codewords])                  # 4096 x 24
weight = CW.sum(1)
def sign_vectors(k):                                            # all 2^k sign patterns, k x 2^k
    return np.array(list(itertools.product([1, -1], repeat=k)), np.int64)

def leech_shell_dist(norm2scaled, y, chunk_cb):
    """Generate every Leech vector with Sum x^2 = norm2scaled (8 * norm) by shape, call chunk_cb(X) on blocks."""
    count = 0
    if norm2scaled == 32:
        # (4,4,0^22): any signs
        X = []
        for i in range(24):
            for j in range(i + 1, 24):
                for si in (4, -4):
                    for sj in (4, -4):
                        v = np.zeros(24, np.int64); v[i] = si; v[j] = sj; X.append(v)
        X = np.array(X); chunk_cb(X); count += len(X)
        # (2^8) on octads, even number of minus signs
        S8 = sign_vectors(8); S8 = S8[(S8 == -1).sum(1) % 2 == 0]
        for ww in CW[weight == 8]:
            pos = np.nonzero(ww)[0]; X = np.zeros((len(S8), 24), np.int64); X[:, pos] = 2 * S8
            chunk_cb(X); count += len(X)
        # (3, 1^23) odd: residues from a codeword c = {i : x_i = 1 mod 4}
        for cw in CW:
            base = np.where(cw == 1, 1, -1)
            X = np.tile(base, (24, 1))
            for j in range(24): X[j, j] = -3 if cw[j] == 1 else 3
            X = X[(X.sum(1) % 8) == 4]
            chunk_cb(X); count += len(X)
    elif norm2scaled == 48:
        # (2^12) on dodecads, Sum = 0 mod 8
        S12 = sign_vectors(12)
        for ww in CW[weight == 12]:
            pos = np.nonzero(ww)[0]; X = np.zeros((len(S12), 24), np.int64); X[:, pos] = 2 * S12
            X = X[(X.sum(1) % 8) == 0]; chunk_cb(X); count += len(X)
        # (4, 2^8, 0^15): octad of 2's, a 4 off the octad, Sum = 0 mod 8
        S9 = sign_vectors(9)
        for ww in CW[weight == 8]:
            pos = np.nonzero(ww)[0]; off = np.nonzero(ww == 0)[0]
            for j in off:
                X = np.zeros((len(S9), 24), np.int64); X[:, pos] = 2 * S9[:, :8]; X[:, j] = 4 * S9[:, 8]
                X = X[(X.sum(1) % 8) == 0]; chunk_cb(X); count += len(X)
        # odd shapes from a codeword c = {i : x_i = 1 mod 4}: (5, 1^23) and (3^3, 1^21)
        triples = np.array(list(itertools.combinations(range(24), 3)), np.int64)   # 2024 x 3
        for cw in CW:
            base = np.where(cw == 1, 1, -1)
            X = np.tile(base, (24, 1))
            for j in range(24): X[j, j] = 5 if cw[j] == 1 else -5
            X = X[(X.sum(1) % 8) == 4]; chunk_cb(X); count += len(X)
            X = np.tile(base, (len(triples), 1))
            three = np.where(cw == 1, -3, 3)
            r = np.arange(len(triples))[:, None]
            X[r, triples] = three[triples]
            X = X[(X.sum(1) % 8) == 4]; chunk_cb(X); count += len(X)
    return count

def check_norm_and_parity(X, n2):
    assert np.all((X * X).sum(1) == n2)

# v: a minimal vector (4, 4, 0^22)
v = np.zeros(24, np.int64); v[0] = 4; v[1] = 4
leech_dist = {}
for n2 in (32, 48):
    dist = {}
    seen = []
    def cb(X, dist=dist, n2=n2):
        check_norm_and_parity(X, n2)
        vals, counts = np.unique(X @ v, return_counts=True)
        for a, b in zip(vals, counts): dist[int(a)] = dist.get(int(a), 0) + int(b)
    cnt = leech_shell_dist(n2, v, cb)
    leech_dist[n2] = dist
    results[f"Leech shell Sum x^2 = {n2} (norm {n2 // 8}): vectors"] = cnt
    results[f"Leech shell norm {n2 // 8}: <x,v> distribution (scaled by 8)"] = {str(k): c for k, c in sorted(dist.items())}
    print(f"Leech shell norm {n2 // 8}: {cnt} vectors ({time.time() - t0:.1f} s)")
checks["Leech norm-4 shell has 196560 vectors (the description reproduces the minimal vectors)"] = \
    results["Leech shell Sum x^2 = 32 (norm 4): vectors"] == 196560
checks["Leech norm-6 shell has 16773120 vectors"] = results["Leech shell Sum x^2 = 48 (norm 6): vectors"] == 16773120
checks["Leech norm-4 distribution against v is the receipt's (1, 4600, 47104, 93150, ...)"] = \
    leech_dist[32] == {-32: 1, -16: 4600, -8: 47104, 0: 93150, 8: 47104, 16: 4600, 32: 1}
for d in range(2, 13, 2):
    sums = [zonal_sum({Fraction(k, 8): c for k, c in leech_dist[n2].items()}, d, 11, n2 // 8, 4) for n2 in (32, 48)]
    results[f"Leech degree {d} zonal sums, norms 4 and 6"] = [str(s) for s in sums]
    if d < 12:
        checks[f"Leech degree {d} vanishes on norms 4 and 6"] = all(s == 0 for s in sums)
    else:
        checks["Leech degree 12 proportional to Delta^2 = q^2 - 48 q^3"] = sums[0] != 0 and sums[1] / sums[0] == -48
results["checks"] = checks
for k_, v_ in checks.items():
    print(f"check {k_}: {v_}")
VERDICT = "positive" if all(checks.values()) else "negative"

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python -I {sys.argv[0]}`\n"
            f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
            f"were written before the run and are uncommitted at it; the quick test it repeats is "
            f"intake/raw/plans_2026-12-12/glued_genus/scratch/extra_dimension.py)\n- parameters: `{json.dumps(params)}`\n"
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
