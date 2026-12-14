# compute/sage/e8_anisotropy/e8_anisotropy.py
# Usage (repository root): sage -python -I compute/sage/e8_anisotropy/e8_anisotropy.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("Is E8's first departure from round symmetry Ramanujan's tau? For the E8 shell S_n (vectors of norm 2n), the "
            "degree-8 defect D(n) = sum_{x in S_n} x_1^8 - |S_n| n^4/8 (the round sphere's value is |S_n| (2n)^4 / 128); "
            "and, one rung down, the degree-4 defect sum x_1^4 - |S_n| n^2/24 of the two rank-16 lattices E8+E8 and D16+.")
HYPOTHESIS = ("(a) D(n) = -(3/2) tau(n) for n = 1..10, tau from Sage's delta_qexp (the degree-8 harmonic theta series of "
              "E8 has weight 4 + 8 = 12 and is a cusp form, so a multiple of Delta: Venkov); "
              "(b) the exact numbers the Lean module checks: |S_n| = 240, 2160, 6720 and sum y_1^8 over the doubled "
              "vectors y = 2x = 7296, 1115136, 17321472 for n = 1, 2, 3 (so D = -3/2, 36, -378); "
              "(c) the rank-16 degree-4 defects are 16 tau(n) (E8+E8) and 40 tau(n) (D16+) for n = 1..7.")
REFUTES = "any n with D(n) != -(3/2) tau(n); any Lean number above off; a rank-16 ratio D/tau that changes with n."
NODES = []   # intake only (RH.E8Anisotropy)
# -----------------------------------------------------------------------------------------
import os, sys, time, subprocess, datetime, platform, json
from fractions import Fraction as F
from functools import lru_cache
from sage.all import delta_qexp, sigma
from sage.version import version as SAGE_VERSION

NAME = "e8_anisotropy"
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
params = {"e8_enumerated_shells": [1, 2, 3, 4], "e8_counted_shells": "1..10", "rank16_shells": "1..7"}
results = {}
checks = {}

NMAX = 10
tau = [int(c) for c in delta_qexp(NMAX + 1).list()]   # tau[n], tau[0] = 0
print("tau(1..10) from delta_qexp:", tau[1:NMAX + 1])

def sphere_moment(n, k):
    """E[x_1^k] on the unit sphere of R^n: (k-1)!!/(n(n+2)...(n+k-2)) for even k."""
    num = den = 1
    for j in range(k // 2):
        num *= 2 * j + 1; den *= n + 2 * j
    return F(num, den)
assert sphere_moment(8, 8) == F(1, 128) and sphere_moment(16, 4) == F(1, 96)

# ---- (a, b) E8 by direct enumeration, doubled coordinates y = 2x: all even or all odd, sum y = 0 mod 4, sum y^2 = 8n
def vecs(k, N, par):
    """integer vectors of length k, every coordinate = par mod 2, sum of squares N (the Lean module's parShell)"""
    if k == 0:
        if N == 0: yield ()
        return
    for a in range(-N, N + 1):
        if a % 2 == par and a * a <= N:
            for t in vecs(k - 1, N - a * a, par):
                yield (a,) + t
def e8_shell_dbl(n):
    return [y for par in (0, 1) for y in vecs(8, 8 * n, par) if sum(y) % 4 == 0]

print("== E8, enumerated: |S_n|, even/odd, sum y_1^8, sum x_1^8, round |S| n^4/8, D(n), D/tau(n)")
lean_numbers = {1: (240, 7296), 2: (2160, 1115136), 3: (6720, 17321472)}
enum = {}
for n in params["e8_enumerated_shells"]:
    S = e8_shell_dbl(n)
    ev = sum(1 for y in S if y[0] % 2 == 0)
    m8dbl = sum(y[0] ** 8 for y in S)
    mom = F(m8dbl, 256)
    rnd = sphere_moment(8, 8) * len(S) * (2 * n) ** 4
    D = mom - rnd
    enum[n] = (len(S), m8dbl, mom, D)
    print(f"n = {n}: |S| = {len(S)} ({ev} + {len(S) - ev}), sum y_1^8 = {m8dbl}, sum x_1^8 = {mom}, round = {rnd}, "
          f"D = {D}, D/tau = {D / tau[n]}")
    results[f"E8 shell {n}: #S, sum y_1^8 (doubled), sum x_1^8, round, D"] = [len(S), m8dbl, str(mom), str(rnd), str(D)]
checks["(b) #S_n = 240 sigma_3(n), n = 1..4"] = all(enum[n][0] == 240 * sigma(n, 3) for n in enum)
checks["(b) Lean numbers (#S_n, sum y_1^8) for n = 1, 2, 3"] = all(enum[n][:2] == lean_numbers[n] for n in lean_numbers)

# ---- E8 and D16+ by representation counts (no enumeration), to n = 10 and n = 7
@lru_cache(None)
def cnt(k, m, par):
    """number of vectors in Z^k, all coordinates = par mod 2, sum of squares m"""
    if m < 0: return 0
    if k == 0: return 1 if m == 0 else 0
    r = int(m ** 0.5) + 1
    return sum(cnt(k - 1, m - a * a, par) for a in range(-r, r + 1) if a % 2 == par and a * a <= m)
def dplus(k, n, deg):
    """|S_n| and sum x_1^deg over the norm-2n shell of D_k^+ (k = 0 mod 8). Doubled y: all even (sum y = 0 mod 4 is
    automatic, sum y/2 = sum (y/2)^2 = 2n mod 2), or all odd with sum y = 0 mod 4 (half of them: flip the last sign)."""
    if n == 0: return 1, F(0)
    N = 8 * n; size = 0; mom = F(0); r = int(N ** 0.5) + 1
    for a in range(-r, r + 1):
        if a * a > N: continue
        c = cnt(k - 1, N - a * a, a % 2)
        if a % 2: assert c % 2 == 0; c //= 2
        size += c; mom += c * F(a, 2) ** deg
    return size, mom

print("== E8, counted: n, |S_n|, sum x_1^8, D(n), D/tau(n)")
ratios8 = {}; agree = True
for n in range(1, NMAX + 1):
    s, m = dplus(8, n, 8)
    D = m - sphere_moment(8, 8) * s * (2 * n) ** 4
    ratios8[n] = D / tau[n]
    if n in enum: agree = agree and (s, m) == (enum[n][0], enum[n][2])
    print(f"n = {n:2d}: |S| = {s:6d}, sum x_1^8 = {m}, D = {D}, D/tau = {ratios8[n]}")
results["E8 D(n)/tau(n), n = 1..10"] = [str(ratios8[n]) for n in range(1, NMAX + 1)]
checks["(a) D(n) = -(3/2) tau(n), n = 1..10"] = all(ratios8[n] == F(-3, 2) for n in ratios8)
checks["counted and enumerated E8 shells agree (#S_n, sum x_1^8), n = 1..4"] = agree

# ---- (c) rank 16, degree 4
print("== rank 16, degree 4: n, |S_n|, sum x_1^4 (E8+E8, D16+), D = sum - |S| n^2/24, D/tau")
E8m4 = {i: dplus(8, i, 4) for i in range(0, 8)}
r16 = {}
for n in range(1, 8):
    s16, m16 = dplus(16, n, 4)
    se = sum(E8m4[i][0] * E8m4[n - i][0] for i in range(n + 1))
    me = sum(E8m4[i][1] * E8m4[n - i][0] for i in range(n + 1))
    rnd_e, rnd_d = sphere_moment(16, 4) * se * (2 * n) ** 2, sphere_moment(16, 4) * s16 * (2 * n) ** 2
    De, Dd = me - rnd_e, m16 - rnd_d
    r16[n] = (De / tau[n], Dd / tau[n])
    print(f"n = {n}: |S| = {se} / {s16}, sum x_1^4 = {me} / {m16}, D = {De} / {Dd}, D/tau = {r16[n][0]} / {r16[n][1]}")
    results[f"rank 16 shell {n}: #S, sum x_1^4 (E8+E8, D16+), D (E8+E8, D16+)"] = [se, str(me), str(m16), str(De), str(Dd)]
checks["(c) #S_n = 480 sigma_7(n) for both, n = 1..7"] = all(
    dplus(16, n, 4)[0] == 480 * sigma(n, 7) for n in range(1, 8))
checks["(c) D = 16 tau(n) (E8+E8) and 40 tau(n) (D16+), n = 1..7"] = all(r16[n] == (16, 40) for n in r16)

results["checks"] = checks
for k_, v_ in checks.items():
    print(f"check {k_}: {v_}")
VERDICT = "positive" if all(checks.values()) else "negative"

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\nTom, 2026-12-14: \"Put it all in\" (E8's first break of round symmetry is Ramanujan's "
            f"tau; Lean in `Vendor/Whole/Dec14/E8Anisotropy/E8Anisotropy.lean`).\n\n"
            f"## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python -I {sys.argv[0]}`\n"
            f"- sage: SageMath version {SAGE_VERSION}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
            f"were written before the run and are uncommitted at it)\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time() - t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k_, v_ in results.items():
        if k_ != "checks":
            f.write(f"| {k_} | {v_} |\n")
    f.write("\n| check | holds |\n|---|---|\n")
    for k_, v_ in checks.items():
        f.write(f"| {k_} | {v_} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
