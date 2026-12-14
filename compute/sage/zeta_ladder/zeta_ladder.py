# compute/sage/zeta_ladder/zeta_ladder.py
# Usage (repository root): sage -python -I compute/sage/zeta_ladder/zeta_ladder.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("Do the statements of the Lean module RH.ZetaLadder (Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean) agree "
            "with an independent Sage computation, and does the cited Eisenstein congruence hold numerically where the "
            "Lean does not prove it? Checked: (a) the Lean tables bTable (B'_0..B'_100) and zetaNumTable (numerators of "
            "zeta(1-k), k = 2..100 even) against Sage's bernoulli; (b) the stated values zeta(1-k), k = 2..32, and "
            "riemannZeta(-1..-23) against mpmath's zeta at 60 digits; (c) the regular rungs (numerator +-1) to k = 2000 "
            "and abs(B_k) > k for even 18 <= k <= 2000, and the inequality 2m 63^(2m) < 2 (2m)! 10^(2m) for 9 <= m <= 1000; "
            "(d) dim S_k(SL2(Z)) from Sage's CuspForms against floor(k/12) - [k = 2 mod 12], even k <= 240; (e) the "
            "factorisations of the breaks k = 12..32 and primality of every factor (and the factorisations to k = 60); "
            "(f) the Eisenstein congruence: for k = 12..22 the normalised cusp form's a_k(p) = 1 + p^(k-1) mod every "
            "prime of the numerator, every prime p < 200; for k = 24..32 every prime of the numerator divides "
            "charpoly(T_2 | S_k) at 1 + 2^(k-1); (g) the readings: B_8 = B_4, the E_4, E_8, E_12 coefficients, the "
            "Leech q^2 coefficient 196560 = 3*65520 = 72*2730, the Siegel mass numerator = 691 N12 N16 N18 N20 N22, "
            "den B_k = prod of primes p with p-1 | k (k <= 100), 37 the smallest irregular prime, zeta(1-k) = -1/12 "
            "only at k = 2, 14 (k <= 2000).")
HYPOTHESIS = ("Every Lean table entry and stated value agrees exactly; the regular rungs are exactly 2, 4, 6, 8, 10, 14 "
              "to k = 2000 and abs(B_k) > k from 18 to 2000; the dimensions match the formula; every listed factor is "
              "prime and the products are the numerators; the Eisenstein congruence holds at every tested (k, p) and "
              "every prime of N_k divides charpoly(T_2) at the Eisenstein eigenvalue for k = 24..32; the readings hold.")
REFUTES = ("any mismatch between a Lean table entry or stated value and Sage; a regular rung outside the six weights; a "
           "dimension off the formula; a listed factor not prime; a (k, p, l) with a_k(p) != 1 + p^(k-1) mod l.")
NODES = []   # intake only (RH.ZetaLadder)
# -----------------------------------------------------------------------------------------
import os, sys, time, subprocess, datetime, platform, json, re
from fractions import Fraction as F
from sage.all import (bernoulli, factor, is_prime, CuspForms, Integer, QQ, sigma, delta_qexp, primes, prod,
                      factorial, ZZ, PolynomialRing)
from sage.version import version as SAGE_VERSION
import mpmath

NAME = "zeta_ladder"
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
params = {"K_table": 100, "K_regular": 2000, "m_growth": [9, 1000], "K_dim": 240, "eis_primes_below": 200,
          "factor_to": 60, "mp_dps": 60}
results = {}
checks = {}
mpmath.mp.dps = params["mp_dps"]

LEAN = "Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean"
src = open(LEAN).read()
def lean_list(name):
    i = src.index(f"def {name} :")
    j = src.index("[", i); k = src.index("]", j)
    return [s.strip() for s in src[j + 1:k].replace("\n", " ").split(",")]
bTab = [F(s) for s in lean_list("bTable")]
nTab = [int(s) for s in lean_list("zetaNumTable")]
print("Lean tables: bTable has", len(bTab), "entries, zetaNumTable has", len(nTab))

def Bp(n):          # Mathlib's bernoulli' (B'_1 = +1/2)
    return QQ(1) / 2 if n == 1 else bernoulli(n)
def zneg(k):        # zeta(1 - k) = -B_k/k
    return -bernoulli(k) / k

# (a) the tables
checks["(a) bTable = B'_0..B'_100 (Sage)"] = len(bTab) == 101 and all(QQ(bTab[n].numerator) / bTab[n].denominator == Bp(n) for n in range(101))
checks["(a) zetaNumTable = numerators of zeta(1-k), k = 2..100 even"] = len(nTab) == 50 and all(
    nTab[j] == zneg(2 * j + 2).numerator() for j in range(50))

# (b) stated values
stated = {2: F(-1, 12), 4: F(1, 120), 6: F(-1, 252), 8: F(1, 240), 10: F(-1, 132), 12: F(691, 32760), 14: F(-1, 12),
          16: F(3617, 8160), 18: F(-43867, 14364), 20: F(174611, 6600), 22: F(-77683, 276), 24: F(236364091, 65520),
          26: F(-657931, 12), 28: F(3392780147, 3480), 30: F(-1723168255201, 85932), 32: F(7709321041217, 16320)}
checks["(b) zetaNeg_values, k = 2..32"] = all(QQ(v.numerator) / v.denominator == zneg(k) for k, v in stated.items())
err = 0
for k in range(2, 25, 2):
    v = stated[k]
    z = mpmath.zeta(1 - k)
    e = abs(z - mpmath.mpf(v.numerator) / v.denominator) / abs(z)
    err = max(err, e)
    print(f"zeta({1 - k}) = {v}   mpmath {mpmath.nstr(z, 25)}   rel err {mpmath.nstr(e, 3)}")
results["max rel. error, riemannZeta(-1..-23) against mpmath (60 digits)"] = mpmath.nstr(err, 3)
checks["(b) riemannZeta_neg_odd_values within 1e-50"] = err < mpmath.mpf(10) ** -50

# (c) regular rungs, growth
KR = params["K_regular"]
regular = [k for k in range(2, KR + 1, 2) if abs(zneg(k).numerator()) == 1]
results["even k <= 2000 with numerator of zeta(1-k) = +-1"] = regular
checks["(c) regular rungs to 2000 are 2, 4, 6, 8, 10, 14"] = regular == [2, 4, 6, 8, 10, 14]
checks["(c) abs(B_k) > k for even 18 <= k <= 2000"] = all(abs(bernoulli(k)) > k for k in range(18, KR + 1, 2))
results["abs(B_16), abs(B_18) (the growth bound starts at 18)"] = [str(abs(bernoulli(16))), str(abs(bernoulli(18)))]
m0, m1 = params["m_growth"]
checks["(c) 2m 63^(2m) < 2 (2m)! 10^(2m), 9 <= m <= 1000"] = all(
    2 * m * 63 ** (2 * m) < 2 * factorial(2 * m) * 10 ** (2 * m) for m in range(m0, m1 + 1))
checks["(c) the growth inequality fails at m = 8 (so 9 is where it starts)"] = not (16 * 63 ** 16 < 2 * factorial(16) * 10 ** 16)
twelfth = [k for k in range(2, KR + 1, 2) if zneg(k) == QQ(-1) / 12]
checks["(g) zeta(1-k) = -1/12 only at k = 2, 14 (k <= 2000)"] = twelfth == [2, 14]

# (d) dimensions
KD = params["K_dim"]
dims = {k: CuspForms(1, k).dimension() for k in range(2, KD + 1, 2)}
checks["(d) dim S_k = floor(k/12) - [k = 2 mod 12], even k <= 240"] = all(
    dims[k] == max(k // 12 - (1 if k % 12 == 2 else 0), 0) for k in dims)
checks["(d) S_k = 0 iff numerator +-1, even k <= 240"] = all(
    (dims[k] == 0) == (abs(zneg(k).numerator()) == 1) for k in dims)
results["dim S_k at k = 12, 16, 18, 20, 22, 24"] = [dims[k] for k in (12, 16, 18, 20, 22, 24)]

# (e) factorisations
lean_breaks = {12: [691], 16: [3617], 18: [43867], 20: [283, 617], 22: [131, 593], 24: [103, 2294797], 26: [657931],
               28: [9349, 362903], 30: [1721, 1001259881], 32: [37, 683, 305065927]}
signs = {12: 1, 16: 1, 18: -1, 20: 1, 22: -1, 24: 1, 26: -1, 28: 1, 30: -1, 32: 1}
checks["(e) breaks_primes: numerators k = 12..32 are the stated signed products"] = all(
    zneg(k).numerator() == signs[k] * prod(ps) for k, ps in lean_breaks.items())
checks["(e) every stated factor is prime"] = all(is_prime(p) for ps in lean_breaks.values() for p in ps)
for k in range(12, params["factor_to"] + 1, 2):
    if k == 14: continue
    n = zneg(k).numerator()
    print(f"k = {k}: numerator of zeta(1-k) = {n} = {factor(n)}")

# (f) the Eisenstein congruence
S = {}
for k in (12, 16, 18, 20, 22):
    f = CuspForms(1, k).basis()[0]
    S[k] = f.qexp(params["eis_primes_below"] + 1)
a2 = {k: S[k][2] for k in S}
results["a_k(2) of the normalised cusp form, k = 12, 16, 18, 20, 22"] = [a2[k] for k in (12, 16, 18, 20, 22)]
checks["(f) a_k(2) = tau(2), 216, -528, 456, -288"] = [a2[k] for k in (12, 16, 18, 20, 22)] == [-24, 216, -528, 456, -288]
eis2 = {k: 1 + 2 ** (k - 1) - a2[k] for k in a2}
results["1 + 2^(k-1) - a_k(2)"] = {k: f"{eis2[k]} = {factor(eis2[k])}" for k in eis2}
checks["(f) breaks_eisenstein_two: 3*691, 9*3617, 3*43867, 3*174611, 27*77683"] = (
    [eis2[k] for k in (12, 16, 18, 20, 22)] == [3 * 691, 9 * 3617, 3 * 43867, 3 * 174611, 27 * 77683])
bad = []
for k in S:
    for p in primes(params["eis_primes_below"]):
        for l in lean_breaks[k]:
            if (S[k][p] - 1 - p ** (k - 1)) % l != 0:
                bad.append((k, p, l))
results["(k, p, l) with a_k(p) != 1 + p^(k-1) mod l, k = 12..22, p < 200"] = bad
checks["(f) Eisenstein congruence at every prime p < 200, k = 12..22"] = bad == []
cp_ok = True
for k in (24, 26, 28, 30, 32):
    T2 = CuspForms(1, k).hecke_matrix(2)
    val = T2.charpoly()(1 + 2 ** (k - 1))
    divs = [l for l in lean_breaks[k] if val % l == 0]
    print(f"k = {k}: dim {T2.nrows()}, charpoly(T_2) at 1 + 2^{k - 1} = {factor(val)}; primes of N_k dividing it: {divs}")
    cp_ok = cp_ok and divs == lean_breaks[k]
checks["(f) k = 24..32: every prime of N_k divides charpoly(T_2) at 1 + 2^(k-1)"] = cp_ok

# (g) the readings
checks["(g) B_8 = B_4 = -1/30"] = bernoulli(8) == bernoulli(4) == QQ(-1) / 30
checks["(g) 2/zeta(-3) = 240 = 1/zeta(-7); 2/zeta(-7) = 480"] = (2 / zneg(4) == 240 and 1 / zneg(8) == 240
                                                              and 2 / zneg(8) == 480)
from sage.all import eisenstein_series_qexp
E4 = eisenstein_series_qexp(4, 3, normalization='constant'); E8 = eisenstein_series_qexp(8, 3, normalization='constant')
E12 = eisenstein_series_qexp(12, 5, normalization='constant')
checks["(g) E_4, E_8 q^1 coefficients 240, 480"] = E4[1] == 240 and E8[1] == 480
checks["(g) E_12 coefficients = (2/zeta(-11)) sigma_11(n), n = 1..4"] = all(E12[n] == 2 / zneg(12) * sigma(n, 11) for n in range(1, 5))
D = delta_qexp(5)
theta = [E12[n] - QQ(65520) / 691 * D[n] for n in range(5)]
results["Leech theta E12 - (65520/691) Delta, q^0..q^4"] = [str(t) for t in theta]
checks["(g) 196560 = (2/zeta(-11))(1 + 2^11 - tau(2)) = 3*65520 = 72*2730 = 240*7*9*13"] = (
    theta[2] == 196560 == 2 / zneg(12) * (1 + 2 ** 11 - D[2]) == 3 * 65520 == 72 * 2730 == 240 * 7 * 9 * 13)
checks["(g) primes of 196560 = primes of 2730 = den B_12 = {2,3,5,7,13}"] = (
    set(Integer(196560).prime_divisors()) == set(Integer(2730).prime_divisors()) == {2, 3, 5, 7, 13}
    and bernoulli(12).denominator() == 2730)
checks["(g) primes p with p-1 | 12 are 2, 3, 5, 7, 13"] = [p for p in primes(1000) if 12 % (p - 1) == 0] == [2, 3, 5, 7, 13]
checks["(g) den B_k = prod_{p-1 | k} p, even k <= 100"] = all(
    bernoulli(k).denominator() == prod(p for p in primes(k + 2) if k % (p - 1) == 0) for k in range(2, 101, 2))
massnum = 1027637932586061520960267
N = {k: zneg(k).numerator() for k in (12, 16, 18, 20, 22)}
checks["(g) Siegel mass numerator (rank 24) = 691 N12 N16 N18 N20 N22"] = massnum == 691 * prod(N.values())
irr = [p for p in primes(3, 200) if any(bernoulli(k).numerator() % p == 0 for k in range(2, p - 2, 2))]
results["irregular primes below 200 (Kummer)"] = irr
checks["(g) 37 is the smallest irregular prime; 37 divides num B_32"] = irr[0] == 37 and bernoulli(32).numerator() % 37 == 0

results["checks"] = checks
for k_, v_ in checks.items():
    print(f"check {k_}: {v_}")
VERDICT = "positive" if all(checks.values()) else "negative"

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\nTom, 2026-12-14: \"Yes, build them\" (the regular rungs of zeta(1 - k) and the "
            f"Eisenstein congruence primes; Lean in `Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean`).\n\n"
            f"## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python -I {sys.argv[0]}`\n"
            f"- sage: SageMath version {SAGE_VERSION}; mpmath {mpmath.__version__}\n- machine: {platform.platform()}\n"
            f"- repo commit: {commit} (the proposal, script and Lean module were written before the run and are "
            f"uncommitted at it; the Lean tables were generated with Sage beforehand in an unfiled quick test, and "
            f"this run re-derives them independently)\n- parameters: `{json.dumps(params)}`\n"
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
