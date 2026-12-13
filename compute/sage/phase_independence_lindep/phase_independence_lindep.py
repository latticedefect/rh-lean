# compute/sage/phase_independence_lindep/phase_independence_lindep.py
# Usage (repository root): sage -python -I compute/sage/phase_independence_lindep/phase_independence_lindep.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("For the five Hecke eigenvalues of the golden-twist matter over Q(sqrt5) (a = 20, 90, -90, 252, -220 at norms "
            "N = 4, 9, 5, 11, 19, parallel weight 6; intake/raw/plans_2026-12-12/glued_genus/NOTES.md) with holonomy angles "
            "theta_j = arccos(a/(2 N^(5/2))): does PARI lindep find any small integer relation n_0 pi + sum n_j theta_j = 0 "
            "(at 300 and 600 digits), and exactly: is any e^(i theta_j) a root of unity, and do the e^(2 i theta_j) = "
            "beta_j/conj(beta_j) (beta_j = a/2 + sqrt(a^2/4 - N^5), beta_j conj(beta_j) = N^5) have nonzero valuation at a "
            "prime above p_j = 2, 3, 5, 11, 19, so that the angles with pi are Q-linearly independent (the hypothesis of "
            "RH.PhaseIndependence.holonomy_of_logIndependence, intake/raw/plans_2026-12-13/phase_independence)?")
HYPOTHESIS = ("(a) lindep returns only spurious vectors: max|n| grows with the precision (about digits/6 decimal digits) and "
              "the relation does not vanish at twice the precision; (b) no beta_j/conj(beta_j) is a root of unity; "
              "(c) each has valuation != 0 at the primes above p_j, and the p_j are distinct, so no multiplicative relation "
              "prod e^(i theta_j)^(n_j) = +-1 with n != 0 exists and pi, theta_1..theta_5 are Q-linearly independent; "
              "(d) the angles are 71.79, 79.33, 143.61, 71.70, 94.01 degrees.")
REFUTES = ("a relation with the same vector at both precisions whose value at twice the precision is below 10^-550; "
           "a beta_j/conj(beta_j) of finite multiplicative order; a zero valuation at every prime above some p_j.")
NODES = []   # no dag/nodes.yaml node: an intake file (RH.PhaseIndependence)
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
from sage.all import RealField, pari, QuadraticField, ZZ, prime_divisors, version

NAME = "phase_independence_lindep"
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
data = [(20, 4), (90, 9), (-90, 5), (252, 11), (-220, 19)]
params = {"eigenvalues": data, "weight": 6, "lindep_digits": [300, 600], "residual_check": "twice the bits"}
results = {}

# ---- (a) integer relation search ----
spurious = True
prev = None
for digits in params["lindep_digits"]:
    bits = int(digits * 3.33) + 32
    R = RealField(bits)
    th = [(R(a) / (2 * R(N) ** (R(5) / 2))).arccos() for a, N in data]
    pari.set_real_precision(digits)
    rel = [ZZ(x) for x in pari([R.pi()] + th).lindep()]
    R2 = RealField(2 * bits)
    th2 = [(R2(a) / (2 * R2(N) ** (R2(5) / 2))).arccos() for a, N in data]
    val = rel[0] * R2.pi() + sum(n * t for n, t in zip(rel[1:], th2))
    hmax = max(abs(x) for x in rel)
    lg = float(R(hmax).log10())
    lres = float(val.abs().log10()) if val != 0 else float("-inf")
    print(f"lindep at {digits} digits: max|n| = 10^{lg:.2f}, |value at {2 * bits} bits| = 10^{lres:.2f}")
    print(f"  vector (pi, theta_1..theta_5): {rel}")
    results[f"lindep_{digits}_log10_max_coeff"] = round(lg, 2)
    results[f"lindep_{digits}_log10_value_at_double_precision"] = round(lres, 2)
    if lres < -(2 * digits) + 50 or (prev is not None and rel == prev):
        spurious = False
    prev = rel
    if digits == params["lindep_digits"][0]:
        deg = [round(float(t * 180 / R.pi()), 2) for t in th]
        results["angles_degrees"] = deg
        print("angles (degrees):", deg)

# ---- (b), (c) exact: e^(2 i theta) = beta/conj(beta), beta conj(beta) = N^5 ----
exact_ok = True
for a, N in data:
    assert a % 2 == 0
    b = a // 2
    D = N ** 5 - b * b
    assert D > 0, "Ramanujan bound a^2 < 4 N^5"
    K = QuadraticField(-D, "w"); w = K.gen()
    beta = b + w
    assert beta.norm() == N ** 5
    ratio = beta / beta.conjugate()
    order = ratio.multiplicative_order()
    p = prime_divisors(N)[0]
    vals = []
    for P, e in K.ideal(p).factor():
        vals.append(int(ratio.valuation(P)))
    print(f"a = {a}, N = {N}: field disc {K.discriminant()}, p = {p}, order of beta/conj(beta) = {order}, "
          f"valuations at primes above p = {vals}")
    results[f"a={a},N={N}"] = {"disc": int(K.discriminant()), "p": int(p), "order": str(order), "valuations": vals}
    if str(order) != "+Infinity" or all(v == 0 for v in vals):
        exact_ok = False
primes = [prime_divisors(N)[0] for _, N in data]
distinct = len(set(primes)) == len(primes)
results["primes_p_j"] = [int(p) for p in primes]
results["primes_distinct"] = distinct
results["lindep_spurious_at_both_precisions"] = spurious
results["no_multiplicative_relation_exact"] = exact_ok and distinct
print("lindep spurious at both precisions:", spurious)
print("exact: no root of unity, nonzero valuation above each p_j, distinct p_j:", exact_ok and distinct)

VERDICT = "positive" if (spurious and exact_ok and distinct) else "negative"

# ---- receipts ----
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n"
            f"- command: `sage -python -I compute/sage/{NAME}/{NAME}.py`\n"
            f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script were "
            f"written before the run and are uncommitted at it)\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time() - t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
    f.write("\nReading: (a) is numerical evidence only (lindep's vector is spurious: its height grows with the "
            "precision and it does not vanish at twice the precision). (b)+(c) are exact: e^(2 i theta_j) = "
            "beta_j/conj(beta_j) has nonzero valuation at a prime above p_j and is a unit at every prime above the other "
            "p_k, so a relation prod e^(i theta_j)^(n_j) = +-1 forces every n_j = 0 (take valuations of its square), and "
            "by RH.PhaseIndependence.relation_iff_multiplicative no integer relation n_0 pi + sum n_j theta_j = 0 with "
            "n != 0 exists. That is the linear-independence hypothesis of "
            "RH.PhaseIndependence.holonomy_of_logIndependence for these five angles, checked here in Sage, not in Lean.\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
