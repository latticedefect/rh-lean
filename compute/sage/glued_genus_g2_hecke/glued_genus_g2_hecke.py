# compute/sage/glued_genus_g2_hecke/glued_genus_g2_hecke.py
# Usage (repository root): sage -python -I compute/sage/glued_genus_g2_hecke/glued_genus_g2_hecke.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("For the octonion genus (G2 over Z, Coxeter's integral octonions; intake/raw/plans_2026-12-12/glued_genus/"
            "OctGenus.lean): what is the degree |K lam(p) K / K| of the Hecke operator of each dominant coroot of G2 "
            "(Macdonald: q^<2rho,lam> P_W(1/q) / P_{W_lam}(1/q)); what is q^<lam,rho> times the character of the "
            "7-dimensional representation (weights: the W-orbit of the small coroot and 0) at the trivial Satake "
            "parameter, against that degree; and does Gross's mass |zeta(-1) zeta(-5)| / 4 equal 1/|G2(F_2)|?")
HYPOTHESIS = ("(a) the small coroot (<2rho,lam> = 6, orbit 6) has degree q + q^2 + ... + q^6, the other "
              "(<2rho,lam> = 10) q^5 + ... + q^10; (b) q^3 chi_7(trivial) = 1 + q + ... + q^6 = degree + 1 (the zero "
              "weight), so the Galois trace of eps^0 + ... + eps^6 is the Hecke eigenvalue plus one; (c) the mass is "
              "1/12096 and |G2(F_2)| = 2^6 (2^6 - 1)(2^2 - 1) = 12096; (d) OctGenus.lean's g2Degree p = sum_{j<6} p^(j+1) "
              "agrees with (a) at p = 2, 3, 5, 7, 11, 13.")
REFUTES = "any other degree, a Satake difference other than 1, or a mass other than 1/12096."
NODES = []   # intake only (RH.GluedGenus)
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
from sage.all import RootSystem, QQ, bernoulli, var
from sage.version import version as _sage_version

NAME = "glued_genus_g2_hecke"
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
params = {"root_system": "G2", "primes": [2, 3, 5, 7, 11, 13]}
results = {}
checks = {}

L = RootSystem(['G', 2]).ambient_space()
pos = L.positive_roots()
rho = sum(pos) / 2
W = L.weyl_group()
q = var('q')
PW = sum(q ** w.length() for w in W)

def orbit_of(lam):
    orb, seen = [], set()
    for w in W:
        v = w.action(lam)
        t = tuple(v.to_vector())
        if t not in seen:
            seen.add(t)
            orb.append(v)
    return orb

degs = {}
for a in pos:
    lam = a.associated_coroot()
    if not all(lam.scalar(s) >= 0 for s in L.simple_roots()):
        continue
    two_rho = sum(lam.scalar(b) for b in pos)
    stab = sum(q ** w.length() for w in W if w.action(lam) == lam)
    deg = (q ** two_rho * PW.subs(q=1 / q) / stab.subs(q=1 / q)).simplify_full().expand()
    degs[int(two_rho)] = (lam, deg, len(orbit_of(lam)))
    results[f"coroot {lam}: <2rho,lam>, |W lam|, degree"] = (int(two_rho), len(orbit_of(lam)), str(deg))
    print("coroot", lam, two_rho, len(orbit_of(lam)), deg)

lam, deg, norb = degs[min(degs)]
weights = orbit_of(lam) + [L.zero()]
sat = (q ** lam.scalar(rho) * sum(q ** mu.scalar(rho) for mu in weights)).expand()
results["dim V (orbit of the small coroot and 0)"] = len(weights)
results["<lam, rho> (small coroot)"] = str(lam.scalar(rho))
results["q^<lam,rho> chi_V(trivial)"] = str(sat)
results["q^<lam,rho> chi_V(trivial) - degree"] = str((sat - deg).expand())

big_lam, big_deg, _ = degs[max(degs)]
checks["(a) small coroot: <2rho,lam> = 6, orbit 6, degree q + ... + q^6"] = bool(
    min(degs) == 6 and norb == 6 and (deg - sum(q ** j for j in range(1, 7))).expand() == 0)
checks["(a) other coroot: <2rho,lam> = 10, degree q^5 + ... + q^10"] = bool(
    max(degs) == 10 and (big_deg - sum(q ** j for j in range(5, 11))).expand() == 0)
checks["(b) q^3 chi_7 = 1 + q + ... + q^6 = degree + 1"] = bool(
    len(weights) == 7 and (sat - sum(q ** j for j in range(7))).expand() == 0 and (sat - deg).expand() == 1)

mass = abs(bernoulli(2) / 2) * abs(bernoulli(6) / 6) / 4
g2F2 = 2 ** 6 * (2 ** 6 - 1) * (2 ** 2 - 1)
results["Gross mass |zeta(-1) zeta(-5)| / 4"] = str(mass)
results["|G2(F_2)|"] = g2F2
checks["(c) mass = 1/12096 = 1/|G2(F_2)|"] = mass == QQ(1) / 12096 and g2F2 == 12096

lean_deg = {p: sum(p ** (j + 1) for j in range(6)) for p in params["primes"]}
results["g2Degree p (OctGenus.lean formula)"] = lean_deg
results["degree at p (Macdonald)"] = {p: int(deg.subs(q=p)) for p in params["primes"]}
checks["(d) g2Degree agrees with Macdonald's degree"] = all(lean_deg[p] == int(deg.subs(q=p)) for p in params["primes"])

results["checks"] = checks
for k_, v_ in checks.items():
    print(f"check {k_}: {v_}")
VERDICT = "positive" if all(checks.values()) else "negative"

commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python -I {sys.argv[0]}`\n"
            f"- sage: {_sage_version}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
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
