# compute/sage/glued_genus_neighbours/glued_genus_neighbours.py
# Usage (repository root): sage -python compute/sage/glued_genus_neighbours/glued_genus_neighbours.py
#
# ---- PROPOSAL (filled in before the run; copied into the receipt's RUN.md) ----
QUESTION = ("For the genus of even unimodular lattices of rank 16 (classes E8+E8 and D16+), how many of the "
            "Kneser 2-neighbours of each class lie in each class (the gluing operator T_2 of "
            "intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean, RH.GluedGenus.rank16); and do the "
            "automorphism group orders and first theta coefficients used there for rank 8 and rank 16 hold?")
HYPOTHESIS = ("(a) every class has (2^8-1)(2^7+1) = 32895 2-neighbours and E8 has (2^4-1)(2^3+1) = 135, all E8; "
              "(b) |Aut E8| = 696729600, |Aut E8+E8| = 2*696729600^2, |Aut D16+| = 2^15*16!; "
              "(c) n(i,j)*|Aut j| = n(j,i)*|Aut i| (Kneser/Eichler reciprocity in this direction); "
              "(d) the eigenvalues of T_2 are 32895 and 1800 (1800 = tau(2)(2^3+2^2+2+1) + (2^4+...+2^10) + 2^7, "
              "the parameter Delta_11[4]+[7]+[1] of Chenevier-Lannes as recalled, not checked against the book); "
              "(e) theta coefficients: E8 240, 2160, 6720; rank 16 both 480, 61920, 1050240.")
REFUTES = "any of (a)-(e) failing as measured; a neighbour that is not even unimodular; a root count other than 480."
NODES = []   # no dag/nodes.yaml node: an intake file (RH.GluedGenus)
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
import numpy as np
from scipy.sparse.csgraph import connected_components
from sage.all import CartanMatrix, ZZ, QQ, matrix, block_diagonal_matrix, pari, factorial, version

NAME = "glued_genus_neighbours"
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
params = {"p": 2, "ranks": [8, 16], "theta_norms": [2, 4, 6]}
results = {}
checks = {}

# ---- the lattices (Gram matrices in a Z-basis) ----
def gram_e8():
    G = matrix(ZZ, CartanMatrix(['E', 8]))      # simply laced: the Cartan matrix is the Gram matrix of the roots
    assert G.is_symmetric()
    return G

def gram_d16plus():
    n = 16
    gens = []
    for i in range(n - 1):
        v = [0] * n; v[i] = 1; v[i + 1] = -1; gens.append(v)
    v = [0] * n; v[n - 2] = 1; v[n - 1] = 1; gens.append(v)    # D16 simple roots
    gens.append([QQ(1) / 2] * n)                                  # the glue vector (1/2, ..., 1/2)
    M = matrix(QQ, gens)
    B = (2 * M).change_ring(ZZ).echelon_form()
    B = B[:B.rank()] / 2
    assert B.nrows() == n
    G = B * B.transpose()
    assert G in matrix(ZZ, n, n, 0).parent()
    return G.change_ring(ZZ)

E8 = gram_e8()
LAT = {"E8": E8, "E8+E8": block_diagonal_matrix([E8, E8]), "D16+": gram_d16plus()}
for name, G in LAT.items():
    even = all(G[t, t] % 2 == 0 for t in range(G.nrows()))
    print(f"{name}: rank {G.nrows()}, det {G.det()}, even {even}, positive definite {G.is_positive_definite()}")
    assert G.det() == 1 and even and G.is_positive_definite()

# ---- (b) automorphism group orders, (e) theta coefficients ----
for name, G in LAT.items():
    a = int(pari(G).qfauto()[0])
    results[f"|Aut {name}|"] = a
    print(f"|Aut {name}| = {a}")
    cum = [int(pari(G).qfminim(m, 0)[0]) for m in params["theta_norms"]]   # nonzero vectors of norm <= m (x^T G x)
    th = [cum[0]] + [cum[t] - cum[t - 1] for t in range(1, len(cum))]
    results[f"theta {name} (norm 2, 4, 6)"] = th
    print(f"theta {name}: vectors of norm 2, 4, 6: {th}")
w = 696729600
checks["(b) |Aut E8| = 696729600"] = results["|Aut E8|"] == w
checks["(b) |Aut E8+E8| = 2*696729600^2"] = results["|Aut E8+E8|"] == 2 * w ** 2
checks["(b) |Aut D16+| = 2^15*16!"] = results["|Aut D16+|"] == 2 ** 15 * int(factorial(16))
checks["(e) theta E8 = 240, 2160, 6720"] = results["theta E8 (norm 2, 4, 6)"] == [240, 2160, 6720]
checks["(e) theta E8+E8 = 480, 61920, 1050240"] = results["theta E8+E8 (norm 2, 4, 6)"] == [480, 61920, 1050240]
checks["(e) theta D16+ = 480, 61920, 1050240"] = results["theta D16+ (norm 2, 4, 6)"] == [480, 61920, 1050240]

# ---- Kneser 2-neighbours ----
def classify(GM):
    """Number of connected components of the root system (roots = vectors of norm 2)."""
    r = pari(GM).qfminim(2, 1000)
    V = np.array(matrix(ZZ, r[2]).transpose(), dtype=np.int64)      # one root of each pair +-r
    ip = V @ np.array(GM, dtype=np.int64) @ V.T
    ncomp, _ = connected_components(ip != 0, directed=False)
    return int(r[0]), int(ncomp)

def neighbours2(G):
    """For every nonzero v in L/2L with q(v) = v.v/2 = 0 mod 2: the 2-neighbour M = L_x + Z x/2, where x lifts v
    with x.x = 0 mod 8 and L_x = {y in L : x.y even}. Returns the list of (number of roots, root components)."""
    n = G.nrows()
    Gi = np.array(G, dtype=np.int64)
    out = []
    for bits in range(1, 2 ** n):
        x = np.array([(bits >> t) & 1 for t in range(n)], dtype=np.int64)
        xx = int(x @ Gi @ x)
        if xx % 4:
            continue                                   # q(v) odd: not isotropic
        c = (Gi @ x) % 2                               # nonzero: G is invertible mod 2
        k = int(np.nonzero(c)[0][0])
        if xx % 8:
            x[k] += 2                                  # x.x goes up by 4 mod 8 (c_k odd, G_kk even)
        assert int(x @ Gi @ x) % 8 == 0
        gens = []                                      # generators of 2M = 2 L_x + Z x
        for i in range(n):
            if i == k:
                continue
            e = [0] * n
            if c[i] == 0:
                e[i] = 2
            else:
                e[i] = 2; e[k] = 2
            gens.append(e)
        e = [0] * n; e[k] = 4; gens.append(e)
        gens.append([int(t) for t in x])
        B = matrix(ZZ, gens).echelon_form()
        B = B[:n]
        GM4 = B * G * B.transpose()
        assert all(t % 4 == 0 for t in GM4.list())
        GM = GM4 / 4
        GM = GM.change_ring(ZZ)
        assert GM.det() == 1 and all(GM[t, t] % 2 == 0 for t in range(n))
        out.append(classify(GM))
    return out

CLASS16 = {2: "E8+E8", 1: "D16+"}     # root system E8 + E8 has two components, D16 one
nbr = {}
for name in ("E8", "E8+E8", "D16+"):
    t1 = time.time()
    res = neighbours2(LAT[name])
    roots = sorted(set(r for r, _ in res))
    if name == "E8":
        tally = {"E8": sum(1 for r, c in res if r == 240 and c == 1)}
    else:
        tally = {cls: sum(1 for r, c in res if r == 480 and c == comp) for comp, cls in CLASS16.items()}
    nbr[name] = tally
    results[f"2-neighbours of {name}"] = len(res)
    results[f"2-neighbours of {name} by class"] = tally
    results[f"root counts among neighbours of {name}"] = roots
    print(f"{name}: {len(res)} 2-neighbours, root counts {roots}, by class {tally} ({time.time() - t1:.1f} s)")

checks["(a) E8 has 135 2-neighbours, all E8"] = nbr["E8"] == {"E8": 135} and results["2-neighbours of E8"] == 135
checks["(a) every rank-16 class has 32895 2-neighbours, all classified"] = all(
    results[f"2-neighbours of {c}"] == 32895 and sum(nbr[c].values()) == 32895 for c in ("E8+E8", "D16+"))
A = {c: results[f"|Aut {c}|"] for c in ("E8+E8", "D16+")}
lhs = nbr["E8+E8"]["D16+"] * A["D16+"]; rhs = nbr["D16+"]["E8+E8"] * A["E8+E8"]
results["n(E8+E8 -> D16+) * |Aut D16+|"] = lhs
results["n(D16+ -> E8+E8) * |Aut E8+E8|"] = rhs
checks["(c) n(i,j)|Aut j| = n(j,i)|Aut i|"] = lhs == rhs
T2 = matrix(ZZ, 2, 2, [nbr["E8+E8"]["E8+E8"], nbr["E8+E8"]["D16+"], nbr["D16+"]["E8+E8"], nbr["D16+"]["D16+"]])
ev = sorted(T2.charpoly().roots(ZZ, multiplicities=False))
results["T_2 rows (E8+E8, D16+), columns (E8+E8, D16+)"] = [list(r) for r in T2.rows()]
results["T_2 eigenvalues"] = [int(e) for e in ev]
print("T_2 =", T2.rows(), " eigenvalues", ev)
checks["(d) T_2 eigenvalues 1800 and 32895"] = [int(e) for e in ev] == [1800, 32895]

results["checks"] = checks
for k, v in checks.items():
    print(f"check {k}: {v}")
VERDICT = "positive" if all(checks.values()) else "negative"

# ---- receipts ----
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python {sys.argv[0]}`\n"
            f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit} (the proposal and script "
            f"were written before the run and are uncommitted at it)\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time() - t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        if k != "checks":
            f.write(f"| {k} | {v} |\n")
    f.write("\n| check | holds |\n|---|---|\n")
    for k, v in checks.items():
        f.write(f"| {k} | {v} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
