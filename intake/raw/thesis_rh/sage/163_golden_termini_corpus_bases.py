"""
163_golden_termini_corpus_bases.py
The golden 2-cycle at both packing termini, expressed in the CORPUS'S OWN
bases (registration in proof.md, 2026-07-04, BEFORE this run). E8: the
Bourbaki Coxeter^6 element converted to the corpus E8Matrix basis (native
construction). Leech: receipt 148's order-5 sigma transported through an
explicitly-computed isometry to the corpus leechGeneratorMatrixInt basis.
All identities exact over ZZ; Lean literal strings dumped (pure data).
Run: sage 163_golden_termini_corpus_bases.py  (.py: the preparser
object-poisons numpy/matrix mixes). Data only. 2026-07-04.
"""
from sage.all import (WeylGroup, matrix, identity_matrix, ZZ, QQ,
                      QuadraticForm)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}


def rows_to_lean(M):
    n = M.nrows()
    body = ";\n    ".join(
        ", ".join(str(M[i, j]) for j in range(M.ncols())) for i in range(n))
    return "!![\n    " + body + "]"


def golden_certs(name, A, G):
    """The four exact identities for an order-5 golden element A on Gram G."""
    n = A.nrows()
    I = identity_matrix(ZZ, n)
    th = A + A ** 4
    out = {}
    out["integer"] = A.base_ring() == ZZ or all(x in ZZ for x in A.list())
    out["order5"] = bool(A ** 5 == I and A != I)
    out["isometry"] = bool(A * G * A.transpose() == G)
    out["theta_golden"] = bool(th ** 2 + th == I)
    out["theta_gram_symm"] = bool((th * G).transpose() == th * G)
    out["trace_A"] = int(A.trace())
    out["trace_theta"] = int(th.trace())
    print("  [%s] int=%s order5=%s isom=%s theta=%s thG=%s trA=%d trTh=%d"
          % (name, out["integer"], out["order5"], out["isometry"],
             out["theta_golden"], out["theta_gram_symm"], out["trace_A"],
             out["trace_theta"]), flush=True)
    return out, th


# ---------------- E8: native construction on the corpus basis ----------------
# corpus E8Matrix rows (Dim8/E8/Basic.lean:236), doubled to be integer (2B):
BE = matrix(ZZ, [
    [4, 0, 0, 0, 0, 0, 0, 0],
    [-2, 2, 0, 0, 0, 0, 0, 0],
    [0, -2, 2, 0, 0, 0, 0, 0],
    [0, 0, -2, 2, 0, 0, 0, 0],
    [0, 0, 0, -2, 2, 0, 0, 0],
    [0, 0, 0, 0, -2, 2, 0, 0],
    [0, 0, 0, 0, 0, -2, 2, 0],
    [1, 1, 1, 1, 1, 1, 1, 1]])
B = BE.change_ring(QQ) / 2
G_E8 = BE * BE.transpose()          # = 4 * Gram(B); isometry statements equal
data["G_E8_over4_det"] = int((G_E8 / 4).det())

W = WeylGroup(['E', 8], implementation="matrix")
gens = W.simple_reflections()
c = gens[1]
for i in range(2, 9):
    c = c * gens[i]
S = matrix(QQ, c.matrix())          # ambient 8x8, orthogonal
I8Q = identity_matrix(QQ, 8)
checks["GATE E8 Coxeter orthogonal + order 30"] = \
    bool(S * S.transpose() == I8Q and S ** 30 == I8Q
         and S ** 15 != I8Q and S ** 10 != I8Q and S ** 6 != I8Q)
S6 = S ** 6

A_E8 = None
for cand in [B * S6 * B.inverse(), B * S6.transpose() * B.inverse()]:
    if all(x in ZZ for x in cand.list()):
        cand = cand.change_ring(ZZ)
        if cand ** 5 == identity_matrix(ZZ, 8) and \
                cand * G_E8 * cand.transpose() == G_E8:
            A_E8 = cand
            break
checks["P-163a E8 golden element found on the corpus basis"] = A_E8 is not None
if A_E8 is not None:
    certs, th_E8 = golden_certs("E8", A_E8, G_E8)
    data["E8"] = certs
    checks["P-163a E8 all four identities + traces (-2, -4)"] = \
        bool(all(certs[k] for k in
                 ["integer", "order5", "isometry", "theta_golden",
                  "theta_gram_symm"])
             and certs["trace_A"] == -2 and certs["trace_theta"] == -4)
    data["lean_A_E8"] = rows_to_lean(A_E8)
    data["lean_theta_E8"] = rows_to_lean(th_E8)
    data["lean_G_E8"] = rows_to_lean(G_E8)

# ---------------- Leech: transport of receipt 148's sigma ----------------
with open(os.path.join(OUTDIR, "148_golden_leech_witness_feed.json")) as f:
    R148 = json.load(f)["data"]
G_ours = matrix(ZZ, R148["gram_rows"])
sig_ours = matrix(ZZ, R148["sigma_rows"])

M = matrix(ZZ, [
    [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
    [2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0],
    [0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
    [-3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])
G8 = M * M.transpose()
checks["GATE corpus Leech Gram: entries = 0 mod 8, (G/8) det 1, min-diag 4"] = \
    bool(all(x % 8 == 0 for x in G8.list())
         and (G8 / 8).det() == 1
         and min((G8 / 8).diagonal()) == 4)
G_th = (G8 / 8).change_ring(ZZ)

t_iso0 = time.time()
Q_th = QuadraticForm(ZZ, 2 * G_th)
Q_ours = QuadraticForm(ZZ, 2 * G_ours)
res = Q_th.is_globally_equivalent_to(Q_ours, return_matrix=True)
data["isometry_seconds"] = float(time.time() - t_iso0)
Tm = matrix(ZZ, res) if res is not False and res is not True else None
checks["P-163b explicit isometry corpus-Leech <-> 148-Leech found"] = \
    Tm is not None

sig_th = None
if Tm is not None:
    # determine the convention of Tm empirically, then transport
    cands = []
    for Tc in [Tm, Tm.transpose(), Tm.inverse(), Tm.transpose().inverse()]:
        if Tc * G_ours * Tc.transpose() == G_th:
            cands.append(Tc)
    data["isometry_convention_matches"] = len(cands)
    # row action of 148's sigma on our coordinates (test both conventions)
    Racts = [R for R in [sig_ours, sig_ours.transpose()]
             if R * G_ours * R.transpose() == G_ours]
    for Tc in cands:
        for R in Racts:
            cand = Tc * R * Tc.inverse()
            if all(x in ZZ for x in cand.list()):
                cand = cand.change_ring(ZZ)
                if cand ** 5 == identity_matrix(ZZ, 24) and \
                        cand * G_th * cand.transpose() == G_th:
                    sig_th = cand
                    break
        if sig_th is not None:
            break
checks["P-163b Leech golden element on the corpus basis"] = sig_th is not None
if sig_th is not None:
    certs, th_L = golden_certs("Leech", sig_th, G_th)
    data["Leech"] = certs
    checks["P-163b Leech all four identities + traces (-6? recorded, -12)"] = \
        bool(all(certs[k] for k in
                 ["integer", "order5", "isometry", "theta_golden",
                  "theta_gram_symm"])
             and certs["trace_theta"] == -12)
    data["lean_sigma_L"] = rows_to_lean(sig_th)
    data["lean_theta_L"] = rows_to_lean(th_L)
    data["lean_G_L"] = rows_to_lean(G_th)

data["runtime_seconds"] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
with open(os.path.join(OUTDIR, "163_golden_termini_corpus_bases.json"),
          "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/163_golden_termini_corpus_bases.json")
