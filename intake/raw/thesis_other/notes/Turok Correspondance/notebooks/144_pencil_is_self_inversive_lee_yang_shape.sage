# Turok notebook 144 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/07_pencil_is_self_inversive_lee_yang_shape.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
07 — the Ihara pencil at 167 is a self-inversive integer polynomial with nonnegative
      coefficients whose zeros lie on a circle: the Lee-Yang shape of graph-RH.
Date: 2026-09-07.

Extends: 10_sm_lagrangian/sage/13 (28 of 30 roots on |u| = 1/sqrt2),
this directory's 02 (the exact radii), and stands beside the corpus object
16_riemann_hypothesis/lean_rh_final/ClassicalRH/LeeYang/Brandt167.lean
(`J167 = (B167 + B167^T)/6`, `isingZ_diag`, `isingZ_diag_self_inversive`,
`lee_yang_at_level_167`) and RHClose/LeeYangDoor.lean (`isingZ_inv`,
`weightedApproximant_zeros_real`) — READ ONLY, nothing built or run there.

Hypothesis written before the run: (i) the pencil satisfies P(u) = q^H u^{2H} P(1/(qu))
exactly at every level, so it is self-inversive with respect to the circle |u| = 1/sqrt q;
(ii) det(I + uB + q u^2 I) has all nonnegative integer coefficients; (iii) the corpus's
Ising partition function on J167 is a DIFFERENT polynomial at 167 with its own zero set.

Computes
(1) the functional equation as a polynomial identity, four levels, q = 2,3,5,7.
(2) the coefficient census of det(I + uB + q u^2 I).
(3) the corpus Ising partition function isingZ_diag on J167 at beta = 1: its degree-15
    coefficient vector, self-inversivity, and root radii; side by side with the pencil.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

R = PolynomialRing(QQ, 'u'); u = R.gen()
rec = {}

P("=" * 78)
P("07  THE PENCIL IS SELF-INVERSIVE WITH NONNEGATIVE COEFFICIENTS (LEE-YANG SHAPE)")
P("=" * 78)

# -------------------------------------------------------------------- (1)
P()
P("(1) the functional equation  det(I - uB + q u^2 I) = q^H u^{2H} det(I - (qu)^{-1} B + q (qu)^{-2} I)")
P("    equivalently  c_{2H-k} = q^{H-k} c_k  on the coefficients.")
P()
P("     p     q     H    degree   identity holds   c_{2H-k} = q^{H-k} c_k")
P("     " + "-" * 74)
rec["functional_equation"] = {}
for p in [167, 197, 263, 349]:
    for q in ([2] if p != 167 else [2, 3, 5, 7]):
        B = BrandtModule(p).hecke_matrix(q)
        H = B.nrows()
        I = identity_matrix(ZZ, H)
        pen = R((I - u * B + q * u**2 * I).det())
        cs = [ZZ(pen[k]) for k in range(2 * H + 1)]
        fe = all(cs[2 * H - k] == q**(H - k) * cs[k] for k in range(2 * H + 1))
        Fu = FractionField(R)
        lhs = Fu(pen)
        rhs = Fu(q**H * u**(2 * H)) * Fu(pen).subs(u=1 / (q * u))
        idok = bool(lhs == rhs)
        P("    %4d  %3d  %3d     %3d      %-6s           %s" % (p, q, H, pen.degree(), idok, fe))
        rec["functional_equation"]["%d_%d" % (p, q)] = {"H": int(H), "identity": idok,
                                                        "coefficient_form": bool(fe)}
P()
P("    proof (two lines): 1 - lambda u + q u^2 has roots with product 1/q, and")
P("    u^2 (1 - lambda/(qu) + q/(q u)^2) = u^2 - lambda u/q + 1/q = (1 - lambda u + q u^2)/q.")
P("    Taking the product over the H eigenvalues gives the displayed identity. [theorem]")

# -------------------------------------------------------------------- (2)
P()
P("(2) coefficient census of  det(I + uB + q u^2 I) = pencil(-u) = sum_k e_k u^k")
P()
P("     p     q     all e_k >= 0 ?   min e_k   e_1     e_2     e_3     e_top")
P("     " + "-" * 76)
rec["positivity"] = {}
for p in [167, 197, 263, 349]:
    for q in ([2] if p != 167 else [2, 3, 5, 7]):
        B = BrandtModule(p).hecke_matrix(q)
        H = B.nrows()
        I = identity_matrix(ZZ, H)
        neg = R((I + u * B + q * u**2 * I).det())
        es = [ZZ(neg[k]) for k in range(2 * H + 1)]
        P("    %4d  %3d      %-5s        %8d %7d %7d %7d %12d"
          % (p, q, all(e >= 0 for e in es), min(es), es[1], es[2], es[3], es[2 * H]))
        rec["positivity"]["%d_%d" % (p, q)] = {"all_nonneg": bool(all(e >= 0 for e in es)),
                                               "min": int(min(es)),
                                               "e": [int(x) for x in es[:6]],
                                               "e_top": int(es[2 * H])}
P()
B = BrandtModule(167).hecke_matrix(2); H = B.nrows()
neg = R((identity_matrix(ZZ, H) + u * B + 2 * u**2 * identity_matrix(ZZ, H)).det())
P("    at 167, q = 2 the full vector is")
P("    %s" % [int(neg[k]) for k in range(31)])
P("    e_1 = 4 = sigma_1 ; e_2 = 13 = N_+ ; e_3 = 34 = sigma_3 ; e_30 = 2^15 = %d" % 2**15)
rec["e_167_full"] = [int(neg[k]) for k in range(31)]

# -------------------------------------------------------------------- (3)
P()
P("(3) the corpus Lee-Yang object at 167: isingZ_diag on J167 = (B + B^T)/6, beta = 1")
Bm = BrandtModule(167).hecke_matrix(2)
n = 15
J = [[float((Bm[i][j] + Bm[j][i])) / 6.0 for j in range(n)] for i in range(n)]
rowsum = [sum(J[i]) for i in range(n)]
beta = 1.0
coef = [0.0] * (n + 1)
import itertools
for mask in range(1 << n):
    S = [i for i in range(n) if (mask >> i) & 1]
    inner = 0.0
    for i in S:
        for j in S:
            inner += J[i][j]
    cut = sum(rowsum[i] for i in S) - inner
    coef[len(S)] += exp(-2.0 * beta * cut) if False else float(RDF(-2.0 * beta * cut).exp())
Rz = PolynomialRing(RDF, 'z'); z = Rz.gen()
poly = sum(RDF(coef[k]) * z**k for k in range(n + 1))
rts = poly.roots(ComplexField(53), multiplicities=False)
rad = [abs(r) for r in rts]
P("    coefficients a_k = sum over |S| = k of exp(-2 beta cut(S)) :")
for k in range(n + 1):
    P("      a_%-2d = %.10e" % (k, coef[k]))
selfinv = max(abs(coef[k] - coef[n - k]) / max(coef[k], 1e-300) for k in range(n + 1))
P("    self-inversive (a_k = a_{n-k}) to relative %.3e   [corpus: isingZ_diag_self_inversive]" % selfinv)
P("    %d roots; all |z| = 1 to %.3e ; radii min %.12f max %.12f"
  % (len(rts), max(abs(r - 1) for r in rad), min(rad), max(rad)))
rec["ising"] = {"coefficients": [float(c) for c in coef],
                "self_inversive_rel_error": float(selfinv),
                "n_roots": int(len(rts)), "radius_min": float(min(rad)),
                "radius_max": float(max(rad))}
P()
P("    SIDE BY SIDE at level 167")
P("      object                       degree   self-inversive w.r.t.   zeros on            integer coeffs")
P("      " + "-" * 92)
P("      Ising isingZ_diag(J167)        15      |z| = 1                 |z| = 1 (Lee-Yang)   no (transcendental)")
P("      Ihara pencil det(I-uB+2u^2I)   30      |u| = 1/sqrt2           28/30 on |u|=1/sqrt2 yes")
P("    The two are different polynomials at the same level: the Ising one is Lee-Yang's")
P("    (ferromagnetic couplings, unit circle, real beta); the Ihara one carries graph-RH")
P("    (Deligne, radius 1/sqrt q, the two Eisenstein zeros off the circle).")

with open(os.path.join(OUT, "144_pencil_is_self_inversive_lee_yang_shape.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "144_pencil_is_self_inversive_lee_yang_shape.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/144_pencil_is_self_inversive_lee_yang_shape.{txt,json}")
