# Turok notebook 163 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/09b_root_number_partition_from_brandt.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
09b — §13.1.7c's root-number partition re-derived from the BRANDT matrices alone.
Date: 2026-09-07.

Lean variant of 09: no newform q-expansions, no PARI. The Hecke eigenvalues come from
B_p(167) via the spectral projector of B_2(167), then a_n is built by multiplicativity.

Extends: receipts 159, 121 (the three original verifications of the Fricke partition),
11_qm_brandt_arithmetic/sage/97 and 140 (L'(f_6^sigma,1) at both places).

Hypothesis written before the run: the golden pair has a_167 = -1, Atkin-Lehner w_167 = +1,
root number -1 and L(1) = 0 at both places, with L'(1) = 0.81964228357730 and 1.11670077306332;
the twelve wild embeddings have a_167 = +1, root number +1 and L(1) != 0, one near 0.8826.

First run (2026-09-07) mislabelled the level-prime eigenvalue as w_167 instead of a_167 and so
inverted eps on all fourteen cuspidal modes; corrected here before any verdict was recorded.

Computes
(1) the 15 simple eigenvalues of B_2(167) and their spectral projectors at 300 bits.
(2) a_p per mode from B_p(167), p < 70; a_n by multiplicativity to n = 64
    (the completed-L sums converge to ~13 digits at that cutoff: exp(-2 pi 64/sqrt167) = 3e-14).
(3) the eigenvalue of B_167(167) is a_167 (Sage's hecke_matrix at the level prime is U_N,
    not the Fricke involution): for weight 2 prime level, a_N = -w_N and eps = -w_N = a_N.
    Convention checked against receipt 140 ("a_167 = -1 ... w_167 = +1 ... eps = -1").
(4) L(f^sigma,1) for eps = +1 and L'(f_6^sigma,1) for eps = -1, from the completed
    functional equation.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

RF = RealField(300)
N = 167
PMAX = 70
NTERMS = 64
rec = {}

P("=" * 78)
P("09b  THE ROOT-NUMBER PARTITION AT 167, FROM THE BRANDT MATRICES ALONE")
P("=" * 78)

BM = BrandtModule(N)
B2 = BM.hecke_matrix(2)
H = B2.nrows()
lams = []
for r, m in B2.charpoly().roots(AA, multiplicities=True):
    lams += [RF(r)] * m
assert len(lams) == H and len(set(lams)) == H

I = identity_matrix(RF, H)
B2r = B2.change_ring(RF)
vecs = []
for i, lam in enumerate(lams):
    Mp = identity_matrix(RF, H)
    for j, mu in enumerate(lams):
        if j != i:
            Mp = Mp * (B2r - mu * I)
    col = None
    for c in range(H):
        v = Mp.column(c)
        if max(abs(x) for x in v) > RF(10)**(-40):
            col = v; break
    v = col / max(abs(x) for x in col)
    vecs.append(v)

P()
P("(1) fifteen simple eigenvalues, spectral projectors at 300 bits")
P("     residual max |B_2 v - lambda v| over the fifteen modes: %.3e"
  % float(max(max(abs(x) for x in (B2r * v - lam * v)) for lam, v in zip(lams, vecs))))

# ------------------------------------------------------------------- (2)(3)
P()
P("(2)(3) a_p per mode from B_p, and the Atkin-Lehner eigenvalue from B_167")
prs = [p for p in prime_range(2, PMAX) if p != N]
ap = {p: [] for p in prs}
for p in prs:
    Bp = BM.hecke_matrix(p).change_ring(RF)
    for lam, v in zip(lams, vecs):
        w = Bp * v
        k = max(range(H), key=lambda i: abs(v[i]))
        ap[p].append(w[k] / v[k])
BAL = BM.hecke_matrix(N).change_ring(RF)
aN_eig = []
for lam, v in zip(lams, vecs):
    w = BAL * v
    k = max(range(H), key=lambda i: abs(v[i]))
    aN_eig.append(w[k] / v[k])
P("     B_167(167)^2 = I : %s ; its eigenvalues a_167 on the fifteen modes: %s"
  % (bool(BM.hecke_matrix(N)**2 == identity_matrix(ZZ, H)),
     [int(round(float(x))) for x in aN_eig]))
P("     convention: a_N = -w_N and eps = -w_N = a_N for weight 2, prime level (receipt 140).")

def build_an(idx):
    """a_n by Hecke multiplicativity from the a_p; a_{167} = -w_167 at the bad prime."""
    apl = {q: ap[q][idx] for q in prs}
    aN = aN_eig[idx]
    def a_pk(q, e):
        if q == N:
            return aN**e
        x0, x1 = RF(1), apl[q]
        for _ in range(2, e + 1):
            x0, x1 = x1, apl[q] * x1 - RF(q) * x0
        return x1
    a = [RF(0)] * (NTERMS + 1)
    a[1] = RF(1)
    for n in range(2, NTERMS + 1):
        val = RF(1)
        for (qq, ee) in factor(n):
            val *= a_pk(qq, ee)
        a[n] = val
    return a

sqN = RF(N).sqrt()
twopi = 2 * RF.pi()
P()
P("(4) the L-values from the completed functional equation")
P("     mode  lambda_2            a_167  w_167   eps    L(1) or L'(1)")
P("     " + "-" * 76)
rows = []
for idx, lam in enumerate(lams):
    if abs(lam - 3) < RF(10)**(-20):
        P("     %3d   %+.15f   %+3d   %+4d    ---    Eisenstein (photon)"
          % (idx, float(lam), int(round(float(aN_eig[idx]))), -int(round(float(aN_eig[idx])))))
        rows.append({"mode": int(idx), "lambda_2": str(lam), "sector": "Eisenstein"})
        continue
    a = build_an(idx)
    eps = int(round(float(aN_eig[idx])))     # eps = a_167
    w = -eps                                  # the Fricke eigenvalue
    if eps == 1:
        L1 = 2 * sum(a[n] / n * (-twopi * n / sqN).exp() for n in range(1, NTERMS + 1))
        P("     %3d   %+.15f   %+3d   %+4d    %+2d     L(1)  = %.18f"
          % (idx, float(lam), eps, w, eps, float(L1)))
        rows.append({"mode": int(idx), "lambda_2": str(lam), "w_167": w, "eps": eps,
                     "L_1": str(L1), "Lprime_1": None})
    else:
        Ld = 2 * sum(a[n] / n * RF(exponential_integral_1(RealField(200)(twopi * n / sqN)))
                     for n in range(1, NTERMS + 1))
        P("     %3d   %+.15f   %+3d   %+4d    %+2d     L(1)=0, L'(1) = %.18f"
          % (idx, float(lam), eps, w, eps, float(Ld)))
        rows.append({"mode": int(idx), "lambda_2": str(lam), "w_167": w, "eps": eps,
                     "L_1": "0", "Lprime_1": str(Ld)})
rec["modes"] = rows
wild = [r for r in rows if r.get("eps") == 1]
gold = [r for r in rows if r.get("eps") == -1]
P()
P("     golden sector: %d modes, eps = -1 ; wild sector: %d modes, eps = +1" % (len(gold), len(wild)))
if wild:
    P("     wild L(1) range [%.12f, %.12f] ; closest to the chapter's 0.8826 is %.12f"
      % (min(float(r["L_1"]) for r in wild), max(float(r["L_1"]) for r in wild),
         min((abs(float(r["L_1"]) - 0.8826), float(r["L_1"])) for r in wild)[1]))

# ------------------------------------------------------------------- (5)
P()
P("(5) the golden-closure defect and det(I - B - B^2)")
T = PolynomialRing(QQ, 'T').gen()
for p in [167, 197, 263, 349]:
    Bp = BrandtModule(p).hecke_matrix(2)
    Hp = Bp.nrows()
    d = (identity_matrix(ZZ, Hp) - Bp - Bp * Bp).det()
    P("    p = %3d  det(I - B - B^2) = %-12s  factor %s" % (p, d, factor(d) if d != 0 else "0"))
    rec.setdefault("golden_defect", {})[str(p)] = int(d)
P("    Eisenstein defect 3^2 + 3 - 1 = 11 = beta_0 at every level.")
B167 = BrandtModule(167).hecke_matrix(2)
tr3 = ZZ((B167**3).trace())
p3 = tr3 - 3**3 - (-4)          # total minus Eisenstein 3^3 minus orbit-a (-1)^3 L_3 = -4
P("    orbit-b third power sum = Tr(B^3) - 3^3 - (-L_3) = %d - 27 + 4 = %d  (§13.1.30);" % (tr3, p3))
P("    a different construction from the Eisenstein golden defect 3^2 + 3 - 1 = 11.")
rec["orbit_b_p3"] = int(p3)

with open(os.path.join(OUT, "163_root_number_partition_from_brandt.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "163_root_number_partition_from_brandt.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/163_root_number_partition_from_brandt.{txt,json}")
