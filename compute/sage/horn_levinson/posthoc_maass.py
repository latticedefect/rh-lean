"""horn_levinson post hoc (NOT registered; written after the run).  Usage: sage -python posthoc_maass.py <horn_dissolve_receipt> <out_receipt> > <out_receipt>/posthoc.md
The registered run found an extra N-sector state near r = 24.12 at every n, following the cusp-form shift law.  This script
(1) fits r(n) = r_inf + a/n^2 to that state, (2) lists the Hejhal candidates near 24.11 in the horn_dissolve data (rejected there by
the three-set consensus), and (3) recomputes horn_dissolve's S_inf means and RMS D_n with the even form r = 24.11235272980497 added
(the value two of the three Hejhal parameter sets found).  Smooth laws as in horn_levinson.py / analyze.py."""
import sys, os, json, glob, math
import numpy as np
from scipy.integrate import cumulative_simpson
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "horn_dissolve"))
from smooth import K_n, PI

SRC, OUT = sys.argv[1], sys.argv[2]
R_EXTRA = 24.11235272980497
h = 0.002
rf = np.arange(0.0, 31.0 + h / 2, h)
T = np.load(f"{SRC}/data/smooth_tables.npz")
reP1, cdir = T["reP1"][:len(rf)], T["cdir"][:len(rf)].copy(); cdir[0] = cdir[1]
cum = lambda f: cumulative_simpson(f, dx=h, initial=0.0)
Winf = 2 * cum(K_n(None, rf)); Mfun = 2 * cum(cdir); P1int = cum(reP1) / PI
Par = lambda c0: -(rf / PI) * math.log(2) - P1int + c0
Rg = np.arange(0.0, 30.0 + 1e-9, 0.01); ig = np.round(Rg / h).astype(int)
step = lambda pts, R: np.searchsorted(np.sort(np.asarray(pts, float)), R + 1e-12, side="right")

lev = json.load(open(f"{OUT}/levinson.json"))["per_n"]
eig = json.load(open(f"{SRC}/eigenvalues.json"))
maass = json.load(open(f"{SRC}/maass_psl2z.json"))

print("# horn_levinson post hoc: the even Maass form near r = 24.112 (NOT registered; written after the run)\n")
print("## (1) The extra N-sector state near 24.12 (last box state below 24.3 at each n), fit r(n) = r_inf + a/n^2\n")
pts = {}
for n in (96, 128, 192, 256):
    rk = [x for x in lev[str(n)]["rk"] if 24.05 < x < 24.3]
    pts[n] = max(rk)  # the state that does not follow F_0 (the upper of the two near 24.1-24.3 at n = 96, 128, 192, 256)
    print(f"- n={n}: {pts[n]:.6f}")
for a_, b_ in ((192, 256), (128, 256), (96, 256)):
    a = (pts[a_] - pts[b_]) / (1 / a_ ** 2 - 1 / b_ ** 2)
    rinf = pts[b_] - a / b_ ** 2
    print(f"- fit from n = {a_}, {b_}: r_inf = {rinf:.5f}, a = {a:.1f}, a / r_inf^2 = {a / rinf ** 2:.3f} (horn_dissolve E2b: 1.2-1.6 near r = 24)")

print("\n## (2) Hejhal candidates in 23.9 < r < 24.3 in the horn_dissolve data files (r, residual, third column as stored)\n")
for f in sorted(glob.glob(f"{SRC}/data/hej_*.json")):
    d = json.load(open(f)); res = d.get("res", d)
    for par in ("even", "odd"):
        for x in res.get(par, []):
            if isinstance(x, (list, tuple)) and 23.9 < x[0] < 24.3:
                print(f"- {os.path.basename(f)} {par}: {x}")
print(f"- in maass_psl2z.json (the consensus list used by horn_dissolve): even {[x for x in maass['even'] if 23.9 < x < 24.3]}, odd {[x for x in maass['odd'] if 23.9 < x < 24.3]}")

print("\n## (3) horn_dissolve's PSL2(Z) side with the even form r = 24.11235 added\n")
for label, extra in (("as in horn_dissolve", []), ("with 24.11235 added", [R_EXTRA])):
    allm = sorted(maass["even"] + maass["odd"] + extra)
    Nd = 1 + step(allm, Rg)
    print(f"### {label}\n")
    for c0 in (0.5, 0.25):
        S = Nd - (Winf - Mfun + Par(c0))[ig]
        cells = []
        for lo, hi in ((2, 30), (6, 24), (6, 30), (24.2, 30)):
            sel = (Rg >= lo) & (Rg <= hi)
            cells.append(f"[{lo},{hi}] mean {S[sel].mean():+.3f}")
        print(f"- S_inf, c0 = {c0}: " + "; ".join(cells))
    rows = []
    for n in (24, 64, 96, 128, 192, 256):
        d = eig[str(n)]
        Nn = len(d["lam_small"]) + step(d["N"] + d["D"], Rg)
        W = 2 * cum(K_n(n, rf))
        Dn = Nn - Nd - ((W - Winf) + Mfun - Par(0.5))[ig]
        r24 = np.sqrt(np.mean(Dn[(Rg >= 6) & (Rg <= 24)] ** 2)); r30 = np.sqrt(np.mean(Dn[(Rg >= 6) & (Rg <= 30)] ** 2))
        rows.append(f"n={n}: RMS D_n [6,24] {r24:.3f}, [6,30] {r30:.3f}")
    print("- " + "; ".join(rows) + "\n")
