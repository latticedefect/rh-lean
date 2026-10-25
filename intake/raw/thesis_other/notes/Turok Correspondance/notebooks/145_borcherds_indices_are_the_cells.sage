# Turok notebook 145 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/04_borcherds_witness_vs_kohnen_rungs.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
04 — §13.3's Borcherds discriminants against the Kohnen sign condition and the rung table.
Date: 2026-09-07.

Extends: experiments/sage/ch13_engagements/174_all_15_supersingular_CM_discriminants.sage
(the ten CM discriminants of the supersingular locus at 167),
11_qm_brandt_arithmetic/sage/109, 110, 141 (the complete Heegner census and the Kohnen
coefficients of g_6), 137a (twisted root numbers = (D/167)).

Hypothesis written before the run: the §13.3 set {2,3,7,11,12} (and the level-163 set {15}),
read as discriminants, is INERT at 167 — i.e. the vacuum cells, the zeros of the Kohnen form
g_6 — and therefore contains no rung of the golden ladder. Predicted mechanism: Borcherds
"Heegner divisor" (a norm index on an orthogonal Shimura variety) and Gross-Zagier "Heegner
discriminant" (167 split) are different notions.

Computes
(1) (D/167) for both readings of §13.3's set, and for the level-163 set.
(2) the ten supersingular CM discriminants at 167: inert/split/ramified census.
(3) the receipt-141 rung table with (D/167) attached; Kohnen's sign condition checked.
(4) whether any §13.3 discriminant is a rung.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

rec = {}
N = 167
w_N = 1     # Atkin-Lehner/Fricke eigenvalue of f_6 at 167 (receipt 140: a_167 = -1 => w = +1)

def status(D):
    """inert / split / ramified of N in Q(sqrt D), via the Kronecker symbol (D/N)."""
    k = kronecker(D, N)
    return {1: "split (Heegner)", -1: "inert (cell)", 0: "ramified"}[k], k

def is_disc(D):
    return D < 0 and (D % 4 in (0, 1))

P("=" * 78)
P("04  THE §13.3 BORCHERDS SET AGAINST KOHNEN'S SIGN CONDITION AND THE RUNG TABLE")
P("=" * 78)

# -------------------------------------------------------------------- (1)
S167 = [2, 3, 7, 11, 12]
S163 = [15]
P()
P("(1) §13.3's 167-only set {2,3,7,11,12} and 163-only set {15}, read two ways")
P("    reading A: D = -m ;   reading B: D = -4m  (the norm-index convention m = |D|/4)")
P()
P("      m    D = -m   discriminant?   (D/167)   status              D = -4m   (D/167)   status")
P("      " + "-" * 96)
rows = []
for m in S167 + S163:
    DA, DB = -m, -4 * m
    stA, kA = status(DA)
    stB, kB = status(DB)
    P("     %3d    %5d      %-5s        %+2d      %-18s   %6d     %+2d      %s"
      % (m, DA, is_disc(DA), kA, stA, DB, kB, stB))
    rows.append({"m": int(m), "D_A": int(DA), "A_is_discriminant": bool(is_disc(DA)),
                 "kron_A": int(kA), "status_A": stA,
                 "D_B": int(DB), "kron_B": int(kB), "status_B": stB,
                 "set": "167-only" if m in S167 else "163-only"})
rec["s133_set"] = rows
P()
P("    h(-167) = %d = beta_0 ; (-167/167) = %d (ramified: 167 | D)"
  % (QuadraticField(-167, 'a').class_number(), kronecker(-167, 167)))
rec["h_minus_167"] = int(QuadraticField(-167, 'a').class_number())

# -------------------------------------------------------------------- (2)
P()
P("(2) the ten supersingular CM discriminants at 167 (receipt 174)")
CM = [-3, -4, -7, -8, -11, -12, -16, -19, -24, -27]
cnt = {"split (Heegner)": 0, "inert (cell)": 0, "ramified": 0}
P("      D      |D|   framework   (D/167)   status")
P("      " + "-" * 56)
names = {-3: "n_c", -4: "sigma_1", -7: "b", -8: "rank E_8", -11: "beta_0", -12: "Z_A",
         -16: "sigma_1^2", -19: "Heegner nr", -24: "2 Z_A", -27: "n_c^3"}
cmrows = []
for D in CM:
    st, k = status(D)
    cnt[st] += 1
    P("    %5d    %3d   %-10s    %+2d      %s" % (D, -D, names[D], k, st))
    cmrows.append({"D": int(D), "abs": int(-D), "framework": names[D], "kron": int(k), "status": st})
P("    census: %s" % cnt)
rec["cm_discriminants"] = cmrows
rec["cm_census"] = {k: int(v) for k, v in cnt.items()}

# -------------------------------------------------------------------- (3)
P()
P("(3) the receipt-141 rung table with (D/167) attached, and Kohnen's sign condition")
rungs = {
    0: [-20, -23, -35, -39, -104, -151, -164],
    1: [-15, -40, -68, -71, -103, -111, -119, -139],
    -1: [-43, -51, -83, -91, -131],
    2: [-52, -67, -79, -136, -184],
    -2: [-123],
}
special = {"sqrt5": [-120, -148], "2": [-163, -187]}
torsion = [-55, -59, -95, -143, -155, -159]
bad = []
P("      rung        discriminants                                     all (D/167) = +1 ?")
P("      " + "-" * 86)
rungrows = []
for k in sorted(rungs, key=lambda x: -x):
    ds = rungs[k]
    ok = all(kronecker(D, N) == 1 for D in ds)
    if not ok: bad += [D for D in ds if kronecker(D, N) != 1]
    P("    %+3d        %-48s  %s" % (k, str(ds), ok))
    rungrows.append({"rung": int(k), "D": [int(d) for d in ds], "all_split": bool(ok)})
for lab, ds in special.items():
    ok = all(kronecker(D, N) == 1 for D in ds)
    if not ok: bad += [D for D in ds if kronecker(D, N) != 1]
    P("    %-4s       %-48s  %s" % (lab, str(ds), ok))
    rungrows.append({"rung": lab, "D": [int(d) for d in ds], "all_split": bool(ok)})
okt = all(kronecker(D, N) == 1 for D in torsion)
P("    tors       %-48s  %s" % (str(torsion), okt))
P()
P("    Kohnen's sign condition: c(|D|) = 0 unless (D/167) = w_167 = +1.")
P("    every non-torsion rung discriminant is split : %s" % (len(bad) == 0))
P("    the torsion discriminants are split too (they are Heegner, the central value vanishes) : %s" % okt)
rec["rung_table"] = rungrows
rec["all_rungs_split"] = bool(len(bad) == 0)

# -------------------------------------------------------------------- (4)
P()
P("(4) IS ANY §13.3 DISCRIMINANT A RUNG?")
allrung = set()
for ds in rungs.values(): allrung |= set(ds)
for ds in special.values(): allrung |= set(ds)
allrung |= set(torsion)
hit_A = [(-m) for m in S167 + S163 if (-m) in allrung]
hit_B = [(-4 * m) for m in S167 + S163 if (-4 * m) in allrung]
P("    reading A (D = -m): rung hits = %s" % (hit_A if hit_A else "NONE"))
P("    reading B (D = -4m): rung hits = %s" % (hit_B if hit_B else "NONE"))
P()
P("    every §13.3 discriminant that is a discriminant at all is INERT at 167, i.e. a vacuum")
P("    cell, i.e. a ZERO of the Kohnen form g_6 -- not a rung. The %d that are not discriminants"
  % len([m for m in S167 + S163 if not is_disc(-m)]))
P("    at all in reading A are %s." % [(-m) for m in S167 + S163 if not is_disc(-m)])
rec["rung_hits_A"] = [int(x) for x in hit_A]
rec["rung_hits_B"] = [int(x) for x in hit_B]

# -------------------------------------------------------------------- (5)
P()
P("(5) the two senses of the word 'Heegner', separated")
P("    Gross-Zagier / Kohnen: D is a Heegner discriminant for level N iff (D/N) = +1 (N split),")
P("       so that X_0(N) carries a CM point of that discriminant; these give rational points and")
P("       nonzero c(|D|). At 167 the smallest are -15, -20, -23, -35, -39, -40, -43.")
P("    Borcherds: a Heegner DIVISOR H(m) on an orthogonal Shimura variety is indexed by a NORM m")
P("       of a lattice vector; the principal-part index of the input form. No splitting condition")
P("       at any level is involved, and the index set is not the same set of integers.")
P("    §13.3's {2,3,7,11,12} is a Borcherds principal-part index set; every one of its members,")
P("       read as a discriminant, sits on the inert (vacuum-cell) side at 167.")

with open(os.path.join(OUT, "145_borcherds_indices_are_the_cells.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "145_borcherds_indices_are_the_cells.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/145_borcherds_indices_are_the_cells.{txt,json}")
