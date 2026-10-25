# 109_all_heegner_points_one_point_up_to_units.sage  (2026-09-05)
# Receipt 104 extended to every fundamental Heegner discriminant -200 < D < 0 at level 167 (PARI raw: _out/109_gp_raw.txt
# from 109a; normalisation of receipts 104/105).  For each D with L(f^sigma x chi_D, 1) != 0 at both places:
#   h_sigma(y_K_D) = sqrt|D| L'(f^sigma,1) L(f^sigma x chi_D,1) / (8 pi^2 * 168 * <f^sigma,f^sigma>_PARI),
#   x_D = sqrt(h_1(D)/h_1(-20)), y_D = sqrt(h_2(D)/h_2(-20)); then y_K_D = c_D . y_K_{-20} with |sigma_1(c_D)| = x_D,
#   |sigma_2(c_D)| = y_D, so x_D y_D = |N(c_D)| and c_D is searched in Z[phi] (mod sign).  D with L(f x chi_D,1) = 0 give
#   torsion Heegner points and are listed.  Question: is every non-torsion Heegner point a unit multiple of one point?
import json, os, re
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
R = RealField(120); K.<r5> = QuadraticField(5); phi = (1 + r5)/2; sig = K.hom([-r5])
raw = open(os.path.join(OUT, "109_gp_raw.txt")).read()
pet = [R(x) for x in re.findall(r"\[([0-9.E-]+), [^;]*; [^,]*, ([0-9.E-]+)\]", raw)[0]]
Ds = [int(x) for x in re.search(r"Heegner D \(fundamental, 167 split\): \[([^\]]*)\]", raw).group(1).split(",")]
emb = re.split(r"--- embedding \d", raw)[1:]
assert len(emb) == 2, "raw incomplete: %d embeddings" % len(emb)
Lp, LD = [], []
for e in emb:
    Lp.append(R(re.search(r"L'\(1\) = ([0-9.E-]+)", e).group(1)))
    LD.append({int(D): R(v.replace(" ", "")) for D, v in re.findall(r"D = (-\d+)\s+h = \d+\s+L\(f x chi_D, 1\) = (-?[0-9.]+(?: E-?\d+)?)", e)})
hcl = {int(D): int(h) for D, h in re.findall(r"D = (-\d+)\s+h = (\d+)", emb[0])}
print("Heegner discriminants:", len(Ds), " L'(1) =", [x.n(20) for x in Lp], " pet =", [x.n(20) for x in pet])
H = {}
torsion = []
missing = [D for D in Ds if D not in LD[0] or D not in LD[1]]
print("D missing at one place (PARI run ended early):", missing)
for D in Ds:
    if D in missing: continue
    if min(abs(LD[0][D]), abs(LD[1][D])) < R(1e-20):
        torsion.append(D); continue
    H[D] = [sqrt(R(-D))*Lp[j]*LD[j][D]/(8*R(pi)^2*168*pet[j]) for j in (0, 1)]
print("torsion Heegner points (L(f x chi_D,1) = 0 at a place):", torsion, " -> h(D) =", [hcl[D] for D in torsion])
ref = -20
rows = []
print("\n  D    h(D) |   h_1(D)      h_2(D)   |  x = sqrt(h1/h1(-20))  y = sqrt(h2/h2(-20))  |  x*y = |N(c)|  | c_D (mod sign, units factored)")
for D in sorted(H, reverse=True):
    x = sqrt(H[D][0]/H[ref][0]); y = sqrt(H[D][1]/H[ref][1]); xy = x*y
    # search c = m + n phi with |sigma1(c)| ~ x, |sigma2(c)| ~ y (sigma1: phi -> -1/phi place ordering as in 104: place 1 has a_2 = -phi)
    best = None
    for m in range(-60, 61):
        for n in range(-60, 61):
            c = m + n*phi
            if c == 0: continue
            s1, s2 = abs(R(sig(c))), abs(R(c))     # place 1 = the -phi place = sig; place 2 = phi
            err = abs(log(s1/x)) + abs(log(s2/y))
            if best is None or err < best[0]: best = (err, m, n, c)
    nc = QQ(xy.n(50).nearby_rational(max_error=R(1e-9))) if abs(xy - round(xy)) < 1e-9 or True else None
    rows.append((D, hcl[D], H[D][0], H[D][1], x, y, xy, best))
    print("%-5d %3d | %.9f  %.9f | %12.9f  %12.9f | %12.9f | c = %d + %d phi  (N = %d, fit err %.1e)" % (D, hcl[D], H[D][0], H[D][1], x, y, xy, best[1], best[2], int((best[3]*sig(best[3]))), best[0]))
units = [r for r in rows if abs(r[6] - 1) < 1e-8]
print("\nnon-torsion Heegner points:", len(rows), "; unit multiples of the D=-20 point:", len(units), "; others (|N(c)| > 1):", [(r[0], round(float(r[6]), 6)) for r in rows if abs(r[6]-1) >= 1e-8])
print("rung offsets k with c = +-phi^k for the unit cases:", sorted({(r[0], round(float(log(r[5]/r[4])/(2*log(R(phi)))), 6)) for r in units}))
rec = {"Ds": Ds, "torsion": torsion, "rows": [(r[0], r[1], str(r[2]), str(r[3]), str(r[4]), str(r[5]), str(r[6]), r[7][1], r[7][2], str(r[7][0])) for r in rows]}
with open(os.path.join(OUT, "109_all_heegner_points_one_point_up_to_units.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
