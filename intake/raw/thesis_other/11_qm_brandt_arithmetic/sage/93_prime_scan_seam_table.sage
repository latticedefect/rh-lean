"""
93 -- Every prime level p < 400: the seam invariants in one table, and the weight-k face.
Columns: p, p mod 12, nu2, nu3, genus g, H(p), h(-p), tr U_p (= # F_p-rational supersingular j
= N+ - N-), N- (root-number-odd dim at weight 2 = g(X_0^+(p))), Ogg (N- = 0), golden factor
T^2+T-1 | charpoly B_2(p), CM cells present among D = -3,-4,-7,-8, inert in Q(sqrt5)/Q(zeta3)/Q(i)/
Q(zeta5). Weights k = 2, 4, 6: dim S_k, Atkin-Lehner split (#w=+1, #w=-1), and the discriminants
of the quadratic Hecke fields of T_2 (golden = disc 5). dim S_k has no elliptic correction iff
nu2 = nu3 = 0: the weight-k face of Condition 1. Data only. 2026-09-04.
"""
import json, os, time, csv
rows = []
Rx.<x> = PolynomialRing(QQ)
golden = x^2 + x - 1
fields = {"s5": QuadraticField(5), "z3": CyclotomicField(3), "i": CyclotomicField(4), "z5": CyclotomicField(5)}
def inert(K, p): return len(K.ideal(p).factor()) == 1
def quad_discs(poly):
    ds = []
    for f, m in poly.factor():
        if f.degree() == 2:
            d = f.discriminant(); ds.append(int(d.squarefree_part()))
    return sorted(set(ds))
t0 = time.time()
for p in prime_range(5, 400):
    G = Gamma0(p); g = G.genus(); nu2, nu3 = G.nu2(), G.nu3()
    Bm = BrandtModule(p); H = Bm.dimension(); B = Bm.hecke_matrix(2); U = Bm.hecke_matrix(p)
    trU = int(U.trace()); Nm = (H - trU)//2; Np = H - Nm
    cp = B.charpoly(); has_golden = (cp % golden) == 0
    F = GF(p)
    cm = {D: bool(EllipticCurve(F, j=F(j)).is_supersingular()) for D, j in [(-3,0),(-4,1728),(-7,-3375),(-8,8000)]}
    hm = QuadraticField(-p).class_number()
    row = dict(p=int(p), mod12=int(p%12), nu2=int(nu2), nu3=int(nu3), g=int(g), H=int(H), h_minus_p=int(hm),
               trU=trU, Nplus=int(Np), Nminus=int(Nm), Ogg=bool(Nm == 0), golden=bool(has_golden),
               cm3=cm[-3], cm4=cm[-4], cm7=cm[-7], cm8=cm[-8],
               in_s5=inert(fields["s5"], p), in_z3=inert(fields["z3"], p), in_i=inert(fields["i"], p), in_z5=inert(fields["z5"], p))
    # weights
    for k in (2, 4, 6):
        try:
            M = ModularSymbols(G, k, sign=1).cuspidal_subspace()
            dimk = M.dimension()
            W = M.atkin_lehner_operator(p)
            c = p^(k//2 - 1)   # Atkin-Lehner on weight-k modular symbols has eigenvalues +-p^(k/2-1)
            wplus = (W - c).kernel().dimension(); wminus = (W + c).kernel().dimension()
            assert wplus + wminus == dimk, (p, k, wplus, wminus, dimk)
            hp = M.hecke_polynomial(2)
            qd = quad_discs(hp)
            row["dimS%d" % k] = int(dimk); row["w+_%d" % k] = int(wplus); row["w-_%d" % k] = int(wminus)
            row["quad_discs_%d" % k] = qd; row["golden_%d" % k] = (5 in qd)
        except Exception as e:
            row["dimS%d" % k] = None; row["err_%d" % k] = str(e)[:60]
    # dimension formula without elliptic terms, for k=4,6 (k>=4): (k-1)(g-1) + (k/2-1)*2 ; with: + floor(k/4) nu2 + floor(k/3) nu3
    for k in (4, 6):
        row["dimS%d_noell" % k] = int((k-1)*(g-1) + (k//2 - 1)*2)
        row["dimS%d_formula" % k] = int((k-1)*(g-1) + (k//4)*nu2 + (k//3)*nu3 + (k//2 - 1)*2)
    rows.append(row)
    print("p=%3d g=%2d H=%2d trU=%2d N-=%2d golden=%s Ogg=%s | dimS4=%s (formula %s) dimS6=%s (formula %s) | quad discs k=2 %s k=4 %s k=6 %s  [%.0fs]" % (
        p, g, H, trU, Nm, has_golden, Nm == 0, row.get("dimS4"), row["dimS4_formula"], row.get("dimS6"), row["dimS6_formula"],
        row.get("quad_discs_2"), row.get("quad_discs_4"), row.get("quad_discs_6"), time.time()-t0), flush=True)
    os.makedirs("_out", exist_ok=True)
    json.dump(rows, open("_out/93_prime_scan_seam_table.json", "w"), indent=1, default=str)
# markdown table
cols = ["p","mod12","nu2","nu3","g","H","h_minus_p","trU","Nplus","Nminus","Ogg","golden","cm3","cm4","cm7","cm8","in_s5","in_z3","in_i","in_z5",
        "dimS2","w+_2","w-_2","quad_discs_2","dimS4","dimS4_formula","w+_4","w-_4","quad_discs_4","golden_4","dimS6","dimS6_formula","w+_6","w-_6","quad_discs_6","golden_6"]
with open("_out/93_prime_scan_seam_table.md", "w") as f:
    f.write("| " + " | ".join(cols) + " |\n|" + "---|"*len(cols) + "\n")
    for r in rows:
        f.write("| " + " | ".join(str(r.get(c, "")) for c in cols) + " |\n")
with open("_out/93_prime_scan_seam_table.csv", "w") as f:
    w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore"); w.writeheader()
    for r in rows: w.writerow({c: r.get(c, "") for c in cols})
print("done")
