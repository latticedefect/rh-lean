# 105_gz_normalisation_control_37a1.sage  (2026-09-05)
# Control for the Gross-Zagier normalisation used in receipt 104 when the class number h(D) > 1.
# Sage's E.heegner_point(D).point_exact() returns the Heegner point x over the Hilbert class field H (degree 2h);
# Gross-Zagier's formula is for y_K = Tr_{H/K}(x).  Here: sum the Gal(H/K)-conjugates of x, land in E(K), and compare
#   hat h(y_K)  against  kappa * sqrt|D| L'(E,1) L(E x chi_D, 1) / (8 pi^2 * 38 * <f,f>_PARI)   (PARI values, receipt 104b)
# for kappa in {1, h, 2, 2h} and both the absolute height and the height over K.  37a1, D = -7, -11 (h = 1), -40, -47 (h = 2, 5).
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
R = RealField(100)
E = EllipticCurve("37a1")
pet = R("0.0097830038818604223756588381220015323363"); Lp = R("0.30599977383405230182048368332167647445")
LD = {-7: R("1.8530761918061046502625008009556881515"), -11: R("1.4782434172929801426972334639166539933"),
      -40: R("3.1007895516123183724629887569081474367"), -47: R("0.71514378272306424380874575875482336555")}
rec = {}
for D in (-7, -11, -40, -47):
    h = QuadraticField(D).class_number()
    P = E.heegner_point(D)
    x = P.point_exact(prec=400)
    H = x.curve().base_ring()
    degH = H.degree() if H is not QQ else 1
    print("D = %d  h = %d  point field degree = %d  x = %s" % (D, h, degH, x))
    if degH == 1:
        y = x; hy_abs = R(y.height(precision=300)); field_deg = 1
        print("   y_K = x (rational)")
    else:
        # x is returned over its field of definition F (degree h, the real model of the ring class field);
        # y_K = Tr_{F/Q}(x) lands in E(Q).  Sum the conjugates under Gal(F/Q) if F is Galois, else via the
        # embeddings of F into its Galois closure.
        F = H; EF = x.curve()
        auts = F.automorphisms()
        if len(auts) == F.degree():
            conj = [EF([s(c) for c in x]) for s in auts]
            y = sum(conj[1:], conj[0])
            ratl = all(c in QQ for c in y)
            print("   F Galois of degree %d ; y_K = Tr_{F/Q}(x) = %s ; rational: %s" % (F.degree(), y, ratl))
            if ratl:
                y = E([QQ(c) for c in y])
        else:
            G = F.galois_closure('g'); embs = F.embeddings(G); EG = E.change_ring(G)
            conj = [EG([e(c) for c in x]) for e in embs]
            y = sum(conj[1:], conj[0]); ratl = all(c in QQ for c in y)
            print("   F non-Galois degree %d, closure degree %d ; y_K = %s ; rational: %s" % (F.degree(), G.degree(), y, ratl))
            if ratl:
                y = E([QQ(c) for c in y])
        hy_abs = R(y.height(precision=300))
        gen = E.gens()[0]
        print("   height(y_K) = %.15f ; height(x) = %.15f ; y_K / generator: height ratio = %.9f (= index^2 if multiple)" % (hy_abs, R(x.height(precision=300)), hy_abs/R(gen.height(precision=300))))
    gz = sqrt(R(-D))*Lp*LD[D]/(8*R(pi)^2*38*pet)
    print("   GZ (kappa=1, index-38 Petersson) = %.15f ; ratios: abs/gz = %.9f  2abs/gz = %.9f  abs/(h gz) = %.9f  2abs/(h gz) = %.9f"
          % (gz, hy_abs/gz, 2*hy_abs/gz, hy_abs/(h*gz), 2*hy_abs/(h*gz)))
    rec[str(D)] = {"h": int(h), "abs_height_yK": str(hy_abs), "gz_kappa1": str(gz), "abs_over_gz": str(hy_abs/gz)}
with open(os.path.join(OUT, "105_gz_normalisation_control_37a1.json"), "w") as fh: json.dump(rec, fh, indent=1)
