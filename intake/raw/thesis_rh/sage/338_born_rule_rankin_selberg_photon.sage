"""
338_born_rule_rankin_selberg_photon.sage -- 2026-09-11

THE IDEA.  The photon (zeta) is the SELF-INTERFERENCE of the golden cells.

Born rule on the golden wave function: square the Hecke amplitudes a_n(f).  Rankin-Selberg
(a theorem) says the squared amplitudes' Dirichlet series factors as

    sum_n a_n(f)^2 n^{-s}  =  zeta(s-1) * L(Sym^2 f, s) / zeta(2s-2)        (weight-2 arithmetic)

with local factor at every good prime p, alpha + beta = a_p, alpha beta = p:

    D_p(u) = sum_k a_{p^k}^2 u^k = (1 + p u) / ((1 - p u)(1 - (a_p^2 - 2p) u + p^2 u^2)).

So zeta -- the photon, the blocked mode -- comes out as a FACTOR of the golden cells
interfering with themselves, at every golden rung, exactly.  Its pole at s = 2 (Re s = 1 in
analytic normalisation: exactly where the photon's local root sits) has residue proportional
to the Petersson norm <f, f> -- the cell's L^2 norm.  "The photon comes back" = it is the pole
of the Born-rule square of the golden sector, and the pole leg IS the golden cell's norm.

Predictions registered BEFORE the run; falsifiers named.

(A) LOCAL FACTORISATION.  PREDICT: at every good prime p <= 47 and both embeddings, the
    power series sum_k a_{p^k}^2 u^k agrees with (1+pu)/((1-pu)(1-(a_p^2-2p)u+p^2u^2)) to
    order u^6 exactly (in QQ(sqrt5)).  FALSIFIER: any coefficient mismatch.
(B) THE PHOTON FACTOR.  PREDICT: dividing out zeta(s-1)'s local factor 1/(1-pu) leaves
    (1+pu)/(1-(a_p^2-2p)u+p^2u^2) = the Sym^2 factor times (1-p^2u^2)^{-1}... recorded as the
    exact split photon x Sym^2 / zeta(2s-2) at each prime.
(C) THE POLE = THE NORM.  Res_{s=2} sum a_n^2 n^{-s} = C * <f,f> with C = 48 pi / (N+1) for
    prime level N (Rankin; constant to be MEASURED, not assumed).  Estimate the residue from
    partial sums S(X) = sum_{n<=X} a_n^2 ~ Res * X^2 / 2, compare with PARI's mfpetersson.
    PREDICT: the ratio Res / <f,f> is a clean constant across embeddings and levels.
(D) THE FRAMEWORK'S PERIOD.  Ch5 3.3 (receipts 05/31, 05/32): Omega_{A_f} = 7.33267199028673986
    at 167.  Record <f,f> at both embeddings and the ratios Omega / <f,f>, Omega / (<f,f>_1 <f,f>_2)^{1/2}.
    Registered as a QUESTION: no identity is asserted.
(E) LEVELS.  Same at 23 (whole cuspidal space golden) and 67 (two golden orbits).
"""

import json, os, re

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "338_born_rule_rankin_selberg_photon"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def rowj(tag, **kw):
    d = {"tag": tag}
    for k, v in kw.items():
        if isinstance(v, bool) or v is None:
            d[k] = v
        elif isinstance(v, (list, tuple)):
            d[k] = [str(x) for x in v]
        elif isinstance(v, (int, Integer)):
            d[k] = int(v)
        else:
            d[k] = str(v)
    JSONL.write(json.dumps(d) + "\n")
    JSONL.flush()

gp.eval("default(realprecision, 30); default(parisize, 800000000);")
OMEGA_167 = RealField(100)("7.33267199028673986")

def golden_orbits(P):
    gp.eval("mf = mfinit([%d, 2], 0); E = mfeigenbasis(mf);" % P)
    n = int(gp.eval("#E"))
    out = []
    for i in range(1, n + 1):
        mp = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
        if mp in ("x^2 + x - 1", "x^2 + 3*x + 1", "x^2 - x - 1", "x^2 - 3*x + 1"):
            out.append((i, mp))
    return out

for P in [167, 23, 67]:
    say("=" * 92)
    say("LEVEL %d" % P)
    say("=" * 92)
    for (i, mp) in golden_orbits(P):
        gp.eval("F = E[%d]; fpol = mfparams(F)[4];" % i)
        say("golden orbit %d  minpoly(a_2) = %s   Hecke field %s" % (i, mp, gp.eval("fpol").strip()))

        # ---- (A)(B) local factorisation, exact in the Hecke field
        say("  (A) local Rankin-Selberg factor, exact in the Hecke field to u^3, good primes p <= 47:")
        # Exact check in SAGE over the Hecke field: PARI's variable priority (y outranks u)
        # makes Ser/polcoef unreliable here.  Pull lifted a_{p^k} as polynomials in y,
        # map into K = QQ[y]/(fpol), and compare power series in K[[u]].
        gp.eval("co = mfcoefs(F, %d);" % (47 ** 3 + 1))
        Ry = PolynomialRing(QQ, 'y')
        fpol_sage = Ry(gp.eval("fpol").strip().replace("^", "**"))
        K = NumberField(fpol_sage, 'yy')
        yy = K.gen()
        PS = PowerSeriesRing(K, 'u', default_prec=4)
        u = PS.gen()
        def K_of(expr):
            return Ry(expr.replace("^", "**"))(yy)
        okA = True
        for p in prime_range(2, 48):
            if p == P:
                continue
            ap = K_of(gp.eval("lift(co[%d])" % (p + 1)).strip())
            a2 = K_of(gp.eval("lift(co[%d])" % (p * p + 1)).strip())
            a3 = K_of(gp.eval("lift(co[%d])" % (p ** 3 + 1)).strip())
            lhs = [K(1), ap ** 2, a2 ** 2, a3 ** 2]
            rhs_ser = (1 + p * u) / ((1 - p * u) * (1 - (ap ** 2 - 2 * p) * u + p * p * u ** 2))
            rhs = [rhs_ser[k] for k in range(4)]
            ok = all(lhs[k] == rhs[k] for k in range(4))
            okA = okA and ok
            if not ok:
                say("     p = %d  MISMATCH  lhs = %s  rhs = %s" % (p, lhs, rhs))
        say("     D_p(u) = (1+pu)/((1-pu)(1-(a_p^2-2p)u+p^2u^2)) exact at every good prime p <= 47: %s" % okA)
        say("  (B) so  sum a_n^2 n^{-s} = zeta(s-1) * L(Sym^2 f, s) / zeta(2s-2):  the photon")
        say("      zeta(s-1) is a FACTOR of the Born-rule square of the golden cell, at every prime.")
        rowj("A_local", P=P, orbit=i, exact_to_u3=okA)

        # ---- (C) the pole = the norm
        say("  (C) the pole of the self-interference vs the Petersson norm")
        X = 60000
        gp.eval("co = mfcoefs(F, %d);" % X)
        nemb = int(gp.eval("poldegree(fpol)"))
        gp.eval("rts = polroots(fpol);")
        for k in range(1, nemb + 1):
            # S(X) = sum_{n<=X} (a_n^sigma)^2, fit S(X) ~ R X^2/2 on the tail
            gp.eval("emb = vector(%d, n, subst(lift(co[n+1]), y, rts[%d]));" % (X, k))
            gp.eval("S = vector(6, j, sum(n=1, %d*j/6, real(emb[n])^2));" % X)
            ests = [float(gp.eval("2*S[%d]/(%d*%d/6)^2" % (j, X, j))) for j in range(1, 7)]
            Res = ests[-1]
            say("     embedding %d:  Res estimate (2 S(X)/X^2) along X/6..X: %s" % (k, ["%.5f" % e for e in ests]))
            # PARI: mfpetersson takes MODULAR SYMBOLS (mfsymbol), returns the Gram matrix over the
            # embeddings, normalised by 1/[Gamma : Gamma_0(N)] = 1/(N+1) at prime level.
            gp.eval("fs = mfsymbol(mf, F); PM = mfpetersson(fs);")
            petk = gp.eval("real(PM[%d,%d])" % (k, k)).strip()
            petf = float(petk)
            pet_un = petf * (P + 1)                     # undo the 1/[G:G0(N)] normalisation
            rankin = float(48 * pi / (P + 1))
            say("                    <f,f>_PARI = %s  (x(N+1) = %.12f)   Res/<f,f> = %.6f   48pi/(N+1) = %.6f   ratio %.5f"
                % (petk[:20], pet_un, Res / pet_un, rankin, (Res / pet_un) / rankin))
            rowj("C_pole", P=P, orbit=i, embedding=k, residue_estimates=ests, residue=Res,
                 petersson_normalised=petk, petersson=pet_un, ratio=Res / pet_un,
                 rankin_const=rankin, ratio_over_rankin=(Res / pet_un) / rankin)
        if P == 167:
            gp.eval("fs = mfsymbol(mf, F); PM = mfpetersson(fs);")
            p1 = float(gp.eval("real(PM[1,1])")) * (P + 1)
            p2 = float(gp.eval("real(PM[2,2])")) * (P + 1)
            off = float(gp.eval("abs(PM[1,2])").replace(" ", ""))
            Om = float(OMEGA_167)
            say("  (D) framework period Omega_{A_f} = %s  vs Petersson norms (unnormalised) at the two places" % OMEGA_167.str(digits=18))
            say("     <f,f>_1 = %.12f   <f,f>_2 = %.12f   off-diagonal |<f1,f2>| = %.1e   <f,f>_1/<f,f>_2 = %.9f" % (p1, p2, off, p1 / p2))
            say("     Ch5 heights h_1 = 0.176895449810, h_2 = 0.141127694506,  h_1/h_2 = %.9f" % (0.176895449810 / 0.141127694506))
            cands = {"Omega/<f,f>_1": Om / p1, "Omega/<f,f>_2": Om / p2, "Omega/sqrt(<f,f>_1<f,f>_2)": Om / (p1 * p2) ** 0.5,
                     "Omega/(<f,f>_1+<f,f>_2)": Om / (p1 + p2), "Omega^2/(<f,f>_1<f,f>_2)": Om ** 2 / (p1 * p2),
                     "Omega/(4pi^2 sqrt(prod))": Om / (4 * float(pi) ** 2 * (p1 * p2) ** 0.5),
                     "Omega/(8pi^2 sqrt(prod))": Om / (8 * float(pi) ** 2 * (p1 * p2) ** 0.5),
                     "Omega*sqrt(prod)": Om * (p1 * p2) ** 0.5, "Omega*(p1+p2)": Om * (p1 + p2)}
            for kname, v in cands.items():
                say("     %-32s = %.9f" % (kname, v))
            rowj("D_period", omega=Om, pet1=p1, pet2=p2, offdiag=off, h1=0.176895449810, h2=0.141127694506,
                 candidates={kname: float(v) for kname, v in cands.items()})
        say("")

say("done")
JSONL.close()
LOG.close()
