"""
332_golden_newform_lfunction.sage -- 2026-09-11

Does the golden Lucas term of receipt 331 have a counterpart on the actual L-function
side?  By Jacquet-Langlands / Eichler, the Brandt matrix B_2(p) has the same eigenvalues
as T_2 on weight-2 newforms of level p.  So the golden sector at a super golden level
must BE a Galois orbit of newforms with Hecke field QQ(sqrt 5) and a_2 in {-phi, 1/phi}
or {-phi^2, -phi^-2}, and its Lucas term is tr(a_2^d) over that orbit.

Predictions registered BEFORE the run; falsifiers named.

(A) PREDICT: at each super golden level there is exactly one Galois orbit of weight-2
    newforms with Hecke field QQ(sqrt 5) (per golden factor), and its a_2 matches the
    Brandt golden eigenvalue: -phi (107, 167, 191, 251 x2) or -phi^2 (67, 73, 103).
    FALSIFIER: no such orbit, or a different a_2.

(B) PREDICT: its Atkin-Lehner eigenvalue at p is -1 (Fricke-odd), matching receipt 330;
    hence root number epsilon = -w_p = +1, an EVEN functional equation.
    FALSIFIER: w_p = +1 for a golden orbit that Brandt says is odd.

(C) PREDICT: sum over the two embeddings of a_2^d equals (-1)^d L_d (or (-1)^d L_2d):
    the Lucas term is the Galois trace of the 2-adic Hecke eigenvalue.  Exact.

(D) THE ZETA LINE.  For the golden newform at 167 (both embeddings): count zeros of
    L(f,s) in the box 1/2 <= Re s <= 3/2, 0 < Im s <= T by the argument principle, and
    compare with the number PARI's lfunzeros finds ON the line Re s = 1.
    PREDICT: equal -- every zero in the box is on the line (GRH on the window).
    FALSIFIER: box count > on-line count.

(E) Record a_p for p <= 47: the whole golden Euler product lives in QQ(sqrt 5).
"""

import json, os, re

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "332_golden_newform_lfunction"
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
            try:
                d[k] = float(v)
            except Exception:
                d[k] = str(v)
    JSONL.write(json.dumps(d) + "\n")
    JSONL.flush()

gp.eval("default(realprecision, 38)")
gp.eval("default(parisize, 256000000)")

SUPER = {67: "phi2", 73: "phi2", 103: "phi2", 107: "phi", 167: "phi", 191: "phi", 251: "phi"}
PHI_POLYS = {"phi": "y^2 + y - 1", "phi2": "y^2 + 3*y + 1"}   # roots -phi,1/phi ; -phi^2,-phi^-2

def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a

say("=" * 78)
say("(A)(B)(C) GOLDEN NEWFORM ORBITS AT THE SUPER GOLDEN LEVELS")
say("=" * 78)
say("%-5s %6s %-14s %-18s %6s %8s %10s"
    % ("p", "#orbs", "golden orbit", "a_2 (in field)", "w_p", "eps", "Lucas ok"))

GOLD_ORBITS = {}
TYPES = {"x^2 + x - 1": ("-phi", 1, -1), "x^2 + 3*x + 1": ("-phi^2", 2, -1),
         "x^2 - x - 1": ("+phi", 1, +1), "x^2 - 3*x + 1": ("+phi^2", 2, +1)}
# minpoly -> (label, k so that trace of a_2^d = sgn^d * L_{k d}, sgn)
for p in sorted(SUPER):
    gp.eval("mf = mfinit([%d, 2], 0);" % p)
    gp.eval("E = mfeigenbasis(mf);")
    norb = int(gp.eval("#E"))
    al_all = gp.eval("mfatkineigenvalues(mf, %d)" % p).strip()
    say("")
    say("p = %d : %d newform orbits   Atkin-Lehner at p by orbit: %s" % (p, norb, al_all))
    for i in range(1, norb + 1):
        deg = int(gp.eval("poldegree(mfparams(E[%d])[4])" % i))
        if deg != 2:
            continue
        fpol = gp.eval("mfparams(E[%d])[4]" % i).strip()
        a2l = gp.eval("lift(mfcoefs(E[%d], 2)[3])" % i).strip()
        mpol = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
        if mpol not in TYPES:
            continue
        label, kk, sgn = TYPES[mpol]
        vals = gp.eval("vector(2, k, subst(%s, y, polroots(%s)[k]))" % (a2l, fpol)).strip()
        ok = True
        for d in range(1, 11):
            tr = int(gp.eval("round(real(sum(k=1,2, subst(%s, y, polroots(%s)[k])^%d)))" % (a2l, fpol, d)))
            want = (sgn ** d) * lucas(kk * d)
            if tr != want:
                ok = False
        wp = re.sub(r"[\[\]\s]", "", gp.eval("mfatkineigenvalues(mf, %d)[%d]" % (p, i)).strip())
        eps = "-1" if wp.split(",")[0] == "1" else "+1"
        say("   orbit %d: a_2 = %s ~ %s   = %s   w_p = %s  => eps = -w_p = %s   trace a_2^d = %s^d L_%dd exact d<=10: %s"
            % (i, a2l, [round(float(v.split("+")[0].strip()), 6) for v in vals.strip("[]").split(",")],
               label, wp, eps, "(-1)" if sgn < 0 else "(+1)", kk, ok))
        rowj("A_orbit", p=p, orbit=i, field=fpol, a2=a2l, a2_embeddings=vals, minpoly=mpol,
             label=label, w_p=wp, root_number=eps, lucas_k=kk, lucas_sign=sgn, lucas_exact=ok)
        GOLD_ORBITS.setdefault(p, []).append((i, fpol, a2l, wp, label))

say("")
say("Brandt (receipt 330) said: -phi^2 factors Fricke-ODD everywhere; -phi factor odd at")
say("107/167/191/251/383, even at 23/199; +phi factor even.  Compare signs above.")

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) THE ZETA LINE: golden newform L-function at 167")
say("=" * 78)
p = 167
i, fpol, a2, wp, label = GOLD_ORBITS[p][0]
gp.eval("mf = mfinit([167, 2], 0); E = mfeigenbasis(mf);")
gp.eval("LL = lfunmf(mf, E[%d]);" % i)
nemb = int(gp.eval("#LL"))
say("golden orbit %d at 167: %d embeddings -> %d L-functions" % (i, nemb, nemb))
for k in range(1, nemb + 1):
    gp.eval("L = LL[%d];" % k)
    feq = gp.eval("lfuncheckfeq(L)").strip()
    rootno = gp.eval("lfunrootres(L)[3]").strip()
    T = 30
    zs = gp.eval("lfunzeros(L, %d)" % T).strip()
    zlist = [float(z) for z in re.findall(r"[-+]?\d+\.\d+(?:[eE][-+]?\d+)?", zs)]
    non = len(zlist)
    # argument principle on the box [1/2, 3/2] x [0.01, T]
    gp.eval("bx = 0.5; by = 3/2; t0 = 0.01; TT = %d; M = 500;" % T)
    gp.eval("pts = concat([vector(M, j, bx + (by-bx)*(j-1)/M + I*t0), vector(M, j, by + I*(t0 + (TT-t0)*(j-1)/M)), vector(M, j, by - (by-bx)*(j-1)/M + I*TT), vector(M, j, bx + I*(TT - (TT-t0)*(j-1)/M))]);")
    gp.eval("vals = vector(#pts, j, lfun(L, pts[j]));")
    gp.eval("tot = sum(j=1, #pts, arg(vals[(j % #pts) + 1] / vals[j]));")
    gp.eval("nbox = tot / (2*Pi);")
    L1 = gp.eval("lfun(L, 1)").strip()
    L1p = gp.eval("lfun(L, 1, 1)").strip()
    nbox = float(gp.eval("nbox"))
    say("")
    say(" embedding %d:  lfuncheckfeq (log10 error) = %s   root number = %s" % (k, feq, rootno))
    say("   L(f,1) = %s    L'(f,1) = %s   (eps = -1 forces L(1) = 0; L'(1) != 0 is analytic rank 1)" % (L1, L1p))
    say("   zeros ON Re s = 1 up to T=%d : %d   %s" % (T, non, [round(z, 6) for z in zlist]))
    say("   zeros IN the box [1/2,3/2]x(0,%d] by argument principle: %.4f" % (T, nbox))
    say("   all zeros in the box are on the line: %s" % (abs(nbox - non) < 0.05))
    rowj("D_zeros", p=p, embedding=k, checkfeq=feq, root_number=rootno, L_at_1=L1, Lprime_at_1=L1p, T=T,
         n_on_line=non, n_in_box=nbox, on_line_zeros=zlist,
         all_on_line=bool(abs(nbox - non) < 0.05))

# ----------------------------------------------------------------- (E)
say("")
say("=" * 78)
say("(E) THE GOLDEN EULER PRODUCT AT 167: a_p for p <= 47")
say("=" * 78)
gp.eval("mf = mfinit([167, 2], 0); E = mfeigenbasis(mf); F = E[%d]; co = lift(mfcoefs(F, 50));" % i)
say("Hecke field: %s   golden orbit %d (%s)" % (fpol, i, label))
say("%-5s %-20s" % ("p", "a_p"))
for q in prime_range(2, 48):
    ap = gp.eval("co[%d]" % (q + 1)).strip()
    say("%-5d %-20s" % (q, ap))
    rowj("E_ap", p=167, q=q, a_q=ap)

say("")
say("done")
JSONL.close()
LOG.close()
