"""
334_golden_primes_ground_up.sage -- 2026-09-11

GROUND-UP REDO.  Receipts 329-333 flipped between three prime sets (framework levels,
golden primes, and an outcome-defined "super golden" list that admitted split primes and
excluded 23).  This receipt fixes ONE set and runs the whole chain on it.

THE SET.   Golden primes:  p prime, (5/p) = -1,  i.e. p = 2, 3 (mod 5).
           Receipt 318: exactly here the Frobenius x -> x^p on F_{p^2} acts on the
           golden sector as the involution phi -> -1/phi, N(phi) = phi^{p+1} = -1.
           Framework levels are flagged but NOT selected.  Split primes are the CONTROL.

THE PROGRAM (RH-facing).  The cuspidal space at level p, weight 2, is the Brandt module
B_2(p) (Eichler / Jacquet-Langlands).  The GOLDEN SECTOR is the part where the Hecke
eigenvalue a_2 lies in QQ(sqrt5), i.e. charpoly(B_2) has a factor from
      x^2 + x - 1  (-phi, 1/phi)      x^2 + 3x + 1  (-phi^2, -phi^-2)
      x^2 - x - 1  (phi, -1/phi)      x^2 - 3x + 1  (phi^2, phi^-2).
Two involutions act on it:
      P = Fricke W_p on the Brandt module  (= root number eps, receipt 332)
      Q = the Satake involution at q = 2,  u -> 1/(q ubar), fixed set |u| = 1/sqrt2,
          i.e. lambda^2 < 4q = 8 puts the pair ON the critical circle (Deligne).
The golden sector's Euler factor at 2 is prod_sigma (1 - a_2^sigma u + 2u^2) and its trace
contribution to Bowen-Lanford's prime flip-orbits is the Lucas term (-1)^d L_{kd}.
"On the zeta line" = the zeros of L(f, s) for the golden newform f lie on Re s = 1.

MEASURED, for every golden prime p < 400:
  (1) H, charpoly(B_2) factored; golden factors with multiplicity; golden dimension g.
  (2) P: Brandt Fricke sign on each golden factor's eigenspace.
  (3) Q: each golden eigenvalue lambda has lambda^2 < 8 (on-circle).  Exact.
  (4) Lucas: tr(golden block^d) = sign^d L_{kd}, d <= 10.  Exact.
  (5) Torus: ord(phi) in F_{p^2}, index [torus : <phi^2>].
  (6) Newform match (PARI): orbit with minpoly(a_2) golden; w_p; eps = -w_p; equals Brandt P.
  (7) Zeta line: per embedding, L(f,1), L'(f,1), zeros on Re s = 1 to T, box count
      [1/2, 3/2] x (0, T] by argument principle; all-on-line flag.
  CONTROL: (1)-(7) for split primes carrying a golden factor.

Predictions registered BEFORE the run; falsifiers named.
  P1  Brandt Fricke sign = -w_p = eps at every golden factor (332: 6/6).  FALSIFIER: any mismatch.
  P2  Every golden eigenvalue satisfies lambda^2 < 8 (Deligne).  FALSIFIER: impossible unless code is wrong.
  P3  Lucas exact at every golden factor.  FALSIFIER: nonzero residual.
  P4  -phi^2 occurs ONLY at golden primes (328: 4/4).  FALSIFIER: -phi^2 at a split prime.
  P5  All zeros in the box are on the line for every golden L-function, both embeddings,
      to T = 20.  FALSIFIER: box count > on-line count.
  Q   (no prediction) which golden primes have a golden sector at all, and its P-sign.
"""

import json, os, re
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "334_golden_primes_ground_up"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool) or o is None:
        return o
    if isinstance(o, (int, np.integer, Integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def rowj(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLD = {"x^2 + x - 1": ("-phi", 1, -1), "x^2 + 3*x + 1": ("-phi^2", 2, -1),
        "x^2 - x - 1": ("+phi", 1, +1), "x^2 - 3*x + 1": ("+phi^2", 2, +1)}
FRAMEWORK = {167, 197, 263, 349, 383}
T_ZEROS = 20
gp.eval("default(realprecision, 30); default(parisize, 512000000);")

def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def restrict(B, V):
    Vm = V.basis_matrix()
    return (Vm * Vm.transpose()).inverse() * Vm * B * Vm.transpose()

def brandt_side(p):
    Bm = BrandtModule(p)
    B2 = Bm.hecke_matrix(2).change_ring(QQ)
    Wp = Bm.hecke_matrix(p).change_ring(QQ)
    H = B2.nrows()
    ch = R(B2.charpoly())
    facs = []
    for gstr, (label, kk, sgn) in GOLD.items():
        g = R(gstr)
        m = 0
        rem = ch
        while rem % g == 0:
            rem = rem // g
            m += 1
        if m == 0:
            continue
        E = (g(B2) ** m).right_kernel()          # generalized eigenspace, dim 2m
        WE = restrict(Wp, E)
        I2 = identity_matrix(QQ, E.dimension())
        if WE == -I2:
            psign = -1
        elif WE == I2:
            psign = +1
        else:
            psign = 0
        ME = restrict(B2, E)
        ok = True
        Mp = identity_matrix(QQ, E.dimension())
        for d in range(1, 11):
            Mp = Mp * ME
            if Mp.trace() != m * (sgn ** d) * lucas(kk * d):
                ok = False
        # Q: on-circle
        lam2 = [float(r) ** 2 for r, _ in g.roots(RR)]
        facs.append(dict(factor=gstr, label=label, mult=m, dim=2 * m, brandt_P=psign,
                         lucas_exact=ok, lambda_sq=lam2, on_circle=bool(max(lam2) < 8)))
    g_dim = sum(f["dim"] for f in facs)
    return H, ch, facs, g_dim

def newform_side(p, facs):
    gp.eval("mf = mfinit([%d, 2], 0); E = mfeigenbasis(mf);" % p)
    n = int(gp.eval("#E"))
    out = []
    for i in range(1, n + 1):
        mp = gp.eval("minpoly(mfcoefs(E[%d], 2)[3], x)" % i).strip()
        if mp not in GOLD:
            continue
        wp = gp.eval("mfatkineigenvalues(mf, %d)[%d]" % (p, i)).strip()
        w0 = int(re.sub(r"[\[\]\s]", "", wp).split(",")[0])
        eps = -w0
        deg = int(gp.eval("poldegree(mfparams(E[%d])[4])" % i))
        gp.eval("LL = lfunmf(mf, E[%d]);" % i)
        nemb = int(gp.eval("#LL"))
        embs = []
        for k in range(1, nemb + 1):
            gp.eval("L = LL[%d];" % k)
            rn = gp.eval("lfunrootres(L)[3]").strip()
            L1 = gp.eval("lfun(L, 1)").strip()
            L1p = gp.eval("lfun(L, 1, 1)").strip()
            zs = gp.eval("lfunzeros(L, %d)" % T_ZEROS).strip()
            non = len(re.findall(r"[-+]?\d+\.\d+", zs))
            gp.eval("bx=0.5; by=3/2; t0=0.01; TT=%d; M=300;" % T_ZEROS)
            gp.eval("pts = concat([vector(M,j,bx+(by-bx)*(j-1)/M+I*t0), vector(M,j,by+I*(t0+(TT-t0)*(j-1)/M)), vector(M,j,by-(by-bx)*(j-1)/M+I*TT), vector(M,j,bx+I*(TT-(TT-t0)*(j-1)/M))]);")
            gp.eval("vals = vector(#pts, j, lfun(L, pts[j]));")
            nbox = float(gp.eval("sum(j=1,#pts, arg(vals[(j % #pts)+1]/vals[j]))/(2*Pi)"))
            embs.append(dict(emb=k, root_number=rn, L1=L1, L1p=L1p, n_on_line=non,
                             n_box=nbox, all_on_line=bool(abs(nbox - non) < 0.05)))
        out.append(dict(orbit=i, minpoly=mp, label=GOLD[mp][0], field_degree=deg,
                        w_p=w0, eps=eps, embeddings=embs))
    return out

GOLDEN_PRIMES = [p for p in prime_range(11, 400) if legendre_symbol(5, p) == -1]
SPLIT_PRIMES = [p for p in prime_range(11, 400) if legendre_symbol(5, p) == +1]

say("=" * 96)
say("GOLDEN PRIMES p < 400  ((5/p) = -1):  %d of them" % len(GOLDEN_PRIMES))
say("=" * 96)
say("%-5s %3s %4s %5s %-30s %-8s %-8s %-6s %-6s %-6s"
    % ("p", "H", "g", "g/cus", "golden factors (mult)", "Brandt P", "eps(nf)", "P=eps", "Q ok", "Lucas"))

summary = []
zeta_rows = []
for p in GOLDEN_PRIMES:
    H, ch, facs, g_dim = brandt_side(p)
    F = GF(p ** 2, 'g')
    t = F['t'].gen()
    phi = (t ** 2 - t - 1).roots()[0][0]
    ordphi = int(phi.multiplicative_order())
    idx = (p + 1) // int((phi ** 2).multiplicative_order())
    nf = newform_side(p, facs) if facs else []
    # match Brandt factors to newform orbits by label
    pe = []
    for f in facs:
        match = [o for o in nf if o["label"] == f["label"]]
        f["nf_eps"] = match[0]["eps"] if match else None
        f["P_equals_eps"] = (match[0]["eps"] == f["brandt_P"]) if match else None
        pe.append(f["P_equals_eps"])
        for o in match:
            for e in o["embeddings"]:
                zeta_rows.append(dict(p=p, golden_prime=True, label=f["label"], **e))
    fac_str = ", ".join("%s^%d" % (f["label"], f["mult"]) for f in facs) if facs else "-"
    Pstr = ",".join("%+d" % f["brandt_P"] for f in facs) if facs else "-"
    Estr = ",".join(("%+d" % f["nf_eps"]) if f["nf_eps"] is not None else "?" for f in facs) if facs else "-"
    say("%-5d %3d %4d %5s %-30s %-8s %-8s %-6s %-6s %-6s"
        % (p, H, g_dim, ("%d/%d" % (g_dim, H - 1)) if H > 1 else "-", fac_str, Pstr, Estr,
           all(pe) if pe else "-", all(f["on_circle"] for f in facs) if facs else "-",
           all(f["lucas_exact"] for f in facs) if facs else "-"))
    rowj("golden_prime", p=p, framework=bool(p in FRAMEWORK), H=H, golden_dim=g_dim,
         cuspidal_dim=H - 1, factors=facs, ord_phi=ordphi, torus_index=idx,
         phi2_generates_torus=bool(idx == 1), newforms=nf)
    summary.append(dict(p=p, H=H, g=g_dim, facs=facs, idx=idx, fw=p in FRAMEWORK))

say("")
say("=" * 96)
say("CONTROL: SPLIT PRIMES p < 400 carrying a golden factor")
say("=" * 96)
say("%-5s %3s %4s %-30s %-8s %-8s %-6s" % ("p", "H", "g", "golden factors (mult)", "Brandt P", "eps(nf)", "P=eps"))
ctrl = []
for p in SPLIT_PRIMES:
    H, ch, facs, g_dim = brandt_side(p)
    if not facs:
        continue
    nf = newform_side(p, facs)
    pe = []
    for f in facs:
        match = [o for o in nf if o["label"] == f["label"]]
        f["nf_eps"] = match[0]["eps"] if match else None
        f["P_equals_eps"] = (match[0]["eps"] == f["brandt_P"]) if match else None
        pe.append(f["P_equals_eps"])
        for o in match:
            for e in o["embeddings"]:
                zeta_rows.append(dict(p=p, golden_prime=False, label=f["label"], **e))
    say("%-5d %3d %4d %-30s %-8s %-8s %-6s"
        % (p, H, g_dim, ", ".join("%s^%d" % (f["label"], f["mult"]) for f in facs),
           ",".join("%+d" % f["brandt_P"] for f in facs),
           ",".join(("%+d" % f["nf_eps"]) if f["nf_eps"] is not None else "?" for f in facs), all(pe)))
    rowj("split_control", p=p, H=H, golden_dim=g_dim, factors=facs, newforms=nf)
    ctrl.append(dict(p=p, facs=facs))

say("")
say("=" * 96)
say("THE ZETA LINE: every golden L-function, every embedding, T <= %d" % T_ZEROS)
say("=" * 96)
say("%-5s %-7s %-7s %4s %-10s %-10s %8s %8s %-6s"
    % ("p", "golden?", "label", "emb", "eps", "L(f,1)", "on line", "in box", "all on"))
for z in zeta_rows:
    L1 = z["L1"]
    L1s = "0" if L1.startswith("0.E") or L1.startswith("-0.E") else L1[:8]
    say("%-5d %-7s %-7s %4d %-10s %-10s %8d %8.3f %-6s"
        % (z["p"], z["golden_prime"], z["label"], z["emb"], z["root_number"], L1s,
           z["n_on_line"], z["n_box"], z["all_on_line"]))
    rowj("zeta_line", **z)

say("")
say("=" * 96)
say("SUMMARY")
say("=" * 96)
with_sector = [s for s in summary if s["g"] > 0]
say("golden primes with a golden sector: %d of %d  -> %s"
    % (len(with_sector), len(summary), [s["p"] for s in with_sector]))
say("golden primes with NO golden sector: %s" % [s["p"] for s in summary if s["g"] == 0])
say("framework levels among golden primes: %s   with golden sector: %s"
    % ([s["p"] for s in summary if s["fw"]], [s["p"] for s in with_sector if s["fw"]]))
say("")
say("P1  Brandt P = eps at every golden factor (golden primes): %s"
    % all(f["P_equals_eps"] for s in with_sector for f in s["facs"]))
say("    ... and at the split controls: %s"
    % all(f["P_equals_eps"] for c in ctrl for f in c["facs"]))
say("P2  every golden eigenvalue on the circle (lambda^2 < 8): %s"
    % all(f["on_circle"] for s in with_sector for f in s["facs"]))
say("P3  Lucas exact at every golden factor: %s"
    % all(f["lucas_exact"] for s in with_sector for f in s["facs"]))
m2g = [s["p"] for s in with_sector if any(f["label"] == "-phi^2" for f in s["facs"])]
m2s = [c["p"] for c in ctrl if any(f["label"] == "-phi^2" for f in c["facs"])]
say("P4  -phi^2 at golden primes: %s ;  at split primes: %s  -> golden-only: %s" % (m2g, m2s, len(m2s) == 0))
say("P5  all zeros in the box on the line, every golden L-function: %s  (%d L-functions)"
    % (all(z["all_on_line"] for z in zeta_rows), len(zeta_rows)))
say("")
say("P-sign of the golden sector by level (golden primes):")
for s in with_sector:
    say("   p = %-4d  %s   torus index %d%s"
        % (s["p"], "  ".join("%s: eps=%+d" % (f["label"], f["brandt_P"]) for f in s["facs"]),
           s["idx"], "   [framework]" if s["fw"] else ""))
rowj("summary", n_golden=len(summary), n_with_sector=len(with_sector),
     with_sector=[s["p"] for s in with_sector],
     P1=bool(all(f["P_equals_eps"] for s in with_sector for f in s["facs"])),
     P2=bool(all(f["on_circle"] for s in with_sector for f in s["facs"])),
     P3=bool(all(f["lucas_exact"] for s in with_sector for f in s["facs"])),
     P4_golden_only=bool(len(m2s) == 0), minus_phi2_golden=m2g, minus_phi2_split=m2s,
     P5=bool(all(z["all_on_line"] for z in zeta_rows)), n_lfunctions=len(zeta_rows))

say("")
say("done")
JSONL.close()
LOG.close()
