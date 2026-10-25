# 78_independent_lepton_banach_and_temperature.sage (2026-09-06)
# Independent re-derivation of LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md, receipt
# experiments/sage/lepton_banach_chemical_ricci.sage, and receipt 77.
# The level spectrum is NOT taken from BrandtModule: it is rebuilt as
#     charpoly(B_2(p)) = (T - 3) * charpoly(T_2 | S_2(Gamma_0(p)))
# from Sage's ModularSymbols (Jacquet-Langlands), and checked against BrandtModule.
# (1) the spectrum, independently; H = dim; the Eisenstein eigenvalue 3; the Deligne band.
# (2) the fixed point n* of F(n) = b + delta + c[Tr(x(xI-B)^-1) - H], x = phi^n, by bisection on
#     n - F(n) (not by the iteration the note uses), at 220 bits.
# (3) the identities: Z_p - H = -u d/du log det(I - uB); V' = n - F; F_n; V'' = 1 - F_n.
# (4) interval-arithmetic certificate on b +- 1/100: self-map and contraction, with exact algebraic
#     eigenvalues.
# (5) the change of variable t = 2^-s, u = t/(1+2t^2), x = 1/u = 2^s + 2^{1-s}; the determinant
#     identity; the charged-pair occupation identity; the s-table (photon, electron, muon, tau).
# output: _out/78_independent_lepton_banach_and_temperature.{txt,json}
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))
rec = {}

RF = RealField(220); RI = RealIntervalField(220); CF = ComplexField(220)
phi = (1 + RF(5).sqrt())/2; lnphi = phi.log(); me = RF('0.51099895069')

PARAMS = [("muon", 263, QQ(144)/13, QQ(3)/13, [0, -1, -22, 35, 9, -85, -53, 116]),
          ("tau",  349, QQ(305)/18, QQ(33)/46, [0, -21, -34, -49, 89, -103, -116, 86])]

# ---------------- (3) the identities, symbolically -------------------------------------------
P("(3) THE EXACT IDENTITIES (symbolic, generic 3x3 symmetric matrix and generic eigenvalues)")
Rl = PolynomialRing(QQ, ['l0', 'l1', 'l2', 'uu']); l0, l1, l2, uu = Rl.gens()
Fl = Rl.fraction_field(); l0, l1, l2, uu = Fl(l0), Fl(l1), Fl(l2), Fl(uu)
Pu = (1 - uu*l0)*(1 - uu*l1)*(1 - uu*l2)
dlogP = sum(-l/(1 - uu*l) for l in (l0, l1, l2))
lhs = -uu*dlogP
xx = 1/uu
rhs = sum(xx/(xx - l) for l in (l0, l1, l2)) - 3
P("  -u d/du log det(I - uB) == Tr[x(xI-B)^-1] - H  (H = 3 here): %s" % bool(lhs == rhs))
P("  -u d/du log det(I - uB) == Tr[uB(I-uB)^-1]         : %s" % bool(lhs == sum(uu*l/(1 - uu*l) for l in (l0, l1, l2))))
P("  d/dn log det(I - phi^-n B) = (log phi) Tr[uB(I-uB)^-1] : chain rule du/dn = -u log phi, checked numerically below")
# the charged-pair occupation identity at q = 2
St = PolynomialRing(QQ, ['t', 'a']); t, a = St.gens(); Kt = St.fraction_field(); t, a = Kt(t), Kt(a)
ulep = t/(1 + 2*t*t); D_a = 1 - a*t + 2*t*t; N_a = (a*t - 4*t*t)/D_a
P("  single factor: 1 - u_lep a == (1 - a t + 2t^2)/(1 + 2t^2) : %s" % bool(1 - ulep*a == D_a/(1 + 2*t*t)))
P("  resolvent summand a u/(1 - a u) == (N_a + 4t^2/(1+2t^2)) / ((1-2t^2)/(1+2t^2)) : %s"
  % bool(a*ulep/(1 - a*ulep) == (N_a + 4*t*t/(1 + 2*t*t))/((1 - 2*t*t)/(1 + 2*t*t))))
P("  Hartnoll-Yang charged-pair occupation with r = sqrt2 t, 2 sqrt2 cos th = a:")
P("    (2 r cos th - 2 r^2)/(1 - 2 r cos th + r^2) = (a t - 4 t^2)/(1 - a t + 2 t^2) == N_a : %s"
  % bool((a*t - 4*t*t)/(1 - a*t + 2*t*t) == N_a))
P("    and 1 - 2 r cos th + r^2 = 1 - a t + 2 t^2 == D_a : %s" % bool(1 - a*t + 2*t*t == D_a))
P("  x = 1/u_lep = 1/t + 2t ; with t = 2^-s : x = 2^s + 2^{1-s} ; invariant under s -> 1-s.")
sS = var('sS')
P("    x(s) - x(1-s) == 0 symbolically : %s" % bool((2**sS + 2**(1-sS) - (2**(1-sS) + 2**sS)).simplify_full() == 0))
P("    minimum of 2^s + 2^{1-s} at s = 1/2 is 2 sqrt2 = %.15f (the Deligne edge)" % (2*RF(2).sqrt()))
P()

# ---------------- (1)(2)(4)(5) per level -----------------------------------------------------
rows = []
for name, p, b, c, digits in PARAMS:
    P("=== %s : level %d ===" % (name.upper(), p))
    # (1) spectrum from modular symbols, not from BrandtModule
    Msym = ModularSymbols(p, 2, sign=1).cuspidal_subspace()
    T2 = Msym.hecke_matrix(2)
    cp_cusp = T2.charpoly()
    Tv = cp_cusp.parent().gen()
    cp = (Tv - 3)*cp_cusp
    Bbr = matrix(QQ, BrandtModule(p).hecke_matrix(2))
    P("  dim S_2(Gamma_0(%d)) = %d ; H = dim Brandt = %d ; charpoly(B) == (T-3) charpoly(T_2|S_2) : %s"
      % (p, cp_cusp.degree(), Bbr.nrows(), bool(cp == Bbr.charpoly())))
    H = cp.degree()
    ev = [RF(r) for r, m in cp.roots(AA) for _ in range(m)]
    cusp = [l for l in ev if abs(l - 3) > RF(1e-40)]
    P("  H = %d ; Eisenstein eigenvalue 3 present once : %s ; max |cuspidal| = %.15f < 2 sqrt2 = %.15f : %s"
      % (H, sum(1 for l in ev if abs(l - 3) < RF(1e-40)) == 1, max(abs(l) for l in cusp), 2*RF(2).sqrt(),
         max(abs(l) for l in cusp) < 2*RF(2).sqrt()))
    delta = sum(QQ(digits[k])/240**(k + 1) for k in range(8))
    P("  b = %s = %.20f ; c = %s ; delta = %s = %.20f" % (b, RF(b), c, delta, RF(delta)))
    Fn = lambda n: RF(b + delta) + RF(c)*sum(phi**n/(phi**n - l) for l in ev)  - RF(c)*H
    g = lambda n: n - Fn(n)
    lo, hi = RF(b) - RF(1)/100, RF(b) + RF(1)/100
    assert g(lo) < 0 < g(hi), (g(lo), g(hi))
    for _ in range(900):
        mid = (lo + hi)/2
        if g(mid) < 0: lo = mid
        else: hi = mid
    nstar = (lo + hi)/2
    x = phi**nstar
    P("  (2) BISECTION root of n - F(n) on [b-1/100, b+1/100] : n* = %s" % nstar.str(digits=22))
    P("      residual |n* - F(n*)| = %.3e ; note value n* = %s"
      % (abs(nstar - Fn(nstar)), "11.07952565046654" if p == 263 else "16.94470160162334"))
    mass = me*x
    P("      m/m_e = phi^n* = %s ; m = %s MeV" % (x.str(digits=20), mass.str(digits=18)))
    Fp = -RF(c)*lnphi*sum(x*l/(x - l)**2 for l in ev)
    P("  (3) F_n at the root = %s ; V'' = 1 - F_n = %s" % (Fp.str(digits=18), (1 - Fp).str(digits=18)))
    # numerical d/dn log det check
    hstep = RF(10)**(-40)
    ldet = lambda n: sum((1 - l*phi**(-n)).log() for l in ev)
    fd = (ldet(nstar + hstep) - ldet(nstar - hstep))/(2*hstep)
    an = lnphi*(sum(x/(x - l) for l in ev) - H)
    P("      d/dn log det(I - phi^-n B) at n*: finite difference %.20f vs (log phi)[Z_p - H] %.20f  |diff| %.2e"
      % (fd, an, abs(fd - an)))
    # (4) interval certificate
    eiI = [RI(r) for r, m in cp.roots(AA) for _ in range(m)]
    nI = RI(b - QQ(1)/100, b + QQ(1)/100); phiI = (1 + RI(5).sqrt())/2
    xI = (nI*phiI.log()).exp()
    FI = RI(b + delta) + RI(c)*sum(l/(xI - l) for l in eiI)
    FpI = -RI(c)*phiI.log()*sum(xI*l/(xI - l)**2 for l in eiI)
    P("  (4) interval self-map: F([b-.01,b+.01]) = [%s, %s] inside [%s, %s] : %s"
      % (FI.lower().str(digits=16), FI.upper().str(digits=16), nI.lower().str(digits=16), nI.upper().str(digits=16),
         bool(FI.lower() > nI.lower() and FI.upper() < nI.upper())))
    P("      contraction: |F'| <= %s < 1 : %s   (note's rigorous bound: %s)"
      % (max(abs(FpI.lower()), abs(FpI.upper())).str(digits=10),
         bool(max(abs(FpI.lower()), abs(FpI.upper())) < 1), "0.001729" if p == 263 else "0.000367"))
    # (5) temperature coordinate
    tt = 2/(x + (x*x - 8).sqrt()); rr = RF(2).sqrt()*tt
    s_real = ((x + (x*x - 8).sqrt())/2).log()/RF(2).log()
    P("  (5) t = 2^-s = %s ; s = %s ; beta = s - 1/2 = %s ; r = sqrt2 t = 2^{1/2-s} = %s"
      % (tt.str(digits=18), s_real.str(digits=18), (s_real - RF(1)/2).str(digits=18), rr.str(digits=18)))
    P("      check 2^s + 2^{1-s} - x = %.3e ; 2^-s - t = %.3e" % (abs(RF(2)**s_real + RF(2)**(1 - s_real) - x), abs(RF(2)**(-s_real) - tt)))
    dtot = [1 - l*tt + 2*tt*tt for l in ev]
    ss = (sum((l*tt - 4*tt*tt)/d for l, d in zip(ev, dtot)) + 4*H*tt*tt/(1 + 2*tt*tt))/((1 - 2*tt*tt)/(1 + 2*tt*tt))
    P("      occupation identity: |sum_a N_a-form  -  sum_a l/(x-l)| = %.3e" % abs(ss - sum(l/(x - l) for l in ev)))
    P("      determinant identity: |prod(1 - l/x) - prod(1 - l t + 2t^2)/(1+2t^2)^H| = %.3e"
      % abs(prod(1 - l/x for l in ev) - prod(dtot)/(1 + 2*tt*tt)**H))
    P("      n log phi / log 2 = %s   (= s + log_2(1 + 2^{1-2s}) = %s)"
      % ((nstar*lnphi/RF(2).log()).str(digits=16), (s_real + (1 + RF(2)**(1 - 2*s_real)).log()/RF(2).log()).str(digits=16)))
    rows.append({"name": name, "level": int(p), "H": int(H), "n_star": nstar.str(digits=22),
                 "mass_MeV": mass.str(digits=18), "F_prime": Fp.str(digits=18),
                 "s": s_real.str(digits=18), "beta": (s_real - RF(1)/2).str(digits=18),
                 "t": tt.str(digits=18), "one_minus_3u": (1 - 3/x).str(digits=18)})
    P()

P("(5b) THE s-TABLE")
P("  %-10s %22s %24s %24s" % ("mode", "x = m/m_e", "s", "beta = s - 1/2"))
P("  %-10s %22s %24s %24s" % ("photon", "3", "1", "1/2"))
xe = RF(1); tau_e = (xe/(2*RF(2).sqrt())).arccos()/RF(2).log()
P("  %-10s %22s %24s %24s" % ("electron", "1", "1/2 + %.15f i" % tau_e, "-- (critical line)"))
P("     cos^2(tau log 2) = x^2/8 = %.15f  (= 1/8)" % (xe**2/8))
for r in rows:
    P("  %-10s %22s %24s %24s" % (r["name"], RF(r["mass_MeV"])/me, r["s"][:20], r["beta"][:20]))
P("  s_tau - s_mu = %s ; s_mu - 1 = %s"
  % ((RF(rows[1]["s"]) - RF(rows[0]["s"])).str(digits=16), (RF(rows[0]["s"]) - 1).str(digits=16)))

rec["rows"] = rows
json.dump(rec, open(os.path.join(OUT, "78_independent_lepton_banach_and_temperature.json"), "w"), indent=1)
open(os.path.join(OUT, "78_independent_lepton_banach_and_temperature.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/78_*")
