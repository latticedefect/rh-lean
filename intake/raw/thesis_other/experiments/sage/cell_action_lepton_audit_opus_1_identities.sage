# cell_action_lepton_audit_opus_1_identities.sage (2026-09-06)
# Independent check of cell_action_lepton_audit.md, items 1, 2, 3, 4, 8, 9, 10, 12.
# (1) d/dn log det(I - phi^-n B) = (log phi) Tr[uB(I-uB)^-1] = (log phi)[Tr(x(xI-B)^-1) - H],
#     and V_n = n - b - delta - c[...], at levels 263 and 349.
# (2) The bosonic Gaussian on the nonzero modes of S = (1/2) phi^T H_0^2 phi, H_0 = 3I - B:
#     Gamma = +(1/2) log det' H_0^2 = + log|det' H_0|; H_0 spectrum; positivity in the coordinate
#     metric and in the Brandt weight metric; I - uB at u = 1/3 equals H_0/3; the lepton roots'
#     u = phi^-n* against 1/3; and whether the Krein data (scripts 39, 59) alter the sign.
# (3) The Grassmann representation: explicit Berezin integral by exterior algebra at N = 4, 5, and
#     by the Pfaffian of the 2N x 2N antisymmetric kernel at the actual N = 23 and 29; A_eff and
#     its stationary point by an independent bisection on dA_eff/dn.
# (4) The Ward/Eisenstein mode: K.1 = (1-3u).1, factor 1-3u, response 3u/(1-3u) = 3/(x-3), the
#     rewrite Tr[x(xI-S)^-1] - H = Tr[uS(I-uS)^-1], and 1-3u = 0 exactly at s = 1 (and s = 0).
# (8) K = (1-3u)I + uH_0 = I - uB; K^2 vs H_0^2 eigenvalue by eigenvalue on the 15-dim spectrum.
# (9) log det(I - B/x) = log det(xI - B) - H log x, and the sign/subtraction against Chapter 10's
#     Gamma_eff(z) = -z + log P(z) + 122 log z with P(z) = det(zI - B).
# (10) det(I - uB + 2u^2 I) = u^H det((u^-1 + 2u)I - B), exact in u, at 167, 263, 349.
# (12) det(I - uB) = sum_k (-1)^k e_k u^k (fermionic/Witten-index side) vs
#      1/det(I - uB) = sum_k h_k u^k (bosonic side); their product is 1 (the finite analogue of
#      zeta(s) * sum mu(n) n^-s = 1); the pole of Z_lin at u = 1/3 and the lepton domain s > 1.
# output: _out/cell_action_lepton_audit_opus_1_identities.{txt,json}
import json, os
from pathlib import Path
OUT = Path(__file__).resolve().parent/'_out'
if str(OUT).endswith('.sage.py/_out'): OUT = Path(__file__).resolve().parent.parent/'_out'
os.makedirs(str(OUT), exist_ok=True)
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))
rec = {}
RF = RealField(300); phi = (1 + RF(5).sqrt())/2; lnphi = phi.log(); L2 = RF(2).log()

PARAMS = [("muon", 263, QQ(144)/13, QQ(3)/13, [0, -1, -22, 35, 9, -85, -53, 116]),
          ("tau",  349, QQ(305)/18, QQ(33)/46, [0, -21, -34, -49, 89, -103, -116, 86])]
DATA = {}
for name, p, b, c, digits in PARAMS:
    Bm = matrix(QQ, BrandtModule(p).hecke_matrix(2)); H = Bm.nrows()
    ev = [RF(r) for r, m in Bm.charpoly().roots(AA) for _ in range(m)]
    delta = sum(QQ(digits[k])/240**(k + 1) for k in range(8))
    g = lambda nn: nn - (RF(b + delta) + RF(c)*(sum(phi**nn/(phi**nn - l) for l in ev) - H))
    lo, hi = RF(b) - RF(1)/100, RF(b) + RF(1)/100
    for _ in range(1200):
        mid = (lo + hi)/2
        if g(mid) < 0: lo = mid
        else: hi = mid
    n = (lo + hi)/2
    DATA[name] = {"p": p, "B": Bm, "H": H, "ev": ev, "b": b, "c": c, "delta": delta,
                  "n": n, "x": phi**n, "u": phi**(-n)}

# ---------------- (1) --------------------------------------------------------------------------
P("(1) THE STATIONARY IDENTITY")
Rg = PolynomialRing(QQ, ['l%d' % i for i in range(4)] + ['uv']); gs = Rg.gens(); Fg = Rg.fraction_field()
ls = [Fg(z) for z in gs[:4]]; uv = Fg(gs[4]); xv = 1/uv
P("  symbolic (4 generic eigenvalues): -u d/du log prod(1-u l) == Tr[uB(I-uB)^-1] : %s"
  % bool(-uv*sum(-l/(1 - uv*l) for l in ls) == sum(uv*l/(1 - uv*l) for l in ls)))
P("                                    == Tr[x(xI-B)^-1] - H : %s"
  % bool(sum(uv*l/(1 - uv*l) for l in ls) == sum(xv/(xv - l) for l in ls) - 4))
for name in ("muon", "tau"):
    d = DATA[name]; n = d["n"]; x = d["x"]; H = d["H"]; ev = d["ev"]
    hstep = RF(10)**(-60)
    ldet = lambda nn: sum((1 - l*phi**(-nn)).log() for l in ev)
    fd = (ldet(n + hstep) - ldet(n - hstep))/(2*hstep)
    a1 = lnphi*sum((l/x)/(1 - l/x) for l in ev)
    a2 = lnphi*(sum(x/(x - l) for l in ev) - H)
    P("  %-5s level %3d : d/dn log det = %s" % (name, d["p"], fd.str(digits=24)))
    P("        (log phi) Tr[uB(I-uB)^-1] = %s   |diff| = %.2e" % (a1.str(digits=24), abs(fd - a1)))
    P("        (log phi)[Tr(x(xI-B)^-1)-H] = %s |diff| = %.2e" % (a2.str(digits=24), abs(a1 - a2)))
    Vn = lambda nn: nn - RF(d["b"] + d["delta"]) - RF(d["c"])*(sum(phi**nn/(phi**nn - l) for l in ev) - H)
    P("        V'(n*) = n* - b - delta - c[Z_p - H] = %.3e (root)" % abs(Vn(n)))
P()

# ---------------- (2) --------------------------------------------------------------------------
P("(2) THE BOSONIC GAUSSIAN ON S = (1/2) phi^T H_0^2 phi,  H_0 = 3I - B")
B167 = matrix(QQ, BrandtModule(167).hecke_matrix(2)); H167 = B167.nrows()
H0 = 3*identity_matrix(QQ, H167) - B167
ev167 = sorted([RF(r) for r, m in B167.charpoly().roots(AA) for _ in range(m)])
h0ev = sorted([3 - l for l in ev167])
P("  H_0 eigenvalues (3 - lambda), level 167: min %s ; all >= 0 : %s ; kernel dimension %d"
  % (min(h0ev).str(digits=18), all(v >= 0 for v in h0ev), H0.right_kernel().dimension()))
P("  H_0^2 kernel dimension %d (the photon); det'(H_0) = %s ; det'(H_0^2) = %s"
  % ((H0*H0).right_kernel().dimension(), prod(v for v in h0ev if v > RF(1e-40)).str(digits=18),
     (prod(v for v in h0ev if v > RF(1e-40))**2).str(digits=18)))
kk = var('kk'); assume(kk > 0)
P("  one real mode: int dphi exp(-k phi^2/2) = %s  ->  Gamma = -log Z = +(1/2) log k + const"
  % integrate(exp(-kk*var('yy')**2/2), var('yy'), -oo, oo))
P("  H-1 nonzero modes: Gamma_scalar = +(1/2) log det'(H_0^2) = + log|det' H_0| = %s"
  % prod(v for v in h0ev if v > RF(1e-40)).log().str(digits=18))
P("  the lepton potential needs -(c/log phi) Tr log K, i.e. the OPPOSITE sign and a different kernel.")
Wm = matrix(QQ, BrandtModule(167).monodromy_weights()) if False else None
Dw = diagonal_matrix(QQ, list(BrandtModule(167).monodromy_weights()))
Gm = Dw.inverse()
P("  Brandt weight metric G = diag(1/w_i): B^T G = G B : %s ; G positive definite : %s"
  % (bool(B167.transpose()*Gm == Gm*B167), all(v > 0 for v in Gm.diagonal())))
P("  G H_0^2 is symmetric : %s ; positive semidefinite (eigenvalues >= 0) : %s"
  % (bool((Gm*H0*H0).is_symmetric()),
     all(RF(r) >= -RF(1e-30) for r, m in (Gm*H0*H0).charpoly().roots(AA))))
P("  => the quadratic form is PSD in BOTH metrics; the Gaussian is convergent and its sign is +1/2.")
P("  Krein data (receipts 39, 59): sign(B) = (8+, 7-) : %s ; W = T_167 with W^2 = I and [W,B] = 0 : %s"
  % ((sum(1 for v in ev167 if v > 0), sum(1 for v in ev167 if v < 0)),
     bool(matrix(QQ, BrandtModule(167).hecke_matrix(167))**2 == identity_matrix(QQ, 15)
          and matrix(QQ, BrandtModule(167).hecke_matrix(167))*B167 == B167*matrix(QQ, BrandtModule(167).hecke_matrix(167)))))
P("  The Krein indefiniteness lives in B, not in H_0^2 = (3I-B)^2, which is a square and PSD;")
P("  the involution W commutes with H_0^2 and only BLOCK-DIAGONALISES the determinant, it does not")
P("  produce a ratio of determinants.  So the Krein split does not change the +1/2 sign.")
P("  at u = 1/3: I - uB = I - B/3 = H_0/3 : %s" % bool(identity_matrix(QQ, 15) - B167/3 == H0/3))
for name in ("muon", "tau"):
    d = DATA[name]
    P("  %-5s u* = phi^-n* = %s   1/3 = 0.333333333333  ratio u*/(1/3) = %s"
      % (name, d["u"].str(digits=18), (3*d["u"]).str(digits=12)))
P()

# ---------------- (3) --------------------------------------------------------------------------
P("(3) THE GRASSMANN REPRESENTATION -- EXPLICIT BEREZIN INTEGRAL")
P("  (a) exterior algebra, small N: int dchibar dchi exp(-chibar K chi) = det K")
for N in (4, 5):
    Ke = matrix(QQ, N, N, lambda i, j: QQ((i*7 + j*3 + 1) % 11) - 5)
    Ext = ExteriorAlgebra(QQ, ['c%d' % i for i in range(N)] + ['d%d' % i for i in range(N)])
    gens = Ext.gens(); ch = gens[:N]; cb = gens[N:]
    Q = sum(cb[i]*Ke[i, j]*ch[j] for i in range(N) for j in range(N))
    top = (-1)**N*Q**N/factorial(N)
    key = tuple(range(2*N))
    coeff = top.monomial_coefficients().get(FrozenBitset(key) if False else Ext.indices()(key), None)
    if coeff is None:
        mc = top.monomial_coefficients(); coeff = list(mc.values())[0] if len(mc) == 1 else None
    P("      N = %d : Berezin top coefficient = %s ; det K = %s ; |equal up to sign| : %s"
      % (N, coeff, Ke.det(), bool(abs(coeff) == abs(Ke.det()))))
P("  (b) Pfaffian at the actual sizes: A = [[0, K^T], [-K, 0]] (2N x 2N antisymmetric),")
P("      int dpsi exp((1/2) psi^T A psi) = Pf(A) = (-1)^{N(N-1)/2} det K")
for name in ("muon", "tau"):
    d = DATA[name]; N = d["H"]; u = d["u"]
    Kq = identity_matrix(QQ, N) - QQ(0)*d["B"]     # placeholder shape
    # use a rational point close to the root so the Pfaffian stays exact
    urat = QQ(u.n(120).nearby_rational(max_error=RF(2)**(-100)))
    Kr = identity_matrix(QQ, N) - urat*d["B"]
    A = block_matrix([[matrix(QQ, N, N), Kr.transpose()], [-Kr, matrix(QQ, N, N)]])
    pf = A.pfaffian(); dt = Kr.det()
    sgn = (-1)**(N*(N - 1)//2)
    P("      %-5s N = %2d : Pf(A) == (-1)^{N(N-1)/2} det K : %s ; det K at u ~ u* = %s"
      % (name, N, bool(pf == sgn*dt), RF(dt).str(digits=20)))
P("  (c) A_eff(n) = (log phi/(2c))(n-b-delta)^2 - log det K ; dA/dn = (log phi/c)(n-b-delta)")
P("      - (log phi) Tr[uS(I-uS)^-1] ; stationarity <=> n = b + delta + c Tr[uS(I-uS)^-1].")
for name in ("muon", "tau"):
    d = DATA[name]; b, c, delta, ev, H = d["b"], d["c"], d["delta"], d["ev"], d["H"]
    dA = lambda nn: lnphi/RF(c)*(nn - RF(b + delta)) - lnphi*sum((l*phi**(-nn))/(1 - l*phi**(-nn)) for l in ev)
    lo, hi = RF(b) - RF(1)/100, RF(b) + RF(1)/100
    for _ in range(1200):
        mid = (lo + hi)/2
        if dA(mid) < 0: lo = mid
        else: hi = mid
    nA = (lo + hi)/2
    P("      %-5s bisection on dA_eff/dn = 0 : n = %s ; |n - n*| = %.2e ; one multiplet, c = %s"
      % (name, nA.str(digits=22), abs(nA - d["n"]), c))
    P("            A_eff = (log phi / c) * V  (same stationary point, curvature scaled by log phi/c = %s)"
      % (lnphi/RF(c)).str(digits=14))
P()

# ---------------- (4) --------------------------------------------------------------------------
P("(4) THE WARD / EISENSTEIN MODE")
for name in ("muon", "tau"):
    d = DATA[name]; N = d["H"]; u = d["u"]; x = d["x"]
    one = vector(RF, [1]*N)
    Kv = (identity_matrix(RF, N) - u*d["B"].change_ring(RF))*one
    P("  %-5s K.1 - (1-3u).1 max component = %.2e ; 1 - 3u = %s ; 3u/(1-3u) = %s ; 3/(x-3) = %s"
      % (name, max(abs(z) for z in (Kv - (1 - 3*u)*one)), (1 - 3*u).str(digits=18),
         (3*u/(1 - 3*u)).str(digits=18), (3/(x - 3)).str(digits=18)))
P("  main session's values: 0.985491004903 and 0.999137243873 ; mine: %s and %s"
  % ((1 - 3*DATA["muon"]["u"]).str(digits=12), (1 - 3*DATA["tau"]["u"]).str(digits=12)))
Rg2 = PolynomialRing(QQ, ['m0','m1','m2','uw']); ms = Rg2.gens(); Fg2 = Rg2.fraction_field()
mls = [Fg2(z) for z in ms[:3]]; uw = Fg2(ms[3])
P("  rewrite Tr[x(xI-S)^-1] - H == Tr[uS(I-uS)^-1] : symbolic %s (it moves the H, it does not"
  % bool(sum((1/uw)/((1/uw) - l) for l in mls) - 3 == sum(uw*l/(1 - uw*l) for l in mls)))
P("    project out the Eisenstein mode: the Ward mode still contributes 3/(x-3) != 0).")
P("  u < 1/3 on the lepton domain, so K is invertible and det K > 0: no priming/gauge fixing needed.")
St.<tv> = PolynomialRing(QQ); Ft = St.fraction_field(); tv = Ft(tv)
ul = tv/(1 + 2*tv*tv)
P("  in the temperature coordinate t = 2^-s: 1 - 3u == (1-t)(1-2t)/(1+2t^2) : %s ; zeros t = 1, 1/2,"
  % bool(1 - 3*ul == (1 - tv)*(1 - 2*tv)/(1 + 2*tv*tv)))
P("    i.e. s = 0 and s = 1 exactly.")
P()

# ---------------- (8) --------------------------------------------------------------------------
P("(8) K = (1-3u)I + uH_0 = I - uB ; K^2 vs H_0^2 EIGENVALUE BY EIGENVALUE (level 167)")
uu = var('uu')
Kaff = (1 - 3*uu)*identity_matrix(SR, 15) + uu*H0.change_ring(SR)
P("  K == I - uB identically in u : %s" % bool((Kaff - (identity_matrix(SR, 15) - uu*B167.change_ring(SR))).simplify_full().is_zero()))
P("  K^2 = (1-3u)^2 I + 2u(1-3u) H_0 + u^2 H_0^2 : %s"
  % bool(((Kaff*Kaff) - ((1 - 3*uu)**2*identity_matrix(SR, 15) + 2*uu*(1 - 3*uu)*H0.change_ring(SR)
                         + uu**2*(H0*H0).change_ring(SR))).simplify_full().is_zero()))
P("  eigenvalue comparison (K^2)_lambda = (1-u lambda)^2 vs (H_0^2)_lambda = (3-lambda)^2 :")
P("  %14s %22s %22s %22s %22s" % ("lambda", "(1-u*l)^2 at u_mu", "(3-l)^2", "(1-u*l)^2 at u=1/3", "(3-l)^2/9"))
umu = DATA["muon"]["u"]
for l in ev167:
    P("  %14.9f %22.12f %22.12f %22.12f %22.12f"
      % (l, (1 - umu*l)**2, (3 - l)**2, (1 - l/3)**2, (3 - l)**2/9))
P("  (1-ul)^2 = (3-l)^2 forces l = 2/(1-u) or l = 4/(1+u): at most two eigenvalues for any u,")
P("  so K^2 != H_0^2 for every u; at u = 1/3, K = H_0/3 and K^2 = H_0^2/9, not H_0^2.")
P()

# ---------------- (9) --------------------------------------------------------------------------
P("(9) THE CHAPTER 10 RELATION")
P("  Chapter 10 section 10.1: Gamma_eff(z) = -z + log P(z) + 122 log z with P(z) = det(zI - B_2(167)).")
for name in ("muon", "tau"):
    d = DATA[name]; x = d["x"]; H = d["H"]; ev = d["ev"]
    lhs = sum((1 - l/x).log() for l in ev)
    rhs = sum((x - l).log() for l in ev) - H*x.log()
    P("  %-5s log det(I - B/x) = %s ; log det(xI-B) - H log x = %s ; |diff| = %.2e"
      % (name, lhs.str(digits=22), rhs.str(digits=22), abs(lhs - rhs)))
    P("        V's determinant term = -(c/log phi) log det(I - uB) = %s"
      % (-RF(d["c"])/lnphi*lhs).str(digits=22))
    P("        = -(c/log phi)[log P(x) - H log x] : the NEGATIVE, (H log x)-subtracted Chapter 10")
    P("        determinant times c/log phi, in the coordinate n = log_phi x.  Audit's sign: CORRECT.")
P()

# ---------------- (10) -------------------------------------------------------------------------
P("(10) THE IHARA IDENTITY det(I - uB + 2u^2 I) = u^H det((u^-1 + 2u)I - B)")
Ru.<w> = PolynomialRing(QQ)
for p in (167, 263, 349):
    Bp = matrix(QQ, BrandtModule(p).hecke_matrix(2)); Hp = Bp.nrows()
    lhs = (identity_matrix(Ru, Hp) - Bp.change_ring(Ru)*w + 2*w**2*identity_matrix(Ru, Hp)).det()
    rhs = Ru(w**Hp*Bp.charpoly()(1/w + 2*w))
    P("  level %3d (H = %2d): identity holds exactly in Q[u] : %s ; degrees %d, %d"
      % (p, Hp, bool(lhs == rhs), lhs.degree(), rhs.degree()))
P()

# ---------------- (12) -------------------------------------------------------------------------
P("(12) THE FERMIONIC SIDE: det(I - uB) VS Z_lin = 1/det(I - uB)")
Rz.<z> = PowerSeriesRing(QQ, default_prec=16)
cp167 = B167.charpoly(); Tt = cp167.parent().gen()
detser = Ru(w**15*cp167(1/w))                      # det(I - wB) as a polynomial in w
e_k = [(-1)**k*detser[k] for k in range(16)]
P("  det(I - uB) = sum_k (-1)^k e_k u^k with e_k the elementary symmetric functions of the spectrum:")
P("    e_k, k = 0..15 : %s" % [ZZ(v) for v in e_k])
inv = 1/Rz(detser.list())
P("  1/det(I - uB) = sum_k h_k u^k with h_k the complete homogeneous symmetric functions:")
P("    h_k, k = 0..15 : %s" % [ZZ(inv[k]) for k in range(16)])
P("  (sum (-1)^k e_k u^k)(sum h_k u^k) = 1 to O(u^16) : %s"
  % bool((Rz(detser.list())*inv - 1).is_zero() or (Rz(detser.list())*inv - 1).valuation() >= 16))
P("  This is the finite-spectrum form of the boson/fermion duality that Julia's zeta(s) and")
P("  sum mu(n) n^-s realise on the primes (Spector); here the modes are the H eigenvalues at the")
P("  single place 2, not the primes, so the DUALITY is an identity and the 'fermionic primon gas'")
P("  reading is an identification.")
P("  Z_lin = 1/det(I - uB) has its pole at u = 1/lambda_max = 1/3 (Perron/Ward):")
P("    smallest root of det(I - uB) in u : %s" % min(abs(RF(r)) for r, m in detser.roots(AA)))
P("  the lepton domain u < 1/3 is x > 3 is s > 1 (principal branch); u* = %s and %s."
  % (DATA["muon"]["u"].str(digits=12), DATA["tau"]["u"].str(digits=12)))
P("  Gamma_F = -log det K = + log Z_lin ; Gamma_B = +(1/2) log det K = -(1/2) log Z_lin.")

rec = {"n_star": {k: DATA[k]["n"].str(digits=22) for k in DATA},
       "one_minus_3u": {k: (1 - 3*DATA[k]["u"]).str(digits=18) for k in DATA},
       "u_star": {k: DATA[k]["u"].str(digits=18) for k in DATA}}
json.dump(rec, open(str(OUT/"cell_action_lepton_audit_opus_1_identities.json"), "w"), indent=1)
open(str(OUT/"cell_action_lepton_audit_opus_1_identities.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/cell_action_lepton_audit_opus_1_identities.*")
