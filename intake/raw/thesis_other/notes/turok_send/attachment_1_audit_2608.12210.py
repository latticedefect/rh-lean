"""Internal-consistency audit of arXiv:2608.12210v1 (Anderson-Bateman-Herzog-Turok), eqs (6.4)-(6.21).
Run: sage -python 2608.12210_audit.py    (2026-08-29)
Checks: (A) Ward identity delta_sigma = delta_1 = delta_2 on lambda4 = -lambda3^2/2, lambda3 = -lambda  [their (6.19)]
        (B) beta_3, beta_4, gamma_sigma rebuilt from the simple poles [their (6.13)-(6.15)]
        (C) MS-bar pole recursion  D L_{k+1} = sum_j betahat_j d_j L_k  for the 1/eps^2, 1/eps^3 terms of log Z
        (D) trajectory preservation beta_4 + lambda3*beta_3 = 0 on the perfect-square line
        (E) all of (A)-(D) again with two sign corrections applied: (6.12) lambda4^3/eps^2 term, (6.14) two-loop lambda4^3 term
Coefficients transcribed from the PDF text layer (pdftotext), p.16-17."""
from sympy import symbols, Rational as R, zeta, expand, Poly, diff, simplify
l3, l4, e, lam = symbols('lambda3 lambda4 epsilon lambda'); z3 = zeta(3)

def counterterms(fix_612=False):
    s612 = +1 if fix_612 else -1   # sign in front of 5600/(27 eps^2) inside the lambda4^3 bracket of (6.12)
    ds = {1: R(10)/e*l3**2,
          2: (R(530,9)/e - R(100)/e**2)*l3**4 + (R(520,9)/e - R(200)/e**2)*l3**2*l4,
          3: (R(544,3)*z3/e + R(9766,9)/e - R(5300,3)/e**2 + R(5000,3)/e**3)*l3**6
             + (R(128)*z3/e + R(525352,243)/e - R(114400,27)/e**2 + R(16000,3)/e**3)*l3**4*l4
             + (R(128,3)*z3/e + R(208844,243)/e - R(48800,27)/e**2 + R(4000)/e**3)*l3**2*l4**2
             + R(320,3)/e*l4**3}
    d1 = {1: -R(20)/e*l4,
          2: -(R(760,9)/e - R(200)/e**2)*l3**2*l4 - (R(440,9)/e - R(400)/e**2)*l4**2,
          3: -(R(1088,3)*z3/e + R(47696,27)/e - R(26800,9)/e**2 + R(10000,3)/e**3)*l3**4*l4
             - (R(256)*z3/e + R(761984,243)/e - R(171200,27)/e**2 + R(32000,3)/e**3)*l3**2*l4**2
             - (R(256,3)*z3/e + R(206728,243)/e - R(42400,27)/e**2 + R(8000)/e**3)*l4**3}
    d2 = {1: -R(20)/e*l4,
          2: -(R(520,9)/e - R(200)/e**2)*l3**2*l4 + (R(40,9)/e + R(400)/e**2)*l4**2,
          3: -(R(1088,3)*z3/e + R(12592,9)/e - R(7600,3)/e**2 + R(10000,3)/e**3)*l3**4*l4
             - (R(256)*z3/e + R(527504,243)/e - R(123200,27)/e**2 + R(32000,3)/e**3)*l3**2*l4**2
             - (R(256,3)*z3/e + R(94888,243)/e + s612*R(5600,27)/e**2 + R(8000)/e**3)*l4**3}
    return ds, d1, d2

def printed_betas(fix_614=False):
    s614 = -1 if fix_614 else +1   # sign of the two-loop lambda4^3 term inside the bracket of (6.14)
    b3 = -(20*l3*l4 + 15*l3**3) - (R(880,9)*l3*l4**2 + R(3080,9)*l3**3*l4 + R(530,3)*l3**5) \
         - ((R(245608,81)+256*z3)*l3*l4**3 + (R(1075250,81)+960*z3)*l3**3*l4**2 + (R(405764,27)+1664*z3)*l3**5*l4 + (816*z3+4883)*l3**7)
    b4 = -(20*l3**2*l4 + 20*l4**2) - (R(2120,9)*l3**4*l4 + R(1040,3)*l3**2*l4**2 + s614*R(80,9)*l4**3) \
         - ((R(19532,3)+1088*z3)*l3**6*l4 + (R(1390688,81)+1856*z3)*l3**4*l4**2 + (R(315064,27)+1024*z3)*l3**2*l4**3 + (R(146728,81)+256*z3)*l4**4)
    g = -5*l3**2 - (R(530,9)*l3**4 + R(520,9)*l3**2*l4) - (272*z3 + R(4883,3))*l3**6 - (192*z3 + R(262676,81))*l3**4*l4 - (64*z3 + R(104422,81))*l3**2*l4**2 - 160*l4**3
    return b3, b4, g

PS = {l3: -lam, l4: -lam**2/2}
target619 = R(10)/e*lam**2 + R(30)/e*lam**4 + R(128)*z3/e*lam**6 + R(617,3)/e*lam**6 - R(100)/e**2*lam**6
def loops(m):
    (a,b), = Poly(m, l3, l4).monoms(); return R(a+2*b,2)
def trunc(x, maxl=3):
    x = expand(x); out = 0
    for t in x.as_ordered_terms():
        c, m = t.as_independent(l3, l4)
        if m == 1 or loops(m) <= maxl: out += t
    return expand(out)
def logZ(d):
    s = sum(d.values()); return trunc(s - s**2/2 + s**3/3)
def pole(L, k):
    L = expand(L); out = 0
    for t in L.as_ordered_terms():
        if t.as_powers_dict().get(e, 0) == -k: out += t*e**k
    return expand(out)
D = lambda f: expand(R(1,2)*l3*diff(f,l3) + l4*diff(f,l4))
def Dinv(f):
    f = expand(f); out = 0
    for t in f.as_ordered_terms():
        c, m = t.as_independent(l3, l4); (a,b), = Poly(m, l3, l4).monoms(); out += t/(R(a,2)+b)
    return expand(out)
def low(expr, maxdeg):
    return sum(c*lam**m for (m,), c in Poly(expand(expr), lam).terms() if m <= maxdeg)

for label, fix in (("AS PRINTED", False), ("WITH (6.12) AND (6.14) SIGN CORRECTIONS", True)):
    print("="*78); print(label); print("="*78)
    ds, d1, d2 = counterterms(fix_612=fix)
    p3, p4, pg = printed_betas(fix_614=fix)
    print("(A) Ward identity on the PS trajectory, residual vs (6.19):")
    for n, d in (("delta_sigma", ds), ("delta_1", d1), ("delta_2", d2)):
        print(f"    {n:12s} - (6.19) =", simplify(expand(sum(d.values()).subs(PS)) - target619))
    Ls, L1, L2 = logZ(ds), logZ(d1), logZ(d2)
    L3, L4 = expand(L1 - R(3,2)*Ls), expand(L2 - 2*Ls)
    bh3, bh4, gam = expand(l3*D(pole(L3,1))), expand(l4*D(pole(L4,1))), expand(-R(1,2)*D(pole(Ls,1)))
    print("(B) betas/gamma from simple poles minus printed:")
    print("    beta_3  :", simplify(expand(bh3 - p3)))
    print("    beta_4  :", simplify(expand(bh4 - p4)))
    print("    gamma   :", simplify(expand(gam - pg)))
    print("(C) pole recursion (betas from simple poles), paper minus predicted:")
    for n, L in (("log Z_sigma", Ls), ("log Z_1", L1), ("log Z_2", L2)):
        pred2 = Dinv(trunc(bh3*diff(pole(L,1), l3) + bh4*diff(pole(L,1), l4)))
        pred3 = Dinv(trunc(bh3*diff(pred2, l3) + bh4*diff(pred2, l4)))
        print(f"    {n:12s} 1/eps^2:", simplify(expand(pole(L,2) - pred2)), "   1/eps^3:", simplify(expand(pole(L,3) - pred3)))
    print("(D) trajectory preservation, beta_4 + lambda3*beta_3 on PS (orders <= lambda^8):")
    print("    printed betas :", simplify(low((p4 + l3*p3).subs(PS), 8)))
    print("    derived betas :", simplify(low((bh4 + l3*bh3).subs(PS), 8)))
    print("    beta_lambda   :", Poly(expand((-p3).subs(PS)), lam).as_expr())
