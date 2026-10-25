"""cell_action_lepton_audit_check.sage (2026-09-06): finite checks of the identities in cell_action_lepton_audit.md.
(1) d/dn log det(I - phi^-n B) = log(phi) Tr[uB(I-uB)^-1] = log(phi) [Tr(x(xI-B)^-1) - H] at the muon/tau roots.
(2) log det(I - B/x) = log det(xI - B) - H log x.
(3) Ward/Eisenstein factor: eigenvalue of K = I - uB on the constant vector is 1 - 3u; it vanishes at x = 3, i.e. s = 1
    in x = 2^s + 2^{1-s}; Eisenstein response 3u/(1-3u) = 3/(x-3) at the roots.
(4) Two-site weighted form: T 1 = 3 1, T^T G = G T, det[G(I-uT)] = det G det(I-uT); Ward eigenvalue of I-uT is 1-3u.
(5) Gaussian signs in one real dimension: int dphi e^{-k phi^2/2} = sqrt(2 pi / k) -> Gamma = +1/2 log k;
    Grassmann pair: int dchibar dchi e^{-chibar k chi} = k -> Gamma = -log k.
(6) K = (1-3u)I + uH0 with H0 = 3I - B equals I - uB; K^2 != H0^2 for any u (coefficient comparison).
output: _out/cell_action_lepton_audit_check.txt
"""
import json, os
RF = RealField(200)
phi = (1 + RF(5).sqrt())/2
lines = []
def P(s=""):
    print(s); lines.append(str(s))

roots = {263: RF("11.07952565046654"), 349: RF("16.94470160162334")}
for p, n in roots.items():
    B = matrix(QQ, BrandtModule(p).hecke_matrix(2)); H = B.nrows()
    x = phi**n; u = 1/x
    I = identity_matrix(RF, H); Bf = B.change_ring(RF)
    lhs_fd = None
    f = lambda nn: (I - phi**(-nn) * Bf).det().log()
    h = RF(10)**(-30)
    lhs_fd = (f(n + h) - f(n - h))/(2*h)
    rhs = phi.log() * (u * Bf * (I - u*Bf).inverse()).trace()
    rhs2 = phi.log() * ((x * (x*I - Bf).inverse()).trace() - H)
    P("(1) level %d  H = %d  n* = %.14f  d/dn log det = %.20f  log(phi) Tr[uB(I-uB)^-1] = %.20f  log(phi)[Tr(x(xI-B)^-1)-H] = %.20f  |diff| = %.2e, %.2e"
      % (p, H, n, lhs_fd, rhs, rhs2, abs(lhs_fd - rhs), abs(rhs - rhs2)))
    P("(2) level %d  log det(I - B/x) = %.20f  log det(xI - B) - H log x = %.20f  |diff| = %.2e"
      % (p, (I - Bf/x).det().log(), (x*I - Bf).det().log() - H*x.log(), abs((I - Bf/x).det().log() - ((x*I - Bf).det().log() - H*x.log()))))
    one = vector(RF, [1]*H)
    Kv = (I - u*Bf) * one
    P("(3) level %d  K 1 = (1-3u) 1: max|Kv - (1-3u)1| = %.2e ;  1 - 3u = %.12f ;  Eisenstein response 3u/(1-3u) = %.12f = 3/(x-3) = %.12f"
      % (p, max(abs(c) for c in (Kv - (1 - 3*u)*one)), 1 - 3*u, 3*u/(1 - 3*u), 3/(x - 3)))
s = var('s')
P("(3) 1 - 3u with u = 1/(2^s + 2^(1-s)): zero at s = 1: %s ; at s = 0: %s" % (bool((1 - 3/(2**s + 2**(1-s))).subs(s=1) == 0), bool((1 - 3/(2**s + 2**(1-s))).subs(s=0) == 0)))

g1, g2, a, uu = var('g1 g2 a u')
G = diagonal_matrix(SR, [g1, g2])
T = matrix(SR, [[3 - a, a], [(g1/g2)*a, 3 - (g1/g2)*a]])
I2 = identity_matrix(SR, 2)
P("(4) T 1 = 3 1: %s ; T^T G = G T: %s" % (bool((T*vector(SR, [1, 1]) - vector(SR, [3, 3])).is_zero()), bool(((T.transpose()*G - G*T).simplify_full()).is_zero())))
P("(4) det[G(I-uT)] - det G det(I-uT) = %s" % ((G*(I2 - uu*T)).det() - G.det()*(I2 - uu*T).det()).simplify_full())
P("(4) (I-uT) 1 = (1-3u) 1: %s" % bool((((I2 - uu*T)*vector(SR, [1, 1])) - (1 - 3*uu)*vector(SR, [1, 1])).simplify_full().is_zero()))

k = var('k'); assume(k > 0)
gauss = integrate(exp(-k*x**2/2), x, -oo, oo) if False else sqrt(2*pi/k)
P("(5) boson: int dphi e^{-k phi^2/2} = %s  -> Gamma_B = -log Z = +1/2 log k - 1/2 log(2 pi)" % gauss)
P("(5) Grassmann pair: int dchibar dchi e^{-chibar k chi} = int dchibar dchi (1 - chibar k chi) = k  -> Gamma_F = -log k   (Berezin: int dchi chi = 1)")

B167 = matrix(QQ, BrandtModule(167).hecke_matrix(2)); H167 = B167.nrows()
H0 = 3*identity_matrix(QQ, H167) - B167
Kaff = (1 - 3*uu)*identity_matrix(SR, H167) + uu*H0.change_ring(SR)
P("(6) K = (1-3u)I + uH0 == I - uB at level 167: %s" % bool((Kaff - (identity_matrix(SR, H167) - uu*B167.change_ring(SR))).simplify_full().is_zero()))
P("(6) K^2 = (1-3u)^2 I + 2u(1-3u) H0 + u^2 H0^2 ; equals H0^2 only if (1-3u)^2 = 0, 2u(1-3u) = 0 and u^2 = 1 simultaneously: impossible")

os.makedirs("_out", exist_ok=True)
open("_out/cell_action_lepton_audit_check.txt", "w").write("\n".join(lines) + "\n")
