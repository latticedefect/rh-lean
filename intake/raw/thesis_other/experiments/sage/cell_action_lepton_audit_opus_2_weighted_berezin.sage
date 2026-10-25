# cell_action_lepton_audit_opus_2_weighted_berezin.sage (2026-09-06)
# Independent check of cell_action_lepton_audit.md, items 5 and 6.
# (5) The weighted local form.  Which metric G makes the Brandt matrix self-adjoint: G = D^-1 with
#     D = diag(monodromy weights) (the Brandt relation B D = D B^T, receipts 21, 45).  Then
#     S = G^{1/2} T G^{-1/2} is symmetric, det(I - uS) = det(I - uT), and with chi = G^{1/2} eta,
#     chibar = etabar G^{1/2},  chibar(I - uS)chi = etabar G(I - uT)eta.  The induced Berezin
#     measure (det G)^-1 detabar deta gives det(I - uT) exactly; the coordinate-fixed measure gives
#     an extra -log det G, independent of n at fixed G.  Checked at 167, 263, 349, exactly in u,
#     and the Grassmann Jacobian direction checked by an explicit exterior-algebra integral.
# (6) Metric-compatible transport Gdot = Omega^T G + G Omega with Omega = (1/2) G^-1 Gdot for
#     symmetric G, Gdot (symbolic, generic 3x3); the independence of the algebraic Ward condition
#     T(rho).1 = 3.1 (explicit counterexample with metric compatibility but no Ward); and the
#     two-site example G = diag(g1,g2), T = [[3-a, a],[(g1/g2)a, 3-(g1/g2)a]].
# output: _out/cell_action_lepton_audit_opus_2_weighted_berezin.{txt,json}
import json, os
from pathlib import Path
OUT = Path(__file__).resolve().parent/'_out'
if str(OUT).endswith('.sage.py/_out'): OUT = Path(__file__).resolve().parent.parent/'_out'
os.makedirs(str(OUT), exist_ok=True)
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))
rec = {}

# ---------------- (5) --------------------------------------------------------------------------
P("(5) THE WEIGHTED LOCAL FORM AND THE INDUCED BEREZIN MEASURE")
Ru.<u> = PolynomialRing(QQ)
res5 = {}
for p in (167, 263, 349):
    BM = BrandtModule(p); T = matrix(QQ, BM.hecke_matrix(2)); N = T.nrows()
    D = diagonal_matrix(QQ, list(BM.monodromy_weights()))
    G = D.inverse()
    P("  level %3d (N = %2d): monodromy weights %s" % (p, N, list(BM.monodromy_weights())))
    P("    Brandt relation B D = D B^T : %s" % bool(T*D == D*T.transpose()))
    P("    G = D^-1 : T^T G = G T : %s ; G symmetric positive definite : %s"
      % (bool(T.transpose()*G == G*T), bool(G.is_symmetric() and all(v > 0 for v in G.diagonal()))))
    RFq = RealField(240)
    Gh = diagonal_matrix(RFq, [RFq(v).sqrt() for v in G.diagonal()])
    Ghi = diagonal_matrix(RFq, [1/RFq(v).sqrt() for v in G.diagonal()])
    S = Gh*T.change_ring(RFq)*Ghi
    P("    S = G^{1/2} T G^{-1/2} symmetric : max |S - S^T| = %.2e"
      % max(abs(S[i, j] - S[j, i]) for i in range(N) for j in range(N)))
    lhs = (identity_matrix(Ru, N) - u*T.change_ring(Ru)).det()
    rhs = (G.change_ring(Ru)*(identity_matrix(Ru, N) - u*T.change_ring(Ru))).det()
    P("    det[G(I - uT)] == det G * det(I - uT) identically in u : %s ; det G = %s"
      % (bool(rhs == G.det()*lhs), G.det()))
    P("    so (det G)^-1 det[G(I-uT)] = det(I - uT) = det(I - uS) at u = 1/7 : |diff| = %.2e"
      % abs((identity_matrix(RFq, N) - RFq(1)/7*S).det() - RFq(lhs(QQ(1)/7))))
    P("    coordinate-fixed measure would give det G det(I - uT), i.e. + log det G in log Z and")
    P("    - log det G in the effective action; it is independent of n at fixed G (det G = %s)." % G.det())
    res5[str(p)] = {"detG": str(G.det()), "selfadjoint": bool(T.transpose()*G == G*T)}
P("  Grassmann Jacobian direction, checked explicitly (exterior algebra, N = 3):")
N = 3
Ke = matrix(QQ, [[2, 1, 0], [1, 3, 1], [0, 1, 5]])
M = matrix(QQ, [[1, 2, 0], [0, 1, 3], [1, 0, 1]])
Ext = ExteriorAlgebra(QQ, ['c%d' % i for i in range(N)] + ['d%d' % i for i in range(N)])
gg = Ext.gens(); ch = gg[:N]; cb = gg[N:]
def berezin(Km):
    Q = sum(cb[i]*Km[i, j]*ch[j] for i in range(N) for j in range(N))
    top = (-1)**N*Q**N/factorial(N)
    mc = top.monomial_coefficients()
    return list(mc.values())[0] if mc else 0
P("    int dchibar dchi exp(-chibar K chi) top coefficient = %s ; det K = %s" % (berezin(Ke), Ke.det()))
P("    with chi = M eta, chibar = etabar M: kernel becomes M^T K M, det = det(M)^2 det K = %s"
  % (M.det()**2*Ke.det()))
P("    int dchibar dchi = (det M)^-2 int detabar deta, so the two integrals agree: %s"
  % bool(berezin(M.transpose()*Ke*M)/M.det()**2 == berezin(Ke)))
P()

# ---------------- (6) --------------------------------------------------------------------------
P("(6) METRIC-COMPATIBLE TRANSPORT AND THE SEPARATE WARD CONDITION")
gv = [var('g%d%d' % (i, j)) for i in range(3) for j in range(3)]
Gs = matrix(SR, 3, 3, lambda i, j: var('g%d' % min(i*3+j, j*3+i)))
Gs = matrix(SR, [[var('a11'), var('a12'), var('a13')],
                 [var('a12'), var('a22'), var('a23')],
                 [var('a13'), var('a23'), var('a33')]])
Gd = matrix(SR, [[var('b11'), var('b12'), var('b13')],
                 [var('b12'), var('b22'), var('b23')],
                 [var('b13'), var('b23'), var('b33')]])
Om = Gs.inverse()*Gd/2
resid = (Om.transpose()*Gs + Gs*Om - Gd).simplify_full()
P("  Omega = (1/2) G^-1 Gdot with G, Gdot symmetric: Omega^T G + G Omega - Gdot = %s"
  % ("0 (identically)" if all(z == 0 for z in resid.list()) else resid))
P("  counterexample separating the two conditions (metric compatibility does NOT force Ward):")
Gc = diagonal_matrix(QQ, [1, 2, 3])
Tc = matrix(QQ, [[1, 1, 1], [QQ(1)/2, 2, 1], [QQ(1)/3, QQ(2)/3, 0]])
P("    G = diag(1,2,3) ; T = %s" % Tc.list())
P("    T^T G = G T : %s ; T.1 = %s (not 3.1)" % (bool(Tc.transpose()*Gc == Gc*Tc), (Tc*vector(QQ, [1,1,1])).list()))
P("    so self-adjointness for G is independent of the row-sum identity T.1 = 3.1.")
P()
g1, g2, a, uv = var('g1 g2 a uv')
G2 = diagonal_matrix(SR, [g1, g2])
T2 = matrix(SR, [[3 - a, a], [(g1/g2)*a, 3 - (g1/g2)*a]])
I2 = identity_matrix(SR, 2); one2 = vector(SR, [1, 1])
P("  two-site example G = diag(g1,g2), T = [[3-a, a], [(g1/g2)a, 3-(g1/g2)a]]:")
P("    T.1 = 3.1 : %s" % bool((T2*one2 - 3*one2).simplify_full().is_zero()))
P("    T^T G = G T : %s" % bool((T2.transpose()*G2 - G2*T2).simplify_full().is_zero()))
P("    det[G(I-uT)] - det G det(I-uT) = %s" % ((G2*(I2 - uv*T2)).det() - G2.det()*(I2 - uv*T2).det()).simplify_full())
P("    (I - uT).1 = (1-3u).1 : %s" % bool(((I2 - uv*T2)*one2 - (1 - 3*uv)*one2).simplify_full().is_zero()))
P("    the Ward eigenvalue of (1-3u)I + u(3I-T) is also 1-3u : %s"
  % bool(((((1 - 3*uv)*I2 + uv*(3*I2 - T2))*one2) - (1 - 3*uv)*one2).simplify_full().is_zero()))
P("    determinant force from the Eisenstein mode: d/du log(1-3u) = -3/(1-3u), i.e. the response")
P("    3u/(1-3u) in the n coordinate; the lepton trace uses the full spectrum, so it is included.")
P("  moving frame: with G(rho) and the orthonormal Ward vector G^{1/2}.1, metric compatibility")
P("    accounts for the moving basis and the Jacobian, but T(rho).1 = 3.1 must be imposed or")
P("    preserved separately -- verified by the counterexample above.")

rec["level_data"] = res5
json.dump(rec, open(str(OUT/"cell_action_lepton_audit_opus_2_weighted_berezin.json"), "w"), indent=1)
open(str(OUT/"cell_action_lepton_audit_opus_2_weighted_berezin.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/cell_action_lepton_audit_opus_2_weighted_berezin.*")
