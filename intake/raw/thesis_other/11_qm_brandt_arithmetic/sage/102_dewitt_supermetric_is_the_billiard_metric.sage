# 102_dewitt_supermetric_is_the_billiard_metric.sage  (2026-09-05)
# Hartnoll-Yang eq. (3): beta_1 = e^T x/(sqrt2 y), beta_2 = e^T (1-x)/(sqrt2 y), beta_3 = e^T (x(x-1)+y^2)/(sqrt2 y)
# (as transcribed in receipt 83).  The DeWitt supermetric of general relativity on diagonal metrics
# g = diag(e^{2 beta_i}) is, up to a positive constant,  G(dbeta, dbeta) = sum dbeta_i^2 - (sum dbeta_i)^2
# (signature (-,+,+); the volume direction is timelike).  Checked here:
#   (1) G(beta, beta) = -e^{2T}: the (x, y) slice is the unit hyperboloid of the DeWitt metric, scaled by e^T.
#   (2) the pullback of G in coordinates (T, x, y) is e^{2T} ( -dT^2 + (dx^2 + dy^2)/y^2 ): Milne form,
#       the spatial slice carries the Poincare metric of H^2.  So the hyperbolic plane of the billiard is the
#       DeWitt supermetric's unit hyperboloid, and PSL_2(Z) acts on it by isometries of that metric.
#   (3) the symmetry walls beta_i = beta_j are geodesics of G (fixed sets of isometric reflections): checked as
#       the reflections x -> 1-x and (x,y) -> (x,y)/(x^2+y^2) preserving the pullback metric.
#   (4) the DeWitt Laplacian on the slice is the hyperbolic Laplacian y^2(d_x^2 + d_y^2) (Hartnoll's WDW operator);
#       on the (q+1)-regular tree the analogous operator is (q+1) - A, whose level-167 quotient is H = 3I - B_2(167)
#       (receipt 97 for the spectral-parameter dictionary).  Data only.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
T, x, y = var('T x y')
assume(y > 0)
b = [exp(T)*x/(sqrt(2)*y), exp(T)*(1-x)/(sqrt(2)*y), exp(T)*(x*(x-1)+y^2)/(sqrt(2)*y)]
# (1)
Q = sum(bi^2 for bi in b) - (sum(b))^2
print("(1) G(beta,beta) = sum beta_i^2 - (sum beta_i)^2 =", Q.simplify_full().factor())
rec["G_beta_beta"] = str(Q.simplify_full().factor())
# (2) pullback: dbeta_i = d_T beta_i dT + d_x beta_i dx + d_y beta_i dy
coords = [T, x, y]
J = matrix([[diff(bi, c) for c in coords] for bi in b])          # 3x3, rows = beta_i, cols = (T,x,y)
Gd = matrix(SR, 3, 3, lambda i,j: (1 if i==j else 0) - 1)        # DeWitt: delta_ij - 1
g = (J.transpose()*Gd*J).simplify_full()                          # pullback metric in (T,x,y)
for i in range(3):
    for j in range(3):
        g[i,j] = g[i,j].simplify_full().factor()
print("(2) pullback metric in (T, x, y):")
print("    g_TT =", g[0,0], "  g_xx =", g[1,1], "  g_yy =", g[2,2])
print("    g_Tx =", g[0,1], "  g_Ty =", g[0,2], "  g_xy =", g[1,2])
target = diagonal_matrix(SR, [-exp(2*T), exp(2*T)/y^2, exp(2*T)/y^2])
print("    equals e^{2T}( -dT^2 + (dx^2+dy^2)/y^2 ) :", all((g[i,j]-target[i,j]).simplify_full() == 0 for i in range(3) for j in range(3)))
rec["pullback_is_milne_over_H2"] = bool(all((g[i,j]-target[i,j]).simplify_full() == 0 for i in range(3) for j in range(3)))
# (3) the two symmetry-wall reflections are isometries of the slice metric (dx^2+dy^2)/y^2
def pull_slice(fx, fy):
    Jf = matrix([[diff(fx, x), diff(fx, y)], [diff(fy, x), diff(fy, y)]])
    gs = diagonal_matrix(SR, [1/fy^2, 1/fy^2])
    return (Jf.transpose()*gs*Jf).simplify_full()
g0 = diagonal_matrix(SR, [1/y^2, 1/y^2])
r1 = pull_slice(1 - x, y)                                  # beta_1 <-> beta_2 : x -> 1 - x
r2 = pull_slice(x/(x^2+y^2), y/(x^2+y^2))                  # beta_2 <-> beta_3 : inversion in the unit circle
print("(3) x -> 1-x isometry:", all((r1[i,j]-g0[i,j]).simplify_full()==0 for i in range(2) for j in range(2)),
      "  inversion in |tau|=1 isometry:", all((r2[i,j]-g0[i,j]).simplify_full()==0 for i in range(2) for j in range(2)))
# the reflections permute the betas
b_ref1 = [bi.subs(x == 1 - x) for bi in b]
print("    x -> 1-x sends (b1,b2,b3) -> (b2,b1,b3):", [ bool((b_ref1[0]-b[1]).simplify_full()==0), bool((b_ref1[1]-b[0]).simplify_full()==0), bool((b_ref1[2]-b[2]).simplify_full()==0) ])
xs, ys = x/(x^2+y^2), y/(x^2+y^2)
b_ref2 = [bi.subs({x: xs, y: ys}) for bi in b]
print("    inversion sends (b1,b2,b3) -> (b1,b3,b2):", [ bool((b_ref2[0]-b[0]).simplify_full()==0), bool((b_ref2[1]-b[2]).simplify_full()==0), bool((b_ref2[2]-b[1]).simplify_full()==0) ])
rec["reflections"] = {"x_to_1mx_swaps_12": bool((b_ref1[0]-b[1]).simplify_full()==0 and (b_ref1[1]-b[0]).simplify_full()==0),
                      "inversion_swaps_23": bool((b_ref2[1]-b[2]).simplify_full()==0 and (b_ref2[2]-b[1]).simplify_full()==0)}
# (4) Laplace-Beltrami of the slice metric acting on a test function
f = function('f')(x, y)
lap = y^2*(diff(f, x, 2) + diff(f, y, 2))
print("(4) slice Laplacian = y^2 (f_xx + f_yy) (hyperbolic Laplacian; Maass eigenvalue 1/4 + t^2).")
print("    tree side: Delta = (q+1) - A on the (q+1)-regular tree; level-167 quotient H = 3I - B_2(167);")
print("    dictionary (receipt 97): lambda = 2 sqrt q cos(t log q)  <->  1/4 + t^2 ; photon at s in {0,1} <-> the constant function.")
with open(os.path.join(OUT, "102_dewitt_supermetric_is_the_billiard_metric.json"), "w") as fh: json.dump(rec, fh, indent=1)
