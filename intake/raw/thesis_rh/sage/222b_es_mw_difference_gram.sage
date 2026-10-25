"""
222b_es_mw_difference_gram.sage (2026-08-24) — recover the GEOMETRIC
Mordell-Weil Gram of the tall pencil by difference quotients across
fibers of distinct height (kills Silverman's O(1)), test E8 (qfisom),
then the Elser-Sloane golden fold on the result.
"""
import json, os
import numpy as np
os.makedirs("_out", exist_ok=True)
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
pts = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
P9 = (QQ(10849624667)/1590258029, QQ(9492212801)/1590258029)
M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
K = M.right_kernel().basis()
F = sum(K[0][i]*mons[i] for i in range(10)); G = sum(K[1][i]*mons[i] for i in range(10))
def gram_at(u,v):
    phi = EllipticCurve_from_cubic(u*F+v*G,[pts[0][0],pts[0][1],1],morphism=True)
    E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
    Qm = [im(phi([p[0],p[1],1])) for p in pts[1:]] + [im(phi([P9[0],P9[1],1]))]
    return matrix(RealField(200), Em.height_pairing_matrix(Qm, precision=250))
# fibers with growing height: (1,1), (1,17), (1,289)? big v = big coefficients; moderate ladder:
fibs = [(1,1),(1,13),(1,101)]
Hs = [gram_at(u,v) for (u,v) in fibs]
hts = [float(mlog := 0) for _ in fibs]
from math import log as _log
hts = [_log(max(abs(u),abs(v))+1.0)+1.0 for (u,v) in fibs]   # crude height of t; slope fit below is per-entry so ok
print("fibers computed", flush=True)
# per-entry least squares: H_k[i,j] = slope[i,j]*h_k + c[i,j]; use the two extreme fibers for slope
S12 = (Hs[2]-Hs[0])/(hts[2]-hts[0])
S23 = (Hs[2]-Hs[1])/(hts[2]-hts[1])
dev = max(abs(S12[i][j]-S23[i][j]) for i in range(8) for j in range(8))
print("slope consistency dev = %s" % RealField(30)(dev), flush=True)
Ggeom = S12
# normalize: geometric E8 pairing should be RATIONAL with bounded denominators; scale by det^(1/8)
d = Ggeom.det()
print("det slope-gram = %s" % RealField(30)(d), flush=True)
if d > 0:
    c = d^(QQ(1)/8)
    G8 = Ggeom/c
    Grnd = matrix(QQ, 8, 8, [QQ(int((24*G8[i][j]).round()))/24 for i in range(8) for j in range(8)])
    err = max(abs(G8[i][j]-Grnd[i][j]) for i in range(8) for j in range(8))
    print("rational rounding (denom 24) err = %s" % RealField(30)(err), flush=True)
    print(Grnd, flush=True)
json.dump({"fibers":[[int(a),int(b)] for a,b in fibs], "slope_dev": float(dev), "det": float(d)},
          open("_out/222b_es_mw_difference_gram.json","w"))
print("222b DONE", flush=True)
