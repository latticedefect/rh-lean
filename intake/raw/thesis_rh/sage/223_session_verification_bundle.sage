"""
223_session_verification_bundle.sage (2026-08-24) — tracked rerun of the
2026-08-23/24 session's /tmp verifications: (A) Brandt-minus-Eisenstein =
CuspForms trace (conventions); (B) the rank-9 fiber (1:20) certification;
(C) short-config section ranks (the fourth generality class); (D) the
Shioda I+J frame check on the tall config. One receipt.
"""
import json, numpy as np
from math import log as mlog
out = {}
# (A)
A = []
for p in [11, 37, 101]:
    B = BrandtModule(p); S = CuspForms(Gamma0(p), 2)
    for n in [2,3,4,5,9,25]:
        if n % p: A.append(bool(ZZ(B.hecke_matrix(n).trace())-sigma(n,1) == ZZ(S.hecke_matrix(n).trace())))
out["A_conventions_all_ok"] = all(A); out["A_n"] = len(A)
print("A conventions:", sum(A), "/", len(A), flush=True)
R = PolynomialRing(QQ,'x,y,z'); x,y,z = R.gens()
mons = [x^3,x^2*y,x^2*z,x*y^2,x*y*z,x*z^2,y^3,y^2*z,y*z^2,z^3]
def pencil(pts):
    M = matrix(QQ,[[m(p[0],p[1],1) for m in mons] for p in pts])
    K = M.right_kernel().basis()
    return sum(K[0][i]*mons[i] for i in range(10)), sum(K[1][i]*mons[i] for i in range(10))
# (B) rank-9 fiber
ptsS = [(0,4),(-2,0),(4,-4),(4,-3),(-1,-4),(-2,5),(2,2),(-3,-3)]; P9S = (QQ(-26)/7, QQ(24)/7)
FS, GS = pencil(ptsS)
phi = EllipticCurve_from_cubic(FS+20*GS,[0,4,1],morphism=True)
E = phi.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
Qm = [im(phi([p[0],p[1],1])) for p in ptsS[1:]] + [im(phi([P9S[0],P9S[1],1]))]
found = list(Em.point_search(14))
sat, ind, reg = Em.saturation(Qm+[P for P in found], max_prime=10)
out["B_rank9"] = {"root_number": int(Em.root_number()), "n_found": len(found),
                  "sat_basis": len(sat), "regulator": float(RR(reg))}
print("B rank-9 fiber (1:20): sat basis", len(sat), "reg", RR(reg).n(20), flush=True)
# (C) short-config section ranks
ranksC = {}
for (u,v) in [(1,1),(1,3),(2,1)]:
    ph2 = EllipticCurve_from_cubic(u*FS+v*GS,[0,4,1],morphism=True)
    E2 = ph2.codomain(); Em2 = E2.minimal_model(); im2 = E2.isomorphism_to(Em2)
    Q2 = [im2(ph2([p[0],p[1],1])) for p in ptsS[1:]] + [im2(ph2([P9S[0],P9S[1],1]))]
    H2 = Em2.height_pairing_matrix(Q2, precision=150)
    ev = sorted([RR(e) for e in H2.eigenvalues()])
    ranksC["%d:%d"%(u,v)] = int(sum(1 for e in ev if e>1e-10))
out["C_short_section_ranks"] = ranksC
print("C short-config section ranks:", ranksC, flush=True)
# (D) I+J on tall config
ptsT = [(8,-6),(4,-1),(-6,4),(-2,8),(-8,1),(-1,-6),(7,5),(7,4)]
P9T = (QQ(10849624667)/1590258029, QQ(9492212801)/1590258029)
FT, GT = pencil(ptsT)
ph3 = EllipticCurve_from_cubic(FT+GT,[8,-6,1],morphism=True)
E3 = ph3.codomain(); Em3 = E3.minimal_model(); im3 = E3.isomorphism_to(Em3)
Q3 = [im3(ph3([p[0],p[1],1])) for p in ptsT[1:]] + [im3(ph3([P9T[0],P9T[1],1]))]
H3 = np.array([[float(RR(h)) for h in row] for row in Em3.height_pairing_matrix(Q3, precision=150)])
IJ = np.eye(8)+np.ones((8,8)); h = float((H3*IJ).sum()/(IJ*IJ).sum()); Rm = H3-h*IJ
out["D_IJ"] = {"h_fit": h, "residual_rowmax": [float(np.abs(Rm[i]).max()) for i in range(8)]}
print("D I+J: h =", round(h,3), "residual rows:", [round(float(np.abs(Rm[i]).max()),1) for i in range(8)], flush=True)
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump(out, open("_out/223_session_verification_bundle.json","w"), indent=1, default=_conv)
print("223 DONE", flush=True)
