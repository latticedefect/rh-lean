"""
222_elser_sloane_on_mordell_weil.sage (2026-08-24)

The Elser-Sloane projection applied to the Mordell-Weil lattice of the
short-P9 pencil (receipt 219b config). Steps: 8-section height Gram at
fiber (1,1) (precision 200) -> scale-normalize -> LLL -> integrality /
E8 isometry test (pari qfisom) -> Coxeter-element golden fold on the
recovered E8 -> shell split of the 240 minimal vectors + the 8 base
sections' parallel/perp norms.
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
phi_map = EllipticCurve_from_cubic(F+G,[pts[0][0],pts[0][1],1],morphism=True)
E = phi_map.codomain(); Em = E.minimal_model(); im = E.isomorphism_to(Em)
Qm = [im(phi_map([p[0],p[1],1])) for p in pts[1:]] + [im(phi_map([P9[0],P9[1],1]))]
H = Em.height_pairing_matrix(Qm, precision=250)
Hn = matrix(RealField(200), H)
detH = Hn.det()
assert detH > 1e-6, "singular Gram: det=%s" % detH
c = detH^(QQ(1)/8)          # if lattice is unimodular-after-scaling, H/c has det 1
G8 = Hn/c
print("det(H) = %s ; scale c = det^(1/8) = %s" % (detH.n(30), c.n(30)), flush=True)
# LLL-reduce the quadratic form numerically: round a large multiple, use qflllgram
S = 10^12
Gint = matrix(ZZ, 8, 8, [(S*G8[i][j]).round() for i in range(8) for j in range(8)])
U = pari(Gint).qflllgram()
U = matrix(ZZ, U).transpose()   # pari returns columns
Gred = U*G8*U.transpose() if False else (U.transpose()*G8*U if False else matrix(RealField(200), (matrix(QQ,U).transpose()*G8*matrix(QQ,U))))
# careful: qflllgram returns T with T~ * G * T reduced; sage-pari orientation:
T = matrix(ZZ, pari(Gint).qflllgram())
Gred = (T.transpose()*G8*T)
Grnd = matrix(ZZ, 8, 8, [Gred[i][j].round() for i in range(8) for j in range(8)])
err = max(abs(Gred[i][j]-Grnd[i][j]) for i in range(8) for j in range(8))
print("reduced Gram (rounded):"); print(Grnd)
print("max rounding error = %s" % RealField(30)(err), flush=True)
even = all(Grnd[i][i] % 2 == 0 for i in range(8))
detG = Grnd.det()
print("even diagonal: %s ; det = %s" % (even, detG), flush=True)
# E8 gram (Cartan matrix of E8 = gram of root basis)
E8gram = matrix(ZZ, CartanMatrix(['E',8]))
iso = pari(Grnd).qfisom(pari(E8gram)) if detG == 1 and even and err < 0.01 else None
isoU = None
if iso:
    isoU = matrix(ZZ, iso)
    chk = isoU.transpose()*E8gram*isoU == Grnd
    print("qfisom: ISOMETRIC to E8 = True ; check = %s" % chk, flush=True)
else:
    print("qfisom skipped/failed (det=%s even=%s err=%s)" % (detG, even, RealField(30)(err)), flush=True)
out = {"det_H": float(detH), "scale": float(c), "gram_reduced": [[int(Grnd[i][j]) for j in range(8)] for i in range(8)],
       "rounding_err": float(err), "even": bool(even), "det": int(detG), "e8_isometric": bool(iso is not None)}
if isoU is not None:
    # Coxeter golden fold on abstract E8: build Coxeter element in root basis, get eigenplanes
    W = WeylGroup(['E',8])
    cox = W.coxeter_element().matrix()      # acts on the root space (8x8 over QQ)
    ev = cox.charpoly().roots(CyclotomicField(30))
    # parallel space: exponents {1,29} and {11,19} -> eigenvalues zeta^{1,29,11,19}
    z30 = CyclotomicField(30).gen()
    par_exps = [1,29,11,19]; perp_exps = [7,23,13,17]
    Vc = (CyclotomicField(30))^8
    coxC = cox.change_ring(CyclotomicField(30))
    par_vecs = []; perp_vecs = []
    for e_ in par_exps: par_vecs += (coxC - z30^e_).right_kernel().basis()
    for e_ in perp_exps: perp_vecs += (coxC - z30^e_).right_kernel().basis()
    # build real projector onto parallel space numerically
    CC50 = ComplexField(200)
    emb = CyclotomicField(30).embeddings(CC50)[0]
    Pv = matrix(CC50, [[emb(v[j]) for j in range(8)] for v in par_vecs])
    # projector via least squares: P = A^* (A A^*)^{-1} A with rows = parallel eigvecs
    Ax = Pv
    Pproj = Ax.conjugate_transpose() * (Ax * Ax.conjugate_transpose())^(-1) * Ax
    # sections' coordinates in root basis: v_i = i-th column of isoU^{-1}?? sections in reduced basis = identity;
    # reduced basis = T-transform of original sections; E8 root-basis coords of reduced basis = isoU
    # base sections (original Qm) in reduced basis: original gram G8; sections_orig = T^{-1} applied...
    Tinv = T.inverse()
    # each original section i = sum_j Tinv[j][i] * reduced_j ; in E8 root coords: coords_i = isoU * Tinv[:,i]
    # norms via E8gram bilinear; golden split via Pproj in an orthonormalization of the root basis:
    # build real gram-compatible inner product: for vectors a,b in root basis, <a,b> = a^T E8gram b.
    # ES split norms: need projector self-adjoint wrt E8gram; the Coxeter eigenplanes ARE orthogonal wrt it.
    rows = []
    for i in range(8):
        vi = (matrix(QQ,isoU)*matrix(QQ,Tinv)).column(i)
        viC = vector(CC50, [CC50(t) for t in vi])
        pv = Pproj * viC
        # norm wrt E8gram
        Egc = E8gram.change_ring(CC50)
        n_tot = (viC * Egc * viC).real()
        n_par = (pv.conjugate() * Egc * pv).real()
        rows.append({"section": int(i), "norm_total": float(n_tot), "norm_par": float(n_par),
                     "norm_perp": float(n_tot - n_par)})
        print("section %d: |v|^2=%.4f  par=%.4f  perp=%.4f  ratio par/perp=%.4f" %
              (i, n_tot, n_par, n_tot-n_par, n_par/(n_tot-n_par) if abs(n_tot-n_par)>1e-9 else float('inf')), flush=True)
    # shell split of the 240 minimal vectors
    sv = Grnd.__pari__().qfminim(2, 300)  # vectors of norm <= 2 in reduced gram... use E8gram directly
    E8p = pari(E8gram)
    mv = E8p.qfminim(2, 300)[2]
    shells = {}
    Egc = E8gram.change_ring(CC50)
    for k in range(mv.ncols()):
        v = vector(QQ, [QQ(mv[j,k]) for j in range(8)])
        vC = vector(CC50, [CC50(t) for t in v])
        pv = Pproj*vC
        npar = float((pv.conjugate()*Egc*pv).real())
        key = round(npar, 4)
        shells[key] = shells.get(key, 0) + 2   # qfminim returns half the vectors
    out["shells_par_norm"] = {str(k): v for k, v in sorted(shells.items())}
    out["sections_golden"] = rows
    print("shell split by |pi_par|^2 (240 minimal):", sorted(shells.items()), flush=True)
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump(out, open("_out/222_elser_sloane_on_mordell_weil.json","w"), indent=1, default=_conv)
print("222 DONE", flush=True)
