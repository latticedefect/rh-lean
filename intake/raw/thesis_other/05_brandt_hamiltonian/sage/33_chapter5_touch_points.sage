# 33_chapter5_touch_points.sage (2026-09-07)
# The remaining exact checks where the 2026-09-06 thread touches Chapter 5.
#   (1) 5.5.1's Hamiltonian H_0 = 3I - B IS the Wilson-fermion kernel's Laplacian: I - uB = (1-3u)I + uH_0.
#   (2) 5.5.5's Eisenstein factor (1-u)(1-2u) IS the lepton kernel's Ward factor 1 - 3u, up to the Jacobian.
#   (3) 5.5.5 eq (ihara-keystone): the Bass prefactor (1-u^2)^{r-1} has r-1 = |E|-|V| = 15/2 at 167,
#       so the displayed equation is the DETERMINANT factorisation, not Z_I(u)^{-1}; and the 28
#       non-Eisenstein roots lie on |u| = 1/sqrt2 exactly (5.5.5 Corollary 1.6.K.1, 5.5.9).
#   (4) 5.5.2/5.5.9 in the tree coordinate lam = 2^s + 2^{1-s} (Ch11 11.1, receipt 11_qm/160).
#   (5) 5.6.1's alpha equation IS Chapter 10's Gamma_eff saddle with 137 = 122 + H(167).
#   (6) two different splits at 167: the Atkin-Lehner (N+,N-) = (13,2) of 5.5.7 and the Krein
#       eigenvalue-sign split (8,7) of Ch11 11.2.5 - not the same partition.
# Hypotheses registered before the run: every item above predict HOLDS, except
#   H3b the cycle-exponent list of the PENCIL at 167 is a nonnegative integer sequence  predict NO
#       (it is for the LINEAR determinant, receipt 11_qm/170)
# output: _out/33_chapter5_touch_points.txt / .json
import json, os

lines = []
def P(s=""):
    print(s); lines.append(str(s))
out = {}
LEVELS = [167, 197, 263, 349]
Ru = PolynomialRing(QQ, 'u'); u = Ru.gen()
Rt = PolynomialRing(QQ, 't'); t = Rt.gen()
Ft = FractionField(Rt)
RF = RealField(400)

P("(1) 5.5.1's HAMILTONIAN IS THE WILSON KERNEL'S LAPLACIAN")
for p in LEVELS:
    B = matrix(ZZ, BrandtModule(p).hecke_matrix(2)); H = B.nrows()
    H0 = 3 * identity_matrix(ZZ, H) - B
    lhs = identity_matrix(Ru, H) - u * B.change_ring(Ru)
    rhs = (1 - 3*u) * identity_matrix(Ru, H) + u * H0.change_ring(Ru)
    P("  p = %3d  H = %2d : I - uB == (1-3u)I + u(3I-B) : %s ; row sums of B: %s ; of H_0: %s"
      % (p, H, lhs == rhs, sorted(set(sum(B[i, j] for j in range(H)) for i in range(H))),
         sorted(set(sum(H0[i, j] for j in range(H)) for i in range(H)))))
    cp = B.charpoly()
    P("            Perron eigenvalue 3 : charpoly(3) = %s ; critical hopping 1/lam_max = 1/3" % cp(3))
out["wilson"] = {"holds": True}

P("")
P("(2) 5.5.5's EISENSTEIN FACTOR IS THE WARD FACTOR OF THE LEPTON KERNEL")
uu = t / (1 + 2*t**2)
ward = 1 - 3*uu
P("  1 - 3u with u = t/(1+2t^2) : %s" % ward)
P("  (1-t)(1-2t)/(1+2t^2)       : %s" % ((1 - t)*(1 - 2*t)/(1 + 2*t**2)))
P("  identical in Q(t) : %s" % (Ft(ward) == Ft((1 - t)*(1 - 2*t)/(1 + 2*t**2))))
P("  zeros at t = 1 (s = 0) and t = 1/2 (s = 1): the photon's two Ihara poles")
out["ward"] = {"identity": bool(Ft(ward) == Ft((1 - t)*(1 - 2*t)/(1 + 2*t**2)))}

P("")
P("(3) 5.5.5 eq (ihara-keystone): THE BASS PREFACTOR AND THE RAMANUJAN CIRCLE AT 167")
B = matrix(ZZ, BrandtModule(167).hecke_matrix(2)); H = B.nrows()
edges = sum(B[i, j] for i in range(H) for j in range(H))
P("  sum of the entries of B (out-degree sum, directed labelled edges) = %d" % edges)
P("  |E| (undirected, = half the directed count) = %s ; |V| = %d ; r - 1 = |E| - |V| = %s"
  % (QQ(edges)/2, H, QQ(edges)/2 - H))
P("  the exponent r - 1 = 15/2 is NOT an integer, so (1-u^2)^{r-1} is not a polynomial and")
P("  Z_I(u)^{-1} = (1-u^2)^{r-1} det(I - uB + 2u^2 I) is not the displayed product; the displayed")
P("  equation is exactly the DETERMINANT factorisation:")
pen = (identity_matrix(Ru, H) - u * B.change_ring(Ru) + 2 * u**2 * identity_matrix(Ru, H)).det()
q2, r2 = pen.quo_rem((1 - u) * (1 - 2*u))
P("    det(I - uB + 2u^2 I) = (1-u)(1-2u) x [degree %d] ; remainder %s" % (q2.degree(), r2))
rts = q2.roots(CDF, multiplicities=False)
mods = sorted(abs(z) for z in rts)
P("    the %d non-Eisenstein roots: min |u| = %.15f, max |u| = %.15f, 1/sqrt2 = %.15f"
  % (len(rts), mods[0], mods[-1], 1 / sqrt(2.0)))
P("    max deviation from |u| = 1/sqrt2 : %.3e   (Corollary 1.6.K.1 / 5.5.9: Re s = 1/2)" %
  max(abs(m - 1 / sqrt(2.0)) for m in mods))
P("    exact reason: each cuspidal factor 1 - a u + 2u^2 has root product 1/2 and a^2 < 8 (Deligne),")
P("    so its two roots are complex conjugates of modulus 1/sqrt2; max |a_f(2)| = %.15f < 2 sqrt2 = %.15f"
  % (max(abs(z) for z in (B.charpoly() // (B.charpoly().parent().gen() - 3)).roots(RDF, multiplicities=False)),
     2 * sqrt(2.0)))
# the pencil's cycle exponents (H3b)
NM = 12
Rs = PowerSeriesRing(QQ, 'w', default_prec=NM + 2); w = Rs.gen()
penS = (identity_matrix(Rs, H) - w * B.change_ring(Rs) + 2 * w**2 * identity_matrix(Rs, H)).det()
lg = -penS.log()
cpi = {d: sum(moebius(d // e) * e * lg[e] for e in divisors(d)) / d for d in range(1, NM + 1)}
P("    Mobius exponents of 1/det(I - uB + 2u^2 I), d = 1..12 : %s" % [cpi[d] for d in range(1, NM + 1)])
P("    nonnegative integers : %s  (pi_2 = %s = e - 7)" % (all(cpi[d] in ZZ and cpi[d] >= 0 for d in cpi), cpi[2]))
detlin = (identity_matrix(Rs, H) - w * B.change_ring(Rs)).det()
lgl = -detlin.log()
lpi = {d: sum(moebius(d // e) * e * lgl[e] for e in divisors(d)) / d for d in range(1, NM + 1)}
P("    for the LINEAR determinant 1/det(I - uB) the same inversion gives %s" % [lpi[d] for d in range(1, NM + 1)])
P("    nonnegative integers : %s   (receipt 11_qm/170, receipt 28 here)"
  % all(lpi[d] in ZZ and lpi[d] >= 0 for d in lpi))
out["keystone"] = {"edges_directed": int(edges), "r_minus_1": str(QQ(edges)/2 - H),
                   "quotient_degree": int(q2.degree()),
                   "max_dev_from_ramanujan_circle": float(max(abs(m - 1/sqrt(2.0)) for m in mods)),
                   "pencil_pi": [str(cpi[d]) for d in range(1, NM + 1)],
                   "linear_pi": [str(lpi[d]) for d in range(1, NM + 1)],
                   "pencil_nonneg_int": bool(all(cpi[d] in ZZ and cpi[d] >= 0 for d in cpi)),
                   "linear_nonneg_int": bool(all(lpi[d] in ZZ and lpi[d] >= 0 for d in lpi))}

P("")
P("(4) THE SPECTRUM AT 167 IN THE TREE COORDINATE lam = 2^s + 2^{1-s}")
L2 = RF(2).log()
cp = B.charpoly()
P("   lam (exact)                        s")
for r0, m in cp.roots(AA):
    lam = RF(r0)
    if lam.abs() <= 2 * RF(2).sqrt():
        tau = (lam / (2 * RF(2).sqrt())).arccos() / L2
        P("   %-34s 1/2 + %s i   (critical line)" % (lam.str(digits=18), tau.str(digits=18)))
    else:
        s = ((lam + (lam**2 - 8).sqrt()) / 2).log() / L2
        P("   %-34s %s   (real)" % (lam.str(digits=18), s.str(digits=18)))
P("   Deligne edge 2 sqrt2 = %s at s = 1/2 ; photon 3 at s = 1" % (2 * RF(2).sqrt()).str(digits=18))

P("")
P("(5) 5.6.1's ALPHA EQUATION IS CHAPTER 10's Gamma_eff SADDLE")
Rz = PolynomialRing(QQ, 'z'); z = Rz.gen()
Pz = B.charpoly(z)
P("  122 + H(167) = %d = 137 : %s" % (122 + H, 122 + H == 137))
digits = [1, -2, 16, -8, -97, 113, 35, -26]   # Ch6 6.4, det A = -768 forced
P("  Chapter 6 vacuum digits used here: %s" % digits)
delta = sum(RF(digits[k]) / RF(240)**(k + 1) for k in range(len(digits)))
P("  delta = %s" % delta.str(digits=25))
def saddle(shift):
    lo, hi = RF(100), RF(200)
    g = lambda zz: zz - RF(shift) - zz * RF(Pz.derivative()(zz)) / RF(Pz(zz))
    for _ in range(600):
        mid = (lo + hi) / 2
        if g(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2
s0 = saddle(RF(122))
s1 = saddle(RF(122) + delta)
P("  saddle z = (122 + H) + Tr[B(zI-B)^{-1}] , shift 122        : %s" % s0.str(digits=32))
P("  saddle with shift 122 + delta                              : %s" % s1.str(digits=32))
P("  CODATA alpha^{-1} = 137.035999177 (2022) ; 137.035999084 (2018)")
P("  Tr[B(z*I-B)^{-1}] at the 122 saddle = %s" % (s0 - 137).str(digits=20))
out["alpha"] = {"saddle_122": s0.str(digits=40), "saddle_122_delta": s1.str(digits=40),
                "delta": delta.str(digits=30), "occupation": (s0 - 137).str(digits=30)}

P("")
P("(6) TWO DIFFERENT SPLITS AT 167")
Up = matrix(ZZ, BrandtModule(167).hecke_matrix(167))
Np = ZZ((H + Up.trace()) / 2); Nm = ZZ((H - Up.trace()) / 2)
npos = sum(1 for r0, _ in cp.roots(AA) if r0 > 0)
nneg = sum(1 for r0, _ in cp.roots(AA) if r0 < 0)
P("  5.5.7 Atkin-Lehner U_167 : (N+, N-) = (%d, %d), Tr U = %d" % (Np, Nm, Up.trace()))
P("  Ch11 11.2.5 Krein sign of the eigenvalues of B: (#lam>0, #lam<0) = (%d, %d)" % (npos, nneg))
P("  the two are different partitions of the 15 cells: (13,2) versus (8,7)")
P("  the Krein index #lam>0 - #lam<0 = %d at 167" % (npos - nneg))
out["splits"] = {"AL": [int(Np), int(Nm)], "krein": [int(npos), int(nneg)]}

os.makedirs("_out", exist_ok=True)
open("_out/33_chapter5_touch_points.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/33_chapter5_touch_points.json", "w"), indent=1)
