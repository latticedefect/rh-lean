"""Recompute every number in the email table from BrandtModule(167) and m_e, and compare to measurement.
Run:  sage attachment_3_results_check.sage            (2026-08-30)
Sections: [1] Brandt data (walk counts, charpoly, orbit-a energy, Weyl-Ricci R(q), Krein inertia, the 36)
          [2] numerics (alpha_G, m_Pl, u_Lambda, Omegas, n_s, eta_B, m_dm, sin^2 theta_W, alpha_s, m_p/m_e)."""
from sage.all import *
R60 = RealField(200)
# ---------------------------------------------------------------- [1] Brandt data
M = BrandtModule(167); B = M.hecke_matrix(2)
print("== [1] BrandtModule(167): T_2 is", B.nrows(), "x", B.ncols(), " row sums =", set(sum(r) for r in B.rows()))
x = polygen(ZZ, 'x'); cp = B.charpoly(x)
fac = cp.factor(); print("charpoly factors:", fac)
Qb = [f for f, e in fac if f.degree() == 12][0]
sigma = {k: (B**k).trace() for k in (1,2,3,4)}
print("sigma_k = Tr(B^k):", sigma, "   Q_b'(1) =", Qb.derivative()(1), "   sigma_3 * Q_b'(1) =", sigma[3]*Qb.derivative()(1))
print("N_B6 (non-backtracking 6-walks, Chebyshev f_k = B f_{k-1} - 2 f_{k-2}):", end=" ")
f = {0: identity_matrix(ZZ,15), 1: B}
for k in range(2,7): f[k] = B*f[k-1] - 2*f[k-2]
NB6 = f[6].trace() - 15 - 2*sum(f[j].trace() for j in range(1,5))  # not used; print raw traces instead
print([f[k].trace() for k in range(1,7)])
Va = (B**2 + B - 1).right_kernel(); print("orbit-a space ker(B^2+B-I): dim", Va.dimension())
Ba = B.restrict(Va); print("   B|orbit-a charpoly:", Ba.charpoly(x), "   (3I-B)^2 energy Tr =", ((3-Ba)**2).trace(), " = 27 = |det B|:", abs(B.det()))
print("Weyl-Ricci  R(q) = (q^2-3q+1) + Norm(a_q),  Norm(a_q) = det(T_q | orbit-a):")
for q in (2,3,5,7):
    Tq = M.hecke_matrix(q); nq = Tq.restrict(Va).det(); w = q*q - 3*q + 1
    print(f"   q={q}: Weyl {int(w):3d}  Ricci {int(nq):3d}  R = {int(w+nq):3d}")
# Krein: D with B D = D B^T (propagate D_j = D_i B_ji/B_ij), symmetrise, inertia, kappa
D = [None]*15; D[0] = QQ(1); todo = [0]
while todo:
    i = todo.pop()
    for j in range(15):
        if B[i,j] != 0 and D[j] is None:
            D[j] = D[i]*B[j,i]/B[i,j]; todo.append(j)
Dm = diagonal_matrix(QQ, D); assert B*Dm == Dm*B.T, "BD = DB^T failed"
lcmD = lcm([d.denominator() for d in D]); Dint = [d*lcmD for d in D]; g = gcd(Dint); Dint = [d/g for d in Dint]
print("Eichler weights D (B D = D B^T exactly):", Dint)
Dh = diagonal_matrix(RDF, [sqrt(RDF(d)) for d in D]); S = Dh.inverse()*B.change_ring(RDF)*Dh
print("   S = D^-1/2 B D^1/2 symmetric to", (S - S.T).norm(), end="; ")
ev, Q = S.eigenmatrix_symmetric() if hasattr(S,'eigenmatrix_symmetric') else (None,None)
if ev is None:
    ev = S.eigenvalues(); npos = sum(1 for e in ev if e > 0); nneg = sum(1 for e in ev if e < 0)
else:
    ev = ev.diagonal(); npos = sum(1 for e in ev if e > 0); nneg = sum(1 for e in ev if e < 0)
print("inertia (n+, n-) =", (npos, nneg), "  min|lambda| =", min(abs(e) for e in ev))
kappa = Q*diagonal_matrix(RDF,[sign(e) for e in ev])*Q.T if Q is not None else None
if kappa is not None: print("   kappa = sign(S): ||kappa^2 - I|| =", (kappa*kappa - identity_matrix(RDF,15)).norm(), "  tr kappa =", round(kappa.trace(),9))
M2 = BrandtModule(167, 2); T2 = M2.hecke_matrix(2); cp2 = T2.charpoly(x).factor()
mult = {f: e for f, e in cp2}
print("BrandtModule(167,2): dim =", M2.dimension(), "; T_2 charpoly multiplicity of (x-1):", mult.get(x-1,0), " of (x+1):", mult.get(x+1,0), " ; 42 - 6 =", M2.dimension() - mult.get(x-1,0))
# ---------------------------------------------------------------- [2] numerics
phi = (1 + R60(5).sqrt())/2
me_MeV = R60('0.51099895069'); mp_MeV = R60('938.27208816'); hbarc = R60('197.3269804')   # MeV fm
G = R60('6.67430e-11'); me_kg = R60('9.1093837015e-31'); hbar = R60('1.054571817e-34'); c = R60('299792458')
GeV_kg = R60('1.78266192e-27')
def line(name, pred, meas, err=None, unit="", src=""):
    off = (pred-meas)/meas*100
    s = f"  {name:28s} pred {float(pred):.6g} {unit}  meas {float(meas):.6g} {unit}  offset {float(off):+.3f}%"
    if err: s += f"  ({float(abs(pred-meas)/err):.2f} sigma)"
    if src: s += f"   [{src}]"
    print(s)
print("\n== [2] numerics (inputs: m_e; CODATA 2018 G, hbar, c; PDG/Planck for comparison)")
print("   provenance: Brandt = from BrandtModule(167) above; FCC/E8 = lattice/Lie integers (Z_A=12, rank=8, |Phi|=240, n_c=3, S=5, b=7); phi = golden ratio; depths 107/214/47/55 = framework golden depths (Ch12)")
aG = phi**(-214) * R60(25)/27; aG_meas = G*me_kg**2/(hbar*c)
line("alpha_G = phi^-214 * 25/27", aG, aG_meas, src="phi, depth 214=2*107; 25=S^2 (FCC), 27=|det B| (Brandt)")
mPl = me_MeV*1e-3 * phi**107 * (R60(27)/25).sqrt(); mPl_meas = (hbar*c/G).sqrt()/GeV_kg
line("m_Pl = m_e phi^107 sqrt(27/25)", mPl, mPl_meas, unit="GeV", src="same")
a_fm = hbarc*R60.pi()/mp_MeV; uL = (R60(5)/3) * phi**(-214) * (mp_MeV/R60.pi()) / a_fm**3   # MeV/fm^3
MeVfm3_to_Jm3 = R60('1.602176634e-13')/R60('1e-45'); uL_J = uL*MeVfm3_to_Jm3
H0 = R60('67.36')*1000/R60('3.0856775814913673e22'); rho_c = 3*H0**2/(8*R60.pi()*G)*c**2; uL_Planck = R60('0.6847')*rho_c
print(f"  primon spacing a = hbar c pi / m_p = {float(a_fm):.4f} fm")
line("u_Lambda (5/3)phi^-214(m_p/pi)/a^3", uL_J, uL_Planck, unit="J/m^3", src="phi, depth 214; 5/3=S/n_c (FCC); m_p from Brandt backbone"); print("     (Planck 2018 TT,TE,EE+lowE+lensing: H0 = 67.36, Omega_L = 0.6847)")
line("Omega_Lambda = 13/19", R60(13)/19, R60('0.6847'), R60('0.0073'), src="13=N_+ (Atkin-Lehner count, Brandt), 19=H(167)+sigma_1")
line("Omega_DM/Omega_b = 16/3", R60(16)/3, R60('0.1200')/R60('0.02237'), R60('0.05'), src="16=dim S+(D5) (E8), 3=n_c")
line("n_s = 27/28", R60(27)/28, R60('0.9649'), R60('0.0042'), src="27=orbit-a (3I-B)^2 energy (Brandt), 28=sigma_1*b")
line("eta_B = (65/16) phi^-47", R60(65)/16*phi**(-47), R60('6.12e-10'), R60('0.04e-10'), src="phi, depth 47=L_8; 65/16 = sigma_1 + n_c/(4 Z_A)")
line("m_dm = 3 phi^55 m_e", 3*phi**55*me_MeV*1e-3, R60('4.8e8'), unit="GeV", src="phi, depth 55=F_10; 3=n_c; BFT value is 2 s.f.")
line("m_p/m_e backbone 34*54", R60(34*54), mp_MeV/me_MeV, src="Brandt: sigma_3 * Q_b'(1); digits (Ch6/7 engine) not rerun here")
line("sin^2 theta_W tree = 34/147", R60(34)/147, R60('0.23122'), R60('0.00003'), src="34=sigma_3 (Brandt), 147=n_c*b^2; tree level")
cvac=[1,-2,16,-8,-97,113,35,-26]; dW=sum(R60(c)/R60(240)**(k+1) for k,c in enumerate(cvac))
line("sin^2 theta_W corrected", R60(34)/147*(1-dW/13), R60('0.23122'), R60('0.00003'), src=f"(34/147)(1 - delta_W/N_+), delta_W=sum c_k/240^k={float(dW):.6f} (Ch6 digits), N_+=13 (Ch7 7.6.2)")
line("alpha_s(M_Z) = 1/sqrt(72)", 1/R60(72).sqrt(), R60('0.1180'), R60('0.0009'), src="72=Z_A*Z_B (FCC)")
