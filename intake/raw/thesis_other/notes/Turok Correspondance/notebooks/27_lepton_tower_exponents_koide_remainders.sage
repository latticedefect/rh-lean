# 27_lepton_tower_exponents_koide_remainders.sage  (2026-09-03)
# Re-verifies the computable parts of Ch7 §7.3 (receipt 07_mass_spectrum/sage/07_lepton_tower.sage; Lean
# LeptonPhiDepth.lean): the remainders of charpoly(B_2(p)) mod (T^2 + T - 1) at p = 167, 197, 263, 349; n_e = 107
# three ways; the golden-ladder exponents n = log(m/m_e)/log(phi) from PDG masses against 144/13 and 305/18, and
# the masses phi^{144/13} m_e, phi^{305/18} m_e against PDG; Koide K and kappa from PDG masses; m_Pl/m_e against
# phi^107 sqrt(27/25).  PDG/CODATA inputs printed.  Numbers only.
from sage.all import *
R = RealField(100)
x = polygen(QQ, 'x')
print("p | charpoly mod (T^2 + T - 1)")
for p in [167, 197, 263, 349]:
    cp = BrandtModule(p).hecke_matrix(2).charpoly(x)
    print("%4d | %s" % (p, cp % (x**2 + x - 1)))
print()
print("n_e three ways: Z_A n_c^2 - 1 =", 12*9 - 1, "; N_B6 - (Z_B^2 + 1) =", 144 - 37, "; 2 F_10 - F_4 =", 2*fibonacci(10) - fibonacci(4), "; 107 prime:", is_prime(107))
phi = R((1 + sqrt(5))/2); lphi = log(phi)
me = R("0.51099895000"); mmu = R("105.6583755"); mtau = R("1776.86")   # MeV, PDG 2022
print("PDG inputs (MeV): m_e =", me, "; m_mu =", mmu, "; m_tau =", mtau)
for name, m, rat in [("muon", mmu, QQ(144)/13), ("tau", mtau, QQ(305)/18)]:
    nmeas = log(m/me)/lphi
    print("%s: n_measured = log(m/m_e)/log(phi) = %s ; rational %s = %s ; rel. diff in n = %s ; phi^rational * m_e = %s MeV vs PDG %s (rel. diff %s)" % (
        name, nmeas.str(digits=8), rat, R(rat).str(digits=8), ((nmeas - R(rat))/R(rat)).str(digits=3), (phi**R(rat)*me).str(digits=8), m, ((phi**R(rat)*me - m)/m).str(digits=3)))
K = (me + mmu + mtau)/(sqrt(me) + sqrt(mmu) + sqrt(mtau))**2
kap = sqrt(me*mmu*mtau)/(sqrt(me) + sqrt(mmu) + sqrt(mtau))**3
print("Koide K from PDG masses =", K.str(digits=10), "; K - 2/3 =", (K - R(2)/3).str(digits=3), "; kappa =", kap.str(digits=8), "; 1/486 =", R(1/QQ(486)).str(digits=8), "; rel. diff", ((kap - R(1/QQ(486)))*486).str(digits=3))
mPl = R("1.220890e22")   # MeV (CODATA 2018: 1.220890e19 GeV)
print("m_Pl/m_e (CODATA) =", (mPl/me).str(digits=8), "; phi^107 sqrt(27/25) =", (phi**107*sqrt(R(27)/25)).str(digits=8), "; rel. diff", ((phi**107*sqrt(R(27)/25) - mPl/me)/(mPl/me)).str(digits=3), "; phi^107 alone rel. diff", ((phi**107 - mPl/me)/(mPl/me)).str(digits=3))
