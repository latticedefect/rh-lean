from sage.all import *
RF=RealField(80)
phi=RF(golden_ratio)
G=RF('6.67430e-11'); me=RF('9.1093837139e-31'); hbar=RF('1.054571817e-34'); c=RF(299792458)
aG=G*me**2/(hbar*c)
print("alpha_G(e) =", aG, " phi^-214 =", phi**-214, " ratio =", phi**-214/aG, " 25/27*phi^-214/aG =", RF(25)/27*phi**-214/aG)
# golden boost checks
eta=log(phi)
print("cosh(log phi)=", cosh(eta), " sqrt5/2=", sqrt(RF(5))/2, " tanh(log phi)=", tanh(eta), " 1/sqrt5=", 1/sqrt(RF(5)), " sinh=", sinh(eta))
print("q=phi^2: q+1 =", phi**2+1, " 2 sqrt(q) cosh eta =", 2*phi*cosh(eta))
# matter angles of golden eigenvalues at q=2
for lam in [-phi, 1/phi]:
    th=arccos(lam/(2*sqrt(RF(2))))
    print("lam",lam," theta/pi =", th/RF(pi), " cos theta=", lam/(2*sqrt(RF(2))))
# fabric Kerr holes of the 15 eigenvalues at q=2: M=lam/4, a=sqrt(q)/2; disc lam^2-4q
B=BrandtModule(167).hecke_matrix(2)
evs=B.change_ring(QQ).charpoly().roots(RF, multiplicities=False)
print("eigenvalues:", sorted([e for e in evs]))
print("over-extremal (|lam|<2sqrt2):", sum(1 for e in evs if abs(e)<2*sqrt(RF(2))), " max cusp |lam|:", max(abs(e) for e in evs if abs(e-3)>1e-9))
# KerrCFT at rung q=7 (Fano)
q=RF(7); eta7=log(q)/2
print("rung q=7: cosh,sinh eta =", cosh(eta7), sinh(eta7), " 4/sqrt7, 3/sqrt7 =", 4/sqrt(q), 3/sqrt(q), " tanh=", tanh(eta7))
print("|GL(3,2)|=", GL(3,GF(2)).order(), " |PSL(2,7)|=", PSL(2,7).order())
