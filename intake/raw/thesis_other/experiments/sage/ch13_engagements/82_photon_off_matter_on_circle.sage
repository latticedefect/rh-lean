# =============================================================================
# 82_photon_off_matter_on_circle.sage   (test the MODEL's core claim on the real object B_2(167))
#   Model: each Brandt eigenvalue a gives an Ihara factor 1 - a u + q u^2 = 0 (q=2). Its two roots u
#   have product 1/q, so |u_1|=|u_2|=1/sqrt(q) (ON the Ramanujan circle = Re(s)=1/2) IFF |a| < 2 sqrt(q)
#   (complex-conjugate roots); if |a| > 2 sqrt(q) the roots are REAL and OFF the circle (a propagating /
#   pole mode). CLAIM: the PHOTON (Eisenstein a=q+1=3) is the unique OFF-circle mode (|a|>2sqrt2 => the
#   pole = zeta's pole at s=1, the free massless photon); ALL 14 cuspidal/matter modes are ON the circle.
#   Forced by the numbers. Also report the Sato-Tate angle theta (a = 2 sqrt(q) cos theta) for the matter.
# =============================================================================
from sage.all import *

q = 2
M = BrandtModule(167)
T2 = M.hecke_matrix(2)
print("="*80)
print(" 82  B_2(167): is the photon OFF the Ramanujan circle and matter ON it?  (the model's core)")
print("="*80)

R = PolynomialRing(QQ, 'x'); x = R.gen()
fac = list(T2.charpoly().factor())
print(f"\n charpoly(T_2) = {T2.charpoly().factor()}")
print(f" 2*sqrt(q) = 2*sqrt(2) = {float(2*sqrt(2)):.6f}  (the speed limit = the circle threshold)\n")

# gather all eigenvalues (numerically) with their factor label
print(" eigenvalue a     |a| vs 2sqrt2     roots u of 1-au+qu^2     |u|        on circle |u|=1/sqrt2?")
print(" " + "-"*82)
thr = float(2*sqrt(q))
inv = float(1/sqrt(q))
labels = {1:"photon (Eisenstein)", 2:"orbit-a (golden)", 12:"orbit-b (matter/cuspidal)"}
for f, mult in fac:
    deg = f.degree()
    lab = labels.get(deg, f"deg-{deg}")
    for a in f.change_ring(RDF).roots(multiplicities=False):   # Hecke eigenvalues are real
        a = float(a); av = abs(a)
        disc = a*a - 4*q                       # roots u of q u^2 - a u + 1 = 0
        if disc >= 0:                          # real u roots -> OFF the circle
            u1 = (a + sqrt(disc))/(2*q); u2 = (a - sqrt(disc))/(2*q)
            umag = max(abs(float(u1)), abs(float(u2)))
            on = abs(umag - inv) < 1e-6
        else:                                  # complex-conjugate pair -> |u| = 1/sqrt(q) exactly
            umag = inv; on = True
        tag = "ON  (Re=1/2)" if on else "OFF (pole/propagating)"
        print(f"  {a:>+8.4f}    {av:>7.4f} {'>' if av>thr else '<'} {thr:.3f}     |u|={umag:>7.4f}   {tag}   [{lab}]")

# Sato-Tate angles for the cuspidal (matter) modes: a = 2 sqrt(q) cos(theta)
print("\n matter Sato-Tate angles  a = 2sqrt(q) cos(theta)  (position on the circle):")
cusp_factor = [f for f,m in fac if f.degree()==12][0]
for a in sorted(cusp_factor.change_ring(RDF).roots(multiplicities=False)):
    costh = a/thr
    th = float(arccos(max(-1,min(1,costh))))
    print(f"   a={a:>+8.4f}   cos(theta)={costh:>+7.4f}   theta={th:.4f} rad = {th*180/float(pi):.2f} deg")

print("\n" + "="*80)
print(" forced result: the photon a=3 has |a|=3 > 2sqrt2=2.828, real roots u=(1, 1/2) -- OFF the circle")
print(" (= zeta(s)zeta(s-1) pole, the free massless propagating mode). ALL 14 cuspidal/matter modes have")
print(" |a| < 2sqrt2, complex-conjugate roots, |u|=1/sqrt2 EXACTLY -- ON the Ramanujan circle = Re=1/2.")
print(" The model's split (photon=free/pole/off, matter=trapped/on-line) is exactly the eigenvalue arithmetic.")
print("="*80)
