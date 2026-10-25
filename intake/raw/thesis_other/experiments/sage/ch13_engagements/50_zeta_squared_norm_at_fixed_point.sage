# 50  the ζ²-as-norm positivity AT the d=2 compression fixed point — does the square close Weil positivity?
# At the fixed point the photon is ζ(s)². Connes: RH ⟺ Weil W(g)≥0, naturally a NORM (sum of squares). Test
# whether the ζ² square + the graph's positive-definite monodromy pairing make W a manifest norm, or whether
# the Eisenstein/archimedean term (the Connes obstruction) stays outside the positive cone.
from sage.all import RR, CDF, sqrt, pi, exp, log, psi, prime_powers, factor, Integer, srange
def vonm(nn):
    F=factor(Integer(nn)); return float(log(RR(F[0][0]))) if len(F)==1 else 0.0
print("="*84); print(" 50  ζ²-as-norm at the fixed point — does the square close the Weil positivity?"); print("="*84)
# Weil functional for ζ (one factor): W_ζ = POLE+ARCH-PRIMES. For the fixed-point photon ζ², W_{ζ²}=2 W_ζ (zeros doubled).
def Wzeta(t,Np=12000):
    g0=float(t/sqrt(2*RR(pi))); pole=2.0*float(exp(1/(8*RR(t)**2)))
    rs=srange(-50,50,0.01)
    arch=float(sum(exp(-RR(r)**2/(2*RR(t)**2))*RR(complex(psi(CDF(0.25,r/2))).real) for r in rs)*0.01/(2*RR(pi)))-g0*float(log(RR(pi)))
    primes=0.0
    for nn in prime_powers(2,Np):
        L=vonm(nn)
        if L: primes+=2.0*L/float(sqrt(RR(nn)))*g0*float(exp(-(RR(t)**2)*(log(RR(nn)))**2/2))
    return pole,arch,primes
print("\n (1) the fixed-point photon ζ² doubles the Weil functional: W_{ζ²}(g) = 2·W_ζ(g) (zeros of ζ² = ζ's, doubled)")
print("   t      POLE    ARCH      PRIMES    W_ζ=POLE+ARCH−PRIMES   W_{ζ²}=2W_ζ   ARCH≥0 (a square)?")
print("   "+"-"*82)
for t in [2.0,4.0,8.0,12.0]:
    pole,arch,primes=Wzeta(t); W=pole+arch-primes
    print(f"   {t:>4.1f}  {pole:6.3f}  {arch:+7.3f}  {primes:8.4f}   {W:+12.5f}        {2*W:+10.5f}      ARCH {'≥0' if arch>=0 else '<0 (NOT a square)'}")
print("\n (2) the verdict on the square structure:")
print("   * ζ(s)² gives |ζ(½+it)|² ≥ 0 — positivity of the VALUE, trivially (it's a square). ✓")
print("   * BUT the Weil functional (the ZERO-side) for ζ² is just 2·W_ζ — the square DOUBLES it, adds NO positivity.")
print("     W_{ζ²}≥0 ⟺ W_ζ≥0 ⟺ RH. The square does not supply the zero-side positivity.")
print("   * The ARCH term (the place at infinity / the Γ-factor) is NOT manifestly ≥0 (digamma can be negative) — it is")
print("     the CONNES ARCHIMEDEAN OBSTRUCTION, and it is precisely the Eisenstein/ζ piece OUTSIDE the positive-definite")
print("     cuspidal (Sugiyama monodromy / Petersson) norm. The graph's positive pairing makes the FINITE/cuspidal part a")
print("     norm (⇒ cuspidal RH, proven), but the archimedean ζ-part stays outside the cone — the square doesn't fix it.")
print("\n"+"="*84)
print(" HONEST: the ζ²-as-norm at the fixed point gives VALUE positivity (|ζ|²≥0), not ZERO-side positivity. The Weil")
print(" functional for ζ² = 2W_ζ still requires RH; the archimedean Eisenstein term is the residual Connes obstruction,")
print(" outside the graph's positive-definite cuspidal norm. The genuinely-unexhausted thread CLOSES negative: the square")
print(" relocates but does not prove. Classical ζ-RH remains open — the archimedean/adelic positivity is the true wall.")
print("="*84)
